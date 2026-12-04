#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65520 2>/dev/null || ulimit -s hard
mkdir -p .verification
export LC_ALL=C

echo "=== 1. Static source integrity scan ==="
python3 - <<'PY'
import re
from pathlib import Path

lean_root = Path("lean")
banned = re.compile(
    r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|Mathlib|ofReduceBool|trustCompiler)\b"
)

def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i:i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out)

checked = 0
for p in sorted(lean_root.rglob("*.lean")):
    if ".lake" in p.parts:
        continue
    code = strip_lean_comments(p.read_text())
    m = banned.search(code)
    if m:
        raise SystemExit(f"Banned token {m.group(0)!r} found in {p}")
    checked += 1
print(f"[PASS] Static scan: {checked} Lean source files clean (0 sorry/admit/native_decide/axiom/unsafe/Mathlib)")
PY

echo "=== 2. Standalone exact Python witness verifier ==="
python3 scripts/verify_witnesses.py

echo "=== 3. Pure Lean 4.36.0 sequential build, leanchecker replay, and axiom audit ==="
(
  cd lean
  lake env lean --version | grep -F 'version 4.36.0,'
  logfile="../.verification/lean_build.log"
  : > "$logfile"
  for mod in C11C13.Ty58 C11C13.BaseC11 C11C13.BaseC13 C11C13.CertC11 C11C13.CertC13 C11C13
  do
    echo "Building $mod ..."
    lake build "$mod" 2>&1 | tee -a "$logfile"
  done
  if grep -Ei '(^|[[:space:]])(warning|error):' "$logfile"
  then
    echo "Compiler warnings or errors detected"
    exit 1
  fi
  for mod in C11C13.Ty58 C11C13.BaseC11 C11C13.BaseC13 C11C13.CertC11 C11C13.CertC13 C11C13
  do
    echo "Kernel-replaying $mod via leanchecker ..."
    lake env leanchecker -v "$mod"
  done

  cat > ../.verification/axioms_check.lean <<'LEAN'
import C11C13
#print axioms C11C13.BaseC11.baseC11_real
#print axioms C11C13.BaseC13.baseC13_real
#print axioms C11C13.CertC11.exists_indepSet
#print axioms C11C13.CertC11.enclosure_lower
#print axioms C11C13.CertC11.enclosure_upper
#print axioms C11C13.CertC11.beats_pr428
#print axioms C11C13.CertC11.beats_protti_r10
#print axioms C11C13.CertC13.exists_indepSet
#print axioms C11C13.CertC13.enclosure_lower
#print axioms C11C13.CertC13.enclosure_upper
#print axioms C11C13.CertC13.beats_inan
LEAN
  lake env lean -DwarningAsError=true ../.verification/axioms_check.lean | tee ../.verification/axioms.log
  python3 - ../.verification/axioms.log <<'PY'
import re
import sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
expected_standard = {
    "C11C13.BaseC11.baseC11_real",
    "C11C13.BaseC13.baseC13_real",
    "C11C13.CertC11.exists_indepSet",
    "C11C13.CertC13.exists_indepSet",
}
expected_zero = {
    "C11C13.CertC11.enclosure_lower",
    "C11C13.CertC11.enclosure_upper",
    "C11C13.CertC11.beats_pr428",
    "C11C13.CertC11.beats_protti_r10",
    "C11C13.CertC13.enclosure_lower",
    "C11C13.CertC13.enclosure_upper",
    "C11C13.CertC13.beats_inan",
}

txt = Path(sys.argv[1]).read_text()
seen = {}
for name, deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", txt):
    seen[name] = {d.strip() for d in deps.split(",") if d.strip()}
for name in re.findall(r"'([^']+)' does not depend on any axioms", txt):
    seen[name] = set()

expected_all = expected_standard | expected_zero
if set(seen.keys()) != expected_all:
    raise SystemExit(f"Axiom check mismatch: got {sorted(seen.keys())}")
for name, deps in seen.items():
    if deps - allowed:
        raise SystemExit(f"Disallowed axioms for {name}: {sorted(deps - allowed)}")
    if name in expected_zero and deps:
        raise SystemExit(f"Expected zero axioms for {name}, got {sorted(deps)}")
print(f"[PASS] Axiom audit: {len(seen)}/11 headline theorems verified (7 axiom-free, 4 standard axioms only)")
PY
)

echo "All static, witness, Lean 4.36.0 build, leanchecker replay, and axiom checks passed."
