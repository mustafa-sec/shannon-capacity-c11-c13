# Pure Lean 4 Shannon capacity lower bounds for C11 and C13

[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24837456.svg)](https://doi.org/10.5281/zenodo.24837456)

Mustafa Ahmed · Independent Researcher · December 4, 2026 · v1.0.0

An independent set of size S in the D-fold strong power of an odd cycle establishes the Shannon capacity lower bound S^(1/D). The two standalone Lean 4.36.0 certificates in this repository improve the strongest public lower bounds located as of December 4, 2026 for C11 and C13. Both results are strict lower bounds while the exact capacities Theta(C11) and Theta(C13) remain open. The displayed upper endpoints enclose the roots of our constructed codes and do not bound the unknown capacities. [Preprint](paper/main.pdf) · [LaTeX source](paper/main.tex)

| Cycle | D | Exact size | Rate strictly above | Rate strictly below | Strongest prior public comparator located | Gain in root |
|---|---:|---:|---:|---:|---|---:|
| C11 | 219 | [159 digits](lean/C11C13/CertC11.lean) | 5.29553952413570228385 | 5.29553952413570228386 | PR #428 (Hallllllll, D = 213) | +0.000013488713698552... |
| C13 | 540 | [432 digits](lean/C11C13/CertC13.lean) | 6.30294503546587435263 | 6.30294503546587435264 | Emirhan Inan (D = 522) | +0.000014676398108581... |

## Exact integer comparisons

All cross-power comparisons are proved directly by kernel reduction in Pure Lean 4.36.0 with zero Mathlib dependencies, zero `native_decide`, and zero axiom dependencies for the numeric enclosures and inequalities.

- **C11 (D = 219 = 3 × 73).** Built from 41 DAG nodes, 27 substitution rules (3,273 rows), and 433 terminal 4-tuples over the 302 typed base entries (282 distinct physical words across cells, with cross-cell reuse permitted by the construction) in C11^3 (terminal child base-exponents 26, 11, 8, 28). The 24-place root floor is `5.295539524135702283850664`.
  - Against the stronger public D = 213 certificate submitted in teorth PR #428 (`Hallllllll/c11-shannon-capacity-lean4` commit `34f41e5a1814be5bba5358864ed4a230ceb1337c`, Zenodo `10.5281/zenodo.24587935`, 155-digit integer `M_428`, root `5.29552603542200373184...`): `CertC11.beats_pr428` proves `M_428^219 < N_record^213` (difference has 33,768 digits, gain `+0.000013488713698552...`).
  - Against Matthew Protti's D = 213 R10 certificate (`matthewprotti/c11-shannon-capacity-lower-bound` commit `6a0235fab88c49a2499d8fb8b9daa621909b24de`, 155-digit integer `S_protti`, root `5.29552601363234366285...`): `CertC11.beats_protti_r10` proves `S_protti^219 < N_record^213` (difference has 33,768 digits, gain `+0.000013510503358620...`).
- **C13 (D = 540 = 6 × 90).** Built from 33 DAG nodes, 24 substitution rules (2,384 rows), and 578 terminal 4-tuples over the 752 typed quotient base entries (746 distinct syndromes across cells, with cross-cell reuse permitted by the construction) in C13^6 / Lambda_2 (terminal child base-exponents 31, 15, 10, 34). Projecting all 729 physical conflict offsets in `{-1, 0, 1}^6` produces the 483-element quotient conflict set whose complement accepted by `synApart13` has 28,078 elements, and each syndrome expands to a 169-word independent fiber. The 24-place root floor is `6.302945035465874352639259`.
  - Against Emirhan Inan's D = 522 certificate (`emirhaninan/shannon-capacity-c7` commit `a710d89afaf32cf1dd85c3b0c7cff556f1f49afb`, 418-digit integer `S_inan`, root `6.30293035906776577084...`): `CertC13.beats_inan` proves `S_inan^540 < N_record^522` (difference has 225,376 digits, gain `+0.000014676398108581...`).

## Repository layout

- [lean/C11C13/Ty58.lean](lean/C11C13/Ty58.lean): physical strong-power conflict predicate `powConf`, duplicate-free `IndepSet`, 58-type avoidance-profile realisations, bucketed rule and terminal checkers, and soundness proofs.
- [lean/C11C13/BaseC11.lean](lean/C11C13/BaseC11.lean): pure-kernel verification of the 302 typed entries (282 distinct physical words) across 9 active types in C11^3.
- [lean/C11C13/BaseC13.lean](lean/C11C13/BaseC13.lean): elementary quotient proof for C13^6 / Lambda_2 (169-word independent fibers, 483-element conflict set, 28,078-element complement `synApart13`) and verification of all 752 typed syndrome entries (746 distinct syndromes).
- [lean/C11C13/CertC11.lean](lean/C11C13/CertC11.lean): C11^219 certificate (`exists_indepSet`, `enclosure_lower`, `enclosure_upper`, `beats_pr428`, `beats_protti_r10`).
- [lean/C11C13/CertC13.lean](lean/C11C13/CertC13.lean): C13^540 certificate (`exists_indepSet`, `enclosure_lower`, `enclosure_upper`, `beats_inan`).
- [data/c11_d219_witness.json](data/c11_d219_witness.json) and [data/c13_d540_witness.json](data/c13_d540_witness.json): raw JSON substitution DAG witnesses and pinned comparator metadata.
- [scripts/verify_witnesses.py](scripts/verify_witnesses.py): zero-dependency Python 3 verifier reconstructing both physical bases, rule admissibility, DAG weights, terminal separations, enclosures, cross-power beats, and selected scalar Lean definitions.
- [verify_all.sh](verify_all.sh): single-command end-to-end verification pipeline.

## Reproduce the certificates

With Lean 4.36.0, Lake, Bash, and Python 3.9 or later installed, run from the repository root:

```sh
./verify_all.sh
```

The script performs a comment-stripped static scan for forbidden tokens, runs `scripts/verify_witnesses.py`, runs sequential module builds across all six Lean modules with zero warnings or errors, replays every module and the umbrella module with `lake env leanchecker -v`, and verifies `#print axioms` on all 11 headline theorems (7 axiom-free and 4 depending only on `[propext, Classical.choice, Quot.sound]`). To verify checksums independently, run `shasum -a 256 -c SHA256SUMS.txt`.

## Attribution and citation

Original Lean modules, substitution DAG schedules, verification scripts, and preprint are licensed under the MIT license. Upstream base data, avoidance-profile frameworks, and comparison certificates from Pjotr Buys, Sven Polak, and Jeroen Zuiddam (Apache-2.0), Matthew Protti (Apache-2.0), the C11 Shannon Capacity Lean 4 Project / Hallllllll (Apache-2.0), and Emirhan Inan (CC BY 4.0) are attributed with full license and notice files in `licenses/`. [Notices](NOTICE.md) · [License](LICENSE)

> Mustafa Ahmed (2026). *Pure Lean 4 Shannon capacity lower bounds for C11 and C13*. Version 1.0.0. Software and preprint. GitHub.

[Machine-readable citation](CITATION.cff) · [Repository](https://github.com/mustafa-sec/shannon-capacity-c11-c13)
