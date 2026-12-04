#!/usr/bin/env python3
"""
Standalone zero-dependency exact integer verifier for the C11 (D=219) and C13 (D=540)
Shannon capacity lower-bound witnesses and Lean 4.36.0 certificate literals.

Uses only the Python 3 standard library. Independently checks:
  1. Physical independence and typed separation of all 302 typed base entries
     (282 distinct physical words across cells) in C_11^3.
  2. Exact quotient C_13^6 / Lambda_2 fiber bijection (169 independent words per fiber),
     the 483-element conflict set (out of 729 offsets in {-1, 0, 1}^6) and its
     28,078-element complement, and zero conflicts across all 752 typed base syndrome
     entries (746 distinct syndromes across cells).
  3. Inside and cross-cell admissibility of every 58-type substitution rule in both JSON witnesses.
  4. Exact arbitrary-precision integer cardinality propagation through both DAGs.
  5. Exhaustive pairwise separation of every terminal 4-tuple.
  6. Exact 20-place and 24-place integer root enclosures.
  7. Strict cross-power integer inequalities against all three pinned public comparators
     (PR #428 M_428 and Protti R10 for C11, and Inan for C13).
  8. Exact byte-for-digit agreement between the JSON-derived values and selected scalar
     Lean definitions in lean/C11C13/CertC11.lean and lean/C11C13/CertC13.lean.
"""
import hashlib
import itertools
import json
import re
import sys
import time
from pathlib import Path

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

# Exact 58-type alphabet (Protti Fin 58 refinement of the BPZ 7-letter port algebra)
FAM = [0] * 8 + [1] * 2 + [2] * 8 + [3] * 8 + [4] * 16 + [5] * 8 + [6] * 8
MASK = [
    1, 3, 5, 7, 9, 11, 13, 15, 2, 3, 4, 5, 20, 21, 68, 69, 84, 85, 8, 9, 24, 25, 40, 41, 56, 57,
    16, 20, 24, 28, 48, 52, 56, 60, 80, 84, 88, 92, 112, 116, 120, 124,
    32, 40, 48, 56, 96, 104, 112, 120, 64, 68, 80, 84, 96, 100, 112, 116,
]
TSEP = [
    [
        ((FAM[a] == FAM[b]) and (MASK[a] != MASK[b]))
        or (((MASK[a] >> FAM[b]) & 1) == 0)
        or (((MASK[b] >> FAM[a]) & 1) == 0)
        for b in range(58)
    ]
    for a in range(58)
]
SIG_L = [0, 1, 3, 2, 4, 6, 5]
TY_FM = {(FAM[a], MASK[a]): a for a in range(58)}
SIG_TY = [
    TY_FM[(SIG_L[FAM[a]], sum(1 << SIG_L[l] for l in range(7) if (MASK[a] >> l) & 1))]
    for a in range(58)
]

for _a in range(58):
    assert not TSEP[_a][_a], f"TSEP reflexive at {_a}"
    for _b in range(58):
        assert TSEP[_a][_b] == TSEP[_b][_a], f"TSEP asymmetric at {_a}, {_b}"
        assert TSEP[SIG_TY[_a]][SIG_TY[_b]] == TSEP[_a][_b], f"sigma breaks TSEP at {_a}, {_b}"

# Raw BPZ physical base coordinates for C_11^3 (words in 0..1330 = 11^3)
C11_BASE_RAW = {
    1: [7, 11, 26, 28, 43, 47, 49, 69, 86, 90, 107, 111, 130, 134, 151, 155, 192, 198, 213, 215, 230, 234, 242, 274, 278, 280, 295, 300, 317, 321, 338, 342, 359, 365, 382, 386, 403, 407, 423, 425, 429, 444, 446, 461, 465, 482, 488, 490, 505, 509, 511, 526, 530, 548, 552, 569, 573, 588, 590, 594, 613, 617, 634, 653, 655, 660, 675, 677, 692, 696, 717, 732, 740, 753, 761, 783, 789, 804, 811, 819, 832, 840, 855, 859, 876, 895, 897, 912, 917, 919, 934, 938, 959, 978, 982, 999, 1003, 1020, 1024, 1042, 1046, 1061, 1063, 1067, 1090, 1107, 1111, 1126, 1128, 1143, 1147, 1149, 1165, 1169, 1186, 1190, 1207, 1213, 1230, 1234, 1251, 1292, 1294, 1298, 1313, 1315, 1330],
    3: [172, 194, 257, 259, 357, 638, 768, 880, 1272],
    5: [177, 713, 825, 955, 984, 1082, 1084, 1255, 1277],
    9: [10, 19, 28, 37, 46, 72, 81, 90, 99, 108, 117, 122, 135, 144, 162, 164, 171, 180, 189, 198, 207, 216, 225, 234, 261, 263, 270, 279, 288, 297, 306, 315, 324, 333, 342, 360, 362, 365, 369, 378, 387, 396, 405, 414, 423, 432, 441, 459, 461, 468, 477, 495, 504, 513, 522, 531, 540, 558, 560, 567, 576, 585, 594, 603, 608, 612, 621, 630, 639, 657, 659, 666, 675, 684, 693, 702, 711, 720, 738, 756, 765, 774, 783, 792, 801, 810, 819, 828, 837, 851, 855, 864, 873, 882, 891, 900, 909, 918, 927, 936, 945, 954, 963, 968, 981, 990, 999, 1008, 1017, 1026, 1035, 1044, 1053, 1062, 1071, 1080, 1098, 1107, 1116, 1125, 1134, 1143, 1152, 1161, 1170, 1179, 1188, 1197, 1206, 1211, 1224, 1233, 1242, 1251, 1260, 1269, 1278, 1287, 1296, 1305, 1314, 1323],
    17: [63, 126, 758],
    23: [55, 846, 1094],
    39: [5, 64, 747],
    49: [65, 736, 1215],
    57: [5, 64, 747],
}

# Raw BPZ syndrome lists for C_13^6 / Lambda_2 (syndromes in 0..28560 = 13^4)
C13_BASE_RAW = {
    1: [5, 58, 117, 196, 444, 475, 523, 602, 666, 723, 780, 824, 859, 971, 997, 1050, 1107, 1346, 1425, 1522, 1592, 1682, 1752, 1884, 1910, 1939, 2009, 2097, 2229, 2341, 2442, 2547, 2756, 2905, 3004, 3052, 3252, 3300, 3322, 3500, 3526, 3570, 3579, 3596, 3649, 3658, 3684, 3728, 3923, 3941, 3985, 4055, 4233, 4268, 4290, 4312, 4396, 4534, 4543, 4613, 4648, 4813, 4971, 4975, 5065, 5076, 5129, 5302, 5546, 5616, 5660, 5864, 6042, 6068, 6112, 6200, 6226, 6360, 6413, 6439, 6483, 6514, 6518, 6705, 6758, 6784, 6815, 6863, 6872, 6903, 7120, 7142, 7177, 7368, 7425, 7673, 7761, 7831, 7840, 7963, 7989, 8088, 8371, 8406, 8654, 8742, 8986, 9074, 9234, 9265, 9287, 9313, 9344, 9392, 9401, 9592, 9614, 9618, 9649, 9671, 9737, 9763, 9897, 10046, 10136, 10303, 10312, 10373, 10382, 10492, 10560, 10687, 10718, 10799, 10935, 11155, 11219, 11377, 11625, 11842, 11873, 11908, 11943, 12121, 12147, 12191, 12200, 12279, 12439, 12474, 12518, 12606, 12731, 12832, 12854, 12889, 12911, 13034, 13060, 13102, 13159, 13186, 13221, 13256, 13434, 13548, 13592, 13686, 13697, 13919, 14224, 14336, 14415, 14450, 14663, 14689, 14729, 14733, 14808, 14834, 14981, 15060, 15104, 15203, 15374, 15392, 15471, 15480, 15535, 15605, 15684, 15693, 15741, 15763, 15798, 15963, 15989, 16215, 16226, 16277, 16294, 16448, 16584, 16621, 16696, 16779, 16979, 17196, 17205, 17275, 17350, 17523, 17545, 17607, 17695, 17855, 17934, 17965, 18013, 18022, 18077, 18200, 18235, 18270, 18279, 18371, 18395, 18518, 18757, 18836, 18924, 19150, 19282, 19308, 19420, 19521, 19556, 19840, 19945, 19998, 20070, 20415, 20450, 20542, 20663, 20733, 20742, 20764, 20812, 20821, 20937, 21047, 21069, 21095, 21126, 21286, 21365, 21453, 21475, 21532, 21655, 21692, 21710, 21850, 21949, 22011, 22055, 22169, 22294, 22318, 22382, 22540, 22845, 22957, 23023, 23071, 23093, 23271, 23341, 23350, 23429, 23466, 23536, 23589, 23624, 23694, 23756, 23881, 23995, 24004, 24074, 24226, 24270, 24314, 24336, 24419, 24474, 24553, 24584, 24836, 24911, 24915, 25016, 25069, 25242, 25374, 25400, 25486, 25600, 25813, 25817, 25883, 26008, 26131, 26140, 26166, 26210, 26289, 26353, 26397, 26476, 26485, 26555, 26698, 26755, 26803, 26812, 26856, 27003, 27060, 27082, 27130, 27139, 27161, 27365, 27444, 27545, 27771, 27793, 27903, 27929, 28028, 28142, 28346],
    3: [466, 1129, 1155, 7063, 8584, 11526, 18340, 19003, 21396, 22992, 23668],
    5: [1186, 4758, 5421, 7221, 14472, 15135, 15352, 16474, 25095],
    9: [60, 91, 148, 183, 218, 253, 308, 405, 431, 670, 732, 749, 850, 903, 1076, 1208, 1234, 1320, 1434, 1638, 1717, 1829, 1965, 1974, 2000, 2044, 2123, 2187, 2310, 2319, 2389, 2532, 2576, 2637, 2646, 2690, 2725, 2824, 2850, 2903, 2951, 2973, 2995, 3199, 3278, 3379, 3605, 3614, 3737, 3763, 3862, 3976, 4180, 4259, 4400, 4453, 4512, 4861, 4870, 4905, 4997, 5118, 5175, 5219, 5254, 5276, 5366, 5392, 5502, 5524, 5550, 5741, 5820, 5917, 5987, 6077, 6147, 6165, 6266, 6292, 6404, 6492, 6624, 6736, 6837, 6929, 7151, 7300, 7399, 7447, 7647, 7695, 7717, 7796, 7895, 7921, 7974, 8044, 8053, 8079, 8123, 8336, 8380, 8437, 8459, 8663, 8685, 8707, 8791, 8929, 8938, 9008, 9039, 9043, 9153, 9291, 9366, 9370, 9471, 9524, 9697, 9816, 9941, 10011, 10055, 10189, 10259, 10347, 10437, 10463, 10507, 10582, 10608, 10755, 10808, 10834, 10878, 10909, 10913, 11010, 11100, 11153, 11210, 11245, 11267, 11298, 11458, 11515, 11537, 11572, 11763, 11820, 11899, 12156, 12226, 12235, 12358, 12384, 12483, 12753, 12801, 12979, 13049, 13137, 13243, 13381, 13469, 13491, 13629, 13682, 13708, 13739, 13787, 13796, 13987, 14009, 14013, 14044, 14053, 14132, 14158, 14292, 14362, 14441, 14698, 14707, 14755, 14777, 14887, 14955, 15025, 15082, 15113, 15218, 15330, 15550, 15614, 15772, 16020, 16055, 16268, 16303, 16338, 16516, 16542, 16586, 16595, 16674, 16731, 16834, 16869, 16957, 17001, 17227, 17249, 17284, 17306, 17442, 17497, 17554, 17581, 17616, 17664, 17829, 17943, 17987, 18081, 18092, 18160, 18314, 18474, 18562, 18606, 18632, 18810, 18845, 18854, 18880, 19045, 19071, 19124, 19128, 19203, 19229, 19376, 19455, 19499, 19530, 19534, 19598, 19756, 19787, 19831, 19866, 19888, 20079, 20088, 20136, 20158, 20193, 20371, 20610, 20689, 20777, 20847, 20856, 20979, 21174, 21273, 21374, 21422, 21600, 21670, 21905, 21927, 21958, 22002, 22090, 22250, 22281, 22329, 22347, 22408, 22417, 22472, 22595, 22630, 22665, 22674, 22735, 22753, 22790, 22913, 22948, 23152, 23218, 23319, 23328, 23398, 23545, 23576, 23677, 23703, 23815, 23903, 23951, 24235, 24340, 24393, 24810, 24845, 24889, 24924, 24959, 25137, 25194, 25216, 25332, 25442, 25464, 25490, 25521, 25747, 25848, 25857, 25905, 25927, 26050, 26105, 26245, 26344, 26406, 26450, 26564, 26689, 26713, 26777, 26935, 27240, 27339, 27387, 27418, 27466, 27488, 27666, 27745, 27749, 27824, 27861, 27997, 28019, 28076, 28151, 28219, 28276, 28390, 28399, 28469],
    17: [4358, 14114, 15921, 18766, 24801, 25791],
    23: [545, 929, 5581, 10233, 11616, 19734],
    39: [1443, 9719, 14371, 20316, 20406, 28524],
    49: [5324, 5838, 9976, 16011, 24129, 24711],
    57: [1443, 9719, 14371, 20316, 20406, 28524],
}


def cyc_conf(n, x, y):
    d = (x - y) % n
    return d == 0 or d == 1 or d == n - 1


def pow_conf(n, u, v):
    return all(cyc_conf(n, a, b) for a, b in zip(u, v))


def verify_base_c11():
    cells = {}
    w0 = [0] * 58
    for ty, nums in C11_BASE_RAW.items():
        assert len(set(nums)) == len(nums), f"Duplicate in C11 base cell {ty}"
        words = []
        for w in nums:
            assert 0 <= w < 1331
            words.append((w // 121, (w // 11) % 11, w % 11))
        for i in range(len(words)):
            for j in range(i + 1, len(words)):
                assert not pow_conf(11, words[i], words[j]), f"C11 inside conflict {ty} {i} {j}"
        cells[ty] = words
        w0[ty] = len(words)
    for a, wa in cells.items():
        for b, wb in cells.items():
            if TSEP[a][b]:
                for u in wa:
                    for v in wb:
                        assert not pow_conf(11, u, v), f"C11 cross conflict {a} {b}"
    assert {k: w0[k] for k in range(58) if w0[k]} == {
        1: 127, 3: 9, 5: 9, 9: 142, 17: 3, 23: 3, 39: 3, 49: 3, 57: 3
    }
    distinct_words = len({w for nums in C11_BASE_RAW.values() for w in nums})
    assert distinct_words == 282
    print(
        "[PASS] C_11^3 physical base: 302 typed entries (282 distinct words) "
        "across 9 active types, 0 inside or cross conflicts"
    )
    return w0


def verify_base_c13():
    def syn6(v):
        a, b, c, d, e, f = v
        return ((b + 11 * a) % 13, (d + 2 * c) % 13, e % 13, (f + 12 * a) % 13)

    # Project all 3^6 = 729 conflict offsets in {-1, 0, 1}^6 to the 483-element conflict set
    delta_phys = set()
    for dvec in itertools.product((-1, 0, 1), repeat=6):
        s = syn6(dvec)
        if s == (0, 0, 0, 0):
            assert dvec == (0, 0, 0, 0, 0, 0), f"Nonzero conflict in kernel: {dvec}"
        delta_phys.add(s)
    assert len(delta_phys) == 483, f"Expected |Delta_phys|=483, got {len(delta_phys)}"
    assert 13 ** 4 - len(delta_phys) == 28078

    # Verify closed-form complement predicate matches all 28,561 quotient differences
    apart_count = 0
    for d0, d1, d2, d3 in itertools.product(range(13), repeat=4):
        if 2 <= d2 <= 11 or 4 <= d1 <= 9:
            apart = True
        else:
            in_conflict = (
                ((d0 in (0, 1, 12)) and (d3 in (0, 1, 12)))
                or ((d0 in (10, 11, 12)) and (d3 in (11, 12, 0)))
                or ((d0 in (1, 2, 3)) and (d3 in (0, 1, 2)))
            )
            apart = not in_conflict
        assert apart == ((d0, d1, d2, d3) not in delta_phys)
        if apart:
            apart_count += 1
    assert apart_count == 28078

    # Verify explicit 169-word independent fiber bijection
    fiber0 = set()
    for a in range(13):
        for c in range(13):
            w = (a, (2 * a) % 13, c, (11 * c) % 13, 0, a)
            assert syn6(w) == (0, 0, 0, 0)
            fiber0.add(w)
    assert len(fiber0) == 169

    def sub_syn(s, t):
        return ((s[0] - t[0]) % 13, (s[1] - t[1]) % 13, (s[2] - t[2]) % 13, (s[3] - t[3]) % 13)

    cells = {}
    w0 = [0] * 58
    for ty, nums in C13_BASE_RAW.items():
        assert len(set(nums)) == len(nums), f"Duplicate syndrome in C13 cell {ty}"
        syns = []
        for n in nums:
            assert 0 <= n < 28561
            syns.append((n // 2197, (n // 169) % 13, (n // 13) % 13, n % 13))
        for i in range(len(syns)):
            for j in range(i + 1, len(syns)):
                assert sub_syn(syns[j], syns[i]) not in delta_phys, f"C13 inside conflict {ty} {i} {j}"
        cells[ty] = syns
        w0[ty] = 169 * len(syns)

    for a, sa in cells.items():
        for b, sb in cells.items():
            if TSEP[a][b]:
                for u in sa:
                    for v in sb:
                        assert sub_syn(v, u) not in delta_phys, f"C13 cross conflict {a} {b}"
    assert {k: w0[k] for k in range(58) if w0[k]} == {
        1: 58136, 3: 1859, 5: 1521, 9: 60502, 17: 1014, 23: 1014, 39: 1014, 49: 1014, 57: 1014
    }
    distinct_syns = len({s for nums in C13_BASE_RAW.values() for s in nums})
    assert distinct_syns == 746
    print(
        "[PASS] C_13^6 quotient base: 752 typed syndrome entries (746 distinct syndromes) "
        "x 169-word fibers, 483-element conflict set, 28,078-element complement, 0 conflicts"
    )
    return w0


def iroot_enclosure(M, D, prec):
    scale = 10 ** (prec * D)
    target = M * scale
    lo, hi = 0, 10 ** (prec + 2)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** D <= target:
            lo = mid
        else:
            hi = mid - 1
    assert lo ** D <= target < (lo + 1) ** D
    fmt = lambda x: str(x).zfill(prec + 1)[:-prec] + "." + str(x).zfill(prec + 1)[-prec:]
    return lo, fmt(lo), fmt(lo + 1)


def extract_lean_def_nat(lean_text, name):
    m = re.search(rf"(?m)^def\s+{re.escape(name)}\s*:\s*Nat\s*:=\s*(\d+)\s*$", lean_text)
    assert m is not None, f"Missing Lean literal def {name}"
    return int(m.group(1))


def verify_witness_json(json_path, lean_path, expected_cycle, expected_base_dim, w0, lean_cmp_map):
    sha = hashlib.sha256(json_path.read_bytes()).hexdigest()
    data = json.loads(json_path.read_text())
    assert data["cycle"] == expected_cycle
    assert data["base_dim"] == expected_base_dim

    rules = data["rules"]
    assert len(rules) == data["num_rules"]
    tot_rrows = 0
    parsed_rules = []
    for r in rules:
        rnm = r["name"]
        ar = r["arity"]
        assert ar in (2, 3)
        by_out = [[] for _ in range(58)]
        rows = []
        for row in r["rows"]:
            assert len(row) == ar + 1
            o = row[0]
            inp = tuple(row[1:])
            assert 0 <= o < 58 and all(0 <= x < 58 for x in inp)
            rows.append((o, inp))
            by_out[o].append(inp)
        tot_rrows += len(rows)
        for a in range(58):
            la = by_out[a]
            for i in range(len(la)):
                for j in range(i + 1, len(la)):
                    assert any(TSEP[la[i][c]][la[j][c]] for c in range(ar)), f"inside fail {rnm} out={a}"
            for b in range(a + 1, 58):
                if TSEP[a][b]:
                    lb = by_out[b]
                    for u in la:
                        for v in lb:
                            assert any(TSEP[u[c]][v[c]] for c in range(ar)), f"between fail {rnm} {a} vs {b}"
        parsed_rules.append((rnm, ar, rows))
    assert tot_rrows == data["num_rule_rows"]

    w0_sig = [0] * 58
    for t in range(58):
        w0_sig[SIG_TY[t]] = w0[t]

    nodes = data["nodes"]
    assert len(nodes) == data["num_nodes"]
    nodes_w = []
    nodes_d = []
    for node in nodes:
        kind = node["kind"]
        if kind == "BASE":
            ridx = node["rule_idx"]
            exp = node["exp"]
            assert ridx in (-1, -2) and exp == 1
            nodes_w.append(list(w0 if ridx == -1 else w0_sig))
            nodes_d.append(1)
        elif kind == "NODE":
            ridx = node["rule_idx"]
            ar = node["arity"]
            exp = node["exp"]
            ch = node["children"]
            assert len(ch) == ar
            for c in ch:
                assert 0 <= c < len(nodes_w)
            assert sum(nodes_d[c] for c in ch) == exp
            _, rar, rows = parsed_rules[ridx]
            assert rar == ar
            vec = [0] * 58
            for o, inp in rows:
                p = 1
                for c in range(ar):
                    p *= nodes_w[ch[c]][inp[c]]
                vec[o] += p
            nodes_w.append(vec)
            nodes_d.append(exp)
        else:
            raise ValueError(f"Unknown node kind {kind}")

    term = data["terminal"]
    tch = term["children"]
    assert len(tch) == 4 and all(0 <= c < len(nodes_w) for c in tch)
    trows = [tuple(r) for r in term["rows"]]
    assert len(trows) == data["num_terminal_rows"]
    for r in trows:
        assert len(r) == 4 and all(0 <= x < 58 for x in r)
    for i in range(len(trows)):
        ti = trows[i]
        for j in range(i + 1, len(trows)):
            tj = trows[j]
            assert (
                TSEP[ti[0]][tj[0]]
                or TSEP[ti[1]][tj[1]]
                or TSEP[ti[2]][tj[2]]
                or TSEP[ti[3]][tj[3]]
            ), f"Terminal conflict between rows {i} and {j}"

    child_exps = [nodes_d[c] for c in tch]
    assert child_exps == data["terminal_child_exponents"]
    E = sum(child_exps)
    D = expected_base_dim * E
    assert E == data["exponent"] and D == data["dimension"]

    M = 0
    for r in trows:
        M += (
            nodes_w[tch[0]][r[0]]
            * nodes_w[tch[1]][r[1]]
            * nodes_w[tch[2]][r[2]]
            * nodes_w[tch[3]][r[3]]
        )
    assert str(M) == data["exact_cardinality"]

    lo20_int, lo20_str, hi20_str = iroot_enclosure(M, D, 20)
    _, lo24_str, hi24_str = iroot_enclosure(M, D, 24)
    assert lo20_str == data["enclosure_20"]["lower"]
    assert hi20_str == data["enclosure_20"]["upper"]
    assert lo24_str == data["enclosure_24"]["lower"]
    assert hi24_str == data["enclosure_24"]["upper"]

    # Cross-check exact Lean literals
    lean_txt = lean_path.read_text()
    assert extract_lean_def_nat(lean_txt, "D_record") == D
    assert extract_lean_def_nat(lean_txt, "N_record") == M
    assert extract_lean_def_nat(lean_txt, "lo20_num") == lo20_int
    assert extract_lean_def_nat(lean_txt, "hi20_num") == lo20_int + 1

    print(f"\n[PASS] C_{expected_cycle} (D={D}, E={E}, child exps={child_exps})")
    print(f"  Witness JSON : {json_path.name} (SHA-256: {sha})")
    print(f"  DAG / Rules  : {len(nodes)} nodes, {len(rules)} rules ({tot_rrows} rows), {len(trows)} terminal 4-tuples")
    print(f"  Cardinality  : {len(str(M))} digits (matches Lean N_record)")
    print(f"  20-place enc : [{lo20_str}, {hi20_str})")
    print(f"  24-place enc : [{lo24_str}, {hi24_str})")

    for cmp_key, (lean_d_name, lean_s_name) in lean_cmp_map.items():
        cmp_obj = data["comparators"][cmp_key]
        prior_D = int(cmp_obj["dimension"])
        prior_S = int(cmp_obj["cardinality"])
        assert extract_lean_def_nat(lean_txt, lean_d_name) == prior_D
        assert extract_lean_def_nat(lean_txt, lean_s_name) == prior_S
        lhs = M ** prior_D
        rhs = prior_S ** D
        assert lhs > rhs, f"Cross-power check failed for {cmp_key}"
        r_new, _, _ = iroot_enclosure(M, D, 24)
        r_old, prior24_str, _ = iroot_enclosure(prior_S, prior_D, 24)
        gain_str = str(r_new - r_old).zfill(25)
        gain_fmt = gain_str[:-24] + "." + gain_str[-24:]
        print(
            f"  Comparator   : {cmp_obj['label']} (D={prior_D}, root={prior24_str}...)"
        )
        print(
            f"    Cross-power: M^{prior_D} > S^{D} holds (diff has {len(str(lhs - rhs))} digits, gain +{gain_fmt[:20]}...)"
        )


def main():
    t0 = time.time()
    repo_root = Path(__file__).resolve().parent.parent
    w0_c11 = verify_base_c11()
    w0_c13 = verify_base_c13()
    verify_witness_json(
        repo_root / "data" / "c11_d219_witness.json",
        repo_root / "lean" / "C11C13" / "CertC11.lean",
        11,
        3,
        w0_c11,
        {
            "pr428": ("D_pr428", "M_428"),
            "protti_r10": ("D_protti", "S_protti"),
        },
    )
    verify_witness_json(
        repo_root / "data" / "c13_d540_witness.json",
        repo_root / "lean" / "C11C13" / "CertC13.lean",
        13,
        6,
        w0_c13,
        {
            "inan": ("D_inan", "S_inan"),
        },
    )
    print(f"\nAll witness, base, enclosure, cross-power, and Lean literal checks passed in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
