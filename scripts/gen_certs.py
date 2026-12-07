#!/usr/bin/env python3
"""
Exact certificate generator and verifier for Karpenkov's 10-vertex framework.
Uses only Python standard library (fractions.Fraction).
Generates exact PLU certificates over Z and ZMod 1000003 for Lean 4.
"""
import argparse
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path

Q = 1000003

EDGES = [
    (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (0, 7),
    (0, 5), (1, 4), (2, 7), (3, 6),
    (5, 8), (7, 8), (1, 9), (3, 9), (8, 9),
]

PINNED_COLS = [c for c in range(20) if c not in (2, 3, 7)]
J_COLS = list(range(15)) + [16]  # {0..14, 16}

P_SQ = [
    (2, 3), (0, 0), (4, 7), (1, 0), (-3, 5),
    (1, 1), (5, -2), (0, 1), (8, 6), (2, -7),
]

P_REST = [
    (0, 0), (21, 441), (1, 1), (25, 625), (3, 9),
    (18, 324), (7, 49), (8, 6), (2, -7),
]

MU = -73151527680000

S19_VEC = [
    -2094400, 2842400, -3481940, 1243550, -452200, -3979360,
    1808800, -2487100, 4352425, -795872, 710600, 2340800,
    0, 0, 0, 0, 0,
]

TEST_PTS_6 = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1)]


def rigidity_matrix_int(pts):
    M = []
    for i, j in EDGES:
        row = [0] * 20
        xi, yi = pts[i]
        xj, yj = pts[j]
        row[2 * i] = xi - xj
        row[2 * i + 1] = yi - yj
        row[2 * j] = xj - xi
        row[2 * j + 1] = yj - yi
        M.append(row)
    return M


def pinned_matrix_int(pts):
    R = rigidity_matrix_int(pts)
    return [[row[c] for c in PINNED_COLS] for row in R]


def cofactor_matrix_int(pts, e_del):
    R = rigidity_matrix_int(pts)
    return [[R[r][c] for c in J_COLS] for r in range(17) if r != e_del]


def perm_sign(perm):
    n = len(perm)
    inv = 0
    for i in range(n):
        for j in range(i + 1, n):
            if perm[i] > perm[j]:
                inv += 1
    return 1 if inv % 2 == 0 else -1


def inv_perm(perm):
    inv = [0] * len(perm)
    for i, p in enumerate(perm):
        inv[p] = i
    return inv


def plu_zmod(A, mod=Q):
    n = len(A)
    U = [[x % mod for x in row] for row in A]
    L_inv = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    perm = list(range(n))

    for k in range(n):
        piv = None
        for r in range(k, n):
            if U[r][k] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix over ZMod Q")
        if piv != k:
            U[k], U[piv] = U[piv], U[k]
            perm[k], perm[piv] = perm[piv], perm[k]
            for j in range(k):
                L_inv[k][j], L_inv[piv][j] = L_inv[piv][j], L_inv[k][j]
        inv_p = pow(U[k][k], mod - 2, mod)
        for r in range(k + 1, n):
            if U[r][k] != 0:
                f = (U[r][k] * inv_p) % mod
                L_inv[r][k] = f
                for c in range(k, n):
                    U[r][c] = (U[r][c] - f * U[k][c]) % mod

    L = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i):
            s = 0
            for t in range(j, i):
                s = (s + L_inv[i][t] * L[t][j]) % mod
            L[i][j] = (-s) % mod

    Ap = [A[perm[i]] for i in range(n)]
    for i in range(n):
        for j in range(n):
            val = sum(L[i][t] * Ap[t][j] for t in range(n)) % mod
            assert val == U[i][j], f"PLU ZMod mismatch at {(i, j)}"

    prod_u = 1
    for i in range(n):
        prod_u = (prod_u * U[i][i]) % mod
    sgn = perm_sign(perm)
    det = (sgn * prod_u) % mod
    return L, perm, U, det


def plu_int(A):
    n = len(A)
    U_f = [[Fraction(x) for x in row] for row in A]
    L_inv = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    perm = list(range(n))

    for k in range(n):
        piv = None
        for r in range(k, n):
            if U_f[r][k] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix over Z")
        if piv != k:
            U_f[k], U_f[piv] = U_f[piv], U_f[k]
            perm[k], perm[piv] = perm[piv], perm[k]
            for j in range(k):
                L_inv[k][j], L_inv[piv][j] = L_inv[piv][j], L_inv[k][j]
        p = U_f[k][k]
        for r in range(k + 1, n):
            if U_f[r][k] != 0:
                f = U_f[r][k] / p
                L_inv[r][k] = f
                for c in range(k, n):
                    U_f[r][c] -= f * U_f[k][c]

    L_f = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i):
            L_f[i][j] = -sum(L_inv[i][t] * L_f[t][j] for t in range(j, i))

    L_int = [[0] * n for _ in range(n)]
    U_int = [[0] * n for _ in range(n)]
    for i in range(n):
        d = 1
        for j in range(n):
            d = lcm(d, L_f[i][j].denominator)
            d = lcm(d, U_f[i][j].denominator)
        for j in range(n):
            valL = L_f[i][j] * d
            valU = U_f[i][j] * d
            assert valL.denominator == 1 and valU.denominator == 1
            L_int[i][j] = valL.numerator
            U_int[i][j] = valU.numerator

    Ap = [A[perm[i]] for i in range(n)]
    for i in range(n):
        for j in range(n):
            val = sum(L_int[i][t] * Ap[t][j] for t in range(n))
            assert val == U_int[i][j]
    prod_L = 1
    prod_U = 1
    for i in range(n):
        prod_L *= L_int[i][i]
        prod_U *= U_int[i][i]
    sgn = perm_sign(perm)
    assert prod_U % prod_L == 0
    det = (prod_U // prod_L) * sgn
    return L_int, perm, U_int, det


def fmt_arr2d(M):
    return "#[\n  " + ",\n  ".join("#[" + ", ".join(str(x) for x in r) + "]" for r in M) + "\n]"


def fmt_arr1d(v):
    return "#[" + ", ".join(str(x) for x in v) + "]"


def fmt_pts_fn(name, pts):
    cases = "\n".join(f"  | {i} => ({x}, {y})" for i, (x, y) in enumerate(pts))
    return f"def {name} : Fin 10 → ℤ × ℤ\n{cases}\n"


def perm_to_swaps(perm):
    """Decompose permutation `perm` into a list of distinct swaps `[(a, b), ...]`
    such that applying them right-to-left (as in `applySwaps`) reproduces `perm`."""
    n = len(perm)
    cur = list(range(n))
    swaps = []
    # Note: applySwaps applies tail first, then head.
    # If we find swaps left-to-right on cur: swapping values cur[i] and perm[i] is left-multiplication,
    # whereas swapping positions i and cur.index(perm[i]) is right-multiplication!
    # Wait: (swap_0 * swap_1 * ... * swap_{m-1}) applies swap_{m-1} FIRST, then ... then swap_0 LAST!
    # So if we collect swaps for right-multiplication from cur = id to perm:
    # Step 1: perm_cur * swap(i, j) swaps positions i and j of cur.
    # Thus if cur_next = cur_prev composed with swap(i, j) on the right,
    # then cur_final(x) = cur_0(swap_0(...(swap_{m-1}(x)))) -> wait:
    # (s_0 * s_1)(x) = s_0(s_1(x)).
    # If we start with target = list(perm) and sort it to [0..n-1] by swapping positions,
    # OR let's just verify directly with apply_swaps_py!
    pos = list(perm)
    for i in range(n):
        if pos[i] != i:
            j = pos.index(i)
            pos[i], pos[j] = pos[j], pos[i]
            # Wait: pos_new(x) = pos_old(swap(i, j)(x)), so pos_old = pos_new * swap(i, j)
            swaps.append((i, j))
    swaps.reverse()
    # Verify:
    def apply_swaps_py(sw, x):
        for a, b in reversed(sw):
            if x == a:
                x = b
            elif x == b:
                x = a
        return x
    for i in range(n):
        assert apply_swaps_py(swaps, i) == perm[i], f"swap decomp failed at {i}"
    return swaps


def fmt_swaps(swaps):
    return "[" + ", ".join(f"({a}, {b})" for a, b in swaps) + "]"


def emit_plu_int_block(name, mat_expr, A, L, perm, U, d):
    n = len(L)
    swaps = perm_to_swaps(perm)
    return (
        f"private def {name}_A : Array (Array ℤ) := {fmt_arr2d(A)}\n"
        f"private def {name}_L : Array (Array ℤ) := {fmt_arr2d(L)}\n"
        f"private def {name}_U : Array (Array ℤ) := {fmt_arr2d(U)}\n"
        f"private def {name}_p : Array ℕ := {fmt_arr1d(perm)}\n"
        f"private def {name}_sw : List (ℕ × ℕ) := {fmt_swaps(swaps)}\n\n"
        f"private theorem {name}_check : checkPLUInt {n} ({mat_expr}) {name}_A {name}_L {name}_U {name}_p {name}_sw ({d}) = true := by decide\n\n"
        f"theorem {name}_det : (Matrix.of ({mat_expr})).det = {d} :=\n"
        f"  det_of_checkPLUInt ({mat_expr}) {name}_A {name}_L {name}_U {name}_p {name}_sw ({d}) {name}_check\n"
    )


def emit_plu_zmod_block(name, mat_expr, A, L, perm, U, d):
    n = len(L)
    swaps = perm_to_swaps(perm)
    return (
        f"private def {name}_A : Array (Array ℤ) := {fmt_arr2d(A)}\n"
        f"private def {name}_L : Array (Array ℤ) := {fmt_arr2d(L)}\n"
        f"private def {name}_U : Array (Array ℤ) := {fmt_arr2d(U)}\n"
        f"private def {name}_p : Array ℕ := {fmt_arr1d(perm)}\n"
        f"private def {name}_sw : List (ℕ × ℕ) := {fmt_swaps(swaps)}\n\n"
        f"private theorem {name}_check : checkPLUZMod {n} ({mat_expr}) {name}_A {name}_L {name}_U {name}_p {name}_sw ({d}) = true := by decide\n\n"
        f"theorem {name}_det_mod : ((Matrix.of ({mat_expr})).map (Int.cast : ℤ → ZMod q)).det = ({d} : ZMod q) :=\n"
        f"  det_of_checkPLUZMod ({mat_expr}) {name}_A {name}_L {name}_U {name}_p {name}_sw ({d}) {name}_check\n"
    )


def generate_certdata1():
    lines = [
        "import Karpenkov.MatrixCert",
        "",
        "/-! # Certificate Data 1: Tables 1, 3, and Appendix A.2 -/",
        "",
        "namespace Karpenkov.CertData1",
        "open Karpenkov.MatrixCert",
        "",
        fmt_pts_fn("P_sq", P_SQ),
        "def P_with0 (x y : ℤ) : Fin 10 → ℤ × ℤ",
        "  | 0 => (x, y)",
    ]
    for idx, (x, y) in enumerate(P_REST, start=1):
        lines.append(f"  | {idx} => ({x}, {y})")
    lines.append("")
    lines.append("def P_sq_col (a b c d : Fin 10) : Fin 10 → ℤ × ℤ := fun i =>")
    lines.append("  if i == a then (0, 0) else if i == b then (1, 0) else if i == c then (2, 0) else if i == d then (3, 1) else P_sq i")
    lines.append("")

    # Table 1
    A1 = pinned_matrix_int(P_SQ)
    L, perm, U, d = plu_int(A1)
    assert d == -295822016
    lines.append(emit_plu_int_block("table1", "pinnedMat P_sq", A1, L, perm, U, d))

    # Table 3
    t3 = [
        ("table3_135", [1, 3, 5], 7, -1152553500),
        ("table3_137", [1, 3, 7], 5, 2725203600),
        ("table3_157", [1, 5, 7], 3, 9992129760),
        ("table3_357", [3, 5, 7], 1, 4007633760),
    ]
    for name, coll, rem, exp in t3:
        P = list(P_SQ)
        P[coll[0]] = (0, 0)
        P[coll[1]] = (1, 0)
        P[coll[2]] = (2, 0)
        P[rem] = (3, 1)
        A3 = pinned_matrix_int(P)
        L3, p3, U3, d3 = plu_int(A3)
        assert d3 == exp
        expr = f"pinnedMat (P_sq_col {coll[0]} {coll[1]} {coll[2]} {rem})"
        lines.append(emit_plu_int_block(name, expr, A3, L3, p3, U3, d3))

    # Appendix A.2
    # (0,0) via zero row 0
    lines.append(
        "theorem a2_00_det : (Matrix.of (pinnedMat (P_with0 0 0))).det = 0 := by\n"
        "  apply Matrix.det_eq_zero_of_row_eq_zero (0 : Fin 17)\n"
        "  intro j\n"
        "  fin_cases j <;> decide\n"
    )
    a2_cases = [
        ("a2_10", 1, 0, -4279076),
        ("a2_m10", -1, 0, 4852438),
        ("a2_01", 0, 1, 2139235),
        ("a2_0m1", 0, -1, -2116349),
        ("a2_11", 1, 1, -2471688),
    ]
    for name, x, y, eq in a2_cases:
        P = [(x, y)] + P_REST
        A6 = pinned_matrix_int(P)
        L6, p6, U6, d6 = plu_int(A6)
        assert d6 == MU * eq
        lines.append(emit_plu_int_block(name, f"pinnedMat (P_with0 ({x}) ({y}))", A6, L6, p6, U6, d6))

    lines.append("end Karpenkov.CertData1")
    return "\n".join(lines) + "\n"


def generate_certdata2():
    lines = [
        "import Karpenkov.MatrixCert",
        "import Karpenkov.CertData1",
        "",
        "/-! # Certificate Data 2: Table 2 (Conic Determinants and Mixed Minors mod q) -/",
        "",
        "namespace Karpenkov.CertData2",
        "open Karpenkov.MatrixCert Karpenkov.CertData1",
        "",
        "def P_sq_repl (v : Fin 10) (x y : ℤ) : Fin 10 → ℤ × ℤ := fun i =>",
        "  if i == v then (x, y) else P_sq i",
        "",
        "def P_sq_shift1 (a : Fin 10) : Fin 10 → ℤ × ℤ := fun i =>",
        "  if i == a then ((P_sq i).1 + 1, (P_sq i).2) else P_sq i",
        "",
        "def P_sq_shift2 (a b : Fin 10) : Fin 10 → ℤ × ℤ := fun i =>",
        "  if i == a || i == b then ((P_sq i).1 + 1, (P_sq i).2) else P_sq i",
        "",
    ]

    # Table 2: 6 deg-3 vertices x 6 test points
    pt_names = ["00", "10", "m10", "01", "0m1", "11"]
    expected_detM = {0: 856207, 2: 386971, 4: 556209, 6: 724683, 8: 865422, 9: 760500}
    for v in [0, 2, 4, 6, 8, 9]:
        dvals = []
        for pname, (x, y) in zip(pt_names, TEST_PTS_6):
            P = list(P_SQ)
            P[v] = (x, y)
            M = pinned_matrix_int(P)
            zero_rows = [r for r in range(17) if all(val == 0 for val in M[r])]
            if zero_rows:
                r0 = zero_rows[0]
                dvals.append(0)
                lines.append(
                    f"theorem t2_v{v}_{pname}_det_mod : ((Matrix.of (pinnedMat (P_sq_repl {v} ({x}) ({y})))).map (Int.cast : ℤ → ZMod q)).det = (0 : ZMod q) := by\n"
                    f"  apply Matrix.det_eq_zero_of_row_eq_zero ({r0} : Fin 17)\n"
                    f"  intro j\n"
                    f"  fin_cases j <;> decide\n"
                )
            else:
                L, perm, U, d = plu_zmod(M)
                dvals.append(d)
                lines.append(emit_plu_zmod_block(f"t2_v{v}_{pname}", f"pinnedMat (P_sq_repl {v} ({x}) ({y}))", M, L, perm, U, d))
        # Verify det M_v mod q
        inv2 = pow(2, Q - 2, Q)
        f0, f10, fm10, f01, f0m1, f11 = dvals
        f = f0
        a = ((f10 + fm10 - 2 * f) * inv2) % Q
        d_lin = ((f10 - fm10) * inv2) % Q
        c = ((f01 + f0m1 - 2 * f) * inv2) % Q
        e = ((f01 - f0m1) * inv2) % Q
        b = (f11 - a - c - d_lin - e - f) % Q
        dm = (2*a*(2*c*2*f - e*e) - b*(b*2*f - e*d_lin) + d_lin*(b*e - 2*c*d_lin)) % Q
        assert dm == expected_detM[v]

    # Mixed minors: P_sq_{0}, P_sq_{v}, P_sq_{0,v}
    expected_minor = {2: 531221, 4: 799660, 6: 618082, 8: 827748, 9: 827294}
    def shift_P(S):
        return [(p[0] + 1, p[1]) if idx in S else p for idx, p in enumerate(P_SQ)]

    _, _, _, d_base = plu_zmod(pinned_matrix_int(P_SQ))
    M0 = pinned_matrix_int(shift_P({0}))
    L0, p0, U0, d0 = plu_zmod(M0)
    lines.append(emit_plu_zmod_block("t2_shift_0", "pinnedMat (P_sq_shift1 0)", M0, L0, p0, U0, d0))
    for v in [2, 4, 6, 8, 9]:
        Mv = pinned_matrix_int(shift_P({v}))
        Lv, pv, Uv, dv = plu_zmod(Mv)
        lines.append(emit_plu_zmod_block(f"t2_shift_{v}", f"pinnedMat (P_sq_shift1 {v})", Mv, Lv, pv, Uv, dv))
        M0v = pinned_matrix_int(shift_P({0, v}))
        L0v, p0v, U0v, d0v = plu_zmod(M0v)
        lines.append(emit_plu_zmod_block(f"t2_shift_0_{v}", f"pinnedMat (P_sq_shift2 0 {v})", M0v, L0v, p0v, U0v, d0v))
        mm = (d_base * d0v - d0 * dv) % Q
        assert mm == expected_minor[v]

    lines.append("end Karpenkov.CertData2")
    return "\n".join(lines) + "\n"


def generate_certdata4():
    lines = [
        "import Karpenkov.MatrixCert",
        "import Karpenkov.CertData1",
        "",
        "/-! # Certificate Data 4: Table 4 and Cube Rank Certificates -/",
        "",
        "namespace Karpenkov.CertData4",
        "open Karpenkov.MatrixCert Karpenkov.CertData1",
        "",
        "def P19_pts : Fin 10 → ℤ × ℤ := P_with0 19 361",
        "",
        "def D20 : ℤ := 1773059",
        "def x20_num : ℤ := 37990083",
        "def y20_num : ℤ := 759801660",
        "",
        "/-- Integer-cleared rigidity matrix at `P(20)`: rows `0, 7, 8` (incident to vertex 0) are scaled by `D20`. -/",
        "def R20Z (e : Fin 17) (c : Fin 20) : ℤ :=",
        "  if e == 0 || e == 7 || e == 8 then",
        "    rigidityEntry (fun i => if i == 0 then (x20_num, y20_num) else (D20 * (P19_pts i).1, D20 * (P19_pts i).2)) e c",
        "  else",
        "    rigidityEntry P19_pts e c",
        "",
        "def cofactorSub20Z (e : Fin 17) : Fin 16 → Fin 16 → ℤ :=",
        "  fun r c => R20Z (e.succAbove r) (jColFn c)",
        "",
        f"def s19_vec : Array ℤ := {fmt_arr1d(S19_VEC)}",
        "",
        "theorem s19_in_kernel : (List.finRange 20).all (fun c =>",
        "    dotF 17 (fun e => s19_vec.getD e.1 0) (fun e => rigidityEntry P19_pts e c) == 0) = true := by decide",
        "",
    ]

    # P19 data
    P19 = [(19, 361)] + P_REST
    # s01(P19) = (-1)^0 det R_{0,J} = +det(cofactorSub P19 0)
    M19_0 = cofactor_matrix_int(P19, 0)
    L19, p19, U19, d19 = plu_zmod(M19_0)
    assert d19 == 25518
    lines.append(emit_plu_zmod_block("p19_cof0", "cofactorSub P19_pts 0", M19_0, L19, p19, U19, d19))

    # P20 data: compute R20Z in Python and match exactly
    D20 = 1773059
    x20_num = 37990083
    y20_num = 759801660
    R20Z_py = []
    for e_idx, (i, j) in enumerate(EDGES):
        row = [0] * 20
        if e_idx in (0, 7, 8):
            pts_scaled = [(x20_num, y20_num)] + [(D20 * x, D20 * y) for x, y in P_REST]
            xi, yi = pts_scaled[i]
            xj, yj = pts_scaled[j]
        else:
            xi, yi = P19[i]
            xj, yj = P19[j]
        row[2 * i] = xi - xj
        row[2 * i + 1] = yi - yj
        row[2 * j] = xj - xi
        row[2 * j + 1] = yj - yi
        R20Z_py.append(row)

    invD20 = pow(D20 % Q, Q - 2, Q)
    s20_mod = []
    for e_idx in range(17):
        sub = [[R20Z_py[r][c] for c in J_COLS] for r in range(17) if r != e_idx]
        Le, pe, Ue, de = plu_zmod(sub)
        lines.append(emit_plu_zmod_block(f"p20_cof{e_idx}", f"cofactorSub20Z {e_idx}", sub, Le, pe, Ue, de))
        # true s_e(P20) mod q = (-1)^e * de * invD20^k where k = 2 if e in {0,7,8} else 3
        k = 2 if e_idx in (0, 7, 8) else 3
        sgn = 1 if e_idx % 2 == 0 else -1
        true_se = (sgn * de * pow(invD20, k, Q)) % Q
        s20_mod.append(true_se)

    assert s20_mod[0] == 265862
    S20_mod = 1
    for x in s20_mod:
        S20_mod = (S20_mod * x * x) % Q
    assert S20_mod == 234866

    # Cube rank 11 at P19: take first 11 rows (0..10) and columns [0..10] or pick invertible 11x11
    R19 = rigidity_matrix_int(P19)
    cube19_rows = list(range(11))  # 11 edges of cube (0..10)
    # Find 11 cols in 0..15 with det != 0 mod Q
    chosen_cols11 = [c for c in range(16) if c not in (2, 3, 7, 8, 12)]  # try removing pinned/extra
    # Actually pick deterministically first 11 cols from a valid list
    for drop in combinations(range(16), 5):
        cols11 = [c for c in range(16) if c not in drop]
        sub11 = [[R19[r][c] for c in cols11] for r in cube19_rows]
        try:
            L11, p11, U11, d11 = plu_zmod(sub11)
            chosen_cols11 = cols11
            break
        except ValueError:
            continue
    lines.append(f"def cube19Cols : Array ℕ := {fmt_arr1d(chosen_cols11)}")
    lines.append("def cube19Sub : Fin 11 → Fin 11 → ℤ := fun r c =>")
    lines.append("  rigidityEntry P19_pts ⟨r.1, by omega⟩ ⟨cube19Cols.getD c.1 0 % 20, Nat.mod_lt _ (by decide)⟩")
    lines.append(emit_plu_zmod_block("cube19_rank11", "cube19Sub", sub11, L11, p11, U11, d11))

    # Cube rank 12 at (i, i^2) for 0..7
    P_comp = [(i, i * i) for i in range(8)] + [(0, 0), (0, 0)]
    R_comp = rigidity_matrix_int(P_comp)
    for drop in combinations(range(16), 4):
        cols12 = [c for c in range(16) if c not in drop]
        sub12 = [[R_comp[r][c] for c in cols12] for r in range(12)]
        try:
            L12, p12, U12, d12 = plu_zmod(sub12)
            chosen_cols12 = cols12
            break
        except ValueError:
            continue
    lines.append(fmt_pts_fn("P_comp", P_comp))
    lines.append(f"def cubeCompCols : Array ℕ := {fmt_arr1d(chosen_cols12)}")
    lines.append("def cubeCompSub : Fin 12 → Fin 12 → ℤ := fun r c =>")
    lines.append("  rigidityEntry P_comp ⟨r.1, by omega⟩ ⟨cubeCompCols.getD c.1 0 % 20, Nat.mod_lt _ (by decide)⟩")
    lines.append(emit_plu_zmod_block("cubeComp_rank12", "cubeCompSub", sub12, L12, p12, U12, d12))

    lines.append("end Karpenkov.CertData4")
    return "\n".join(lines) + "\n"


def run_check():
    L, perm, U, d = plu_int(pinned_matrix_int(P_SQ))
    assert d == -295822016
    print("Table 1 OK:", d)
    # Test generating all 3 files
    root = Path(__file__).resolve().parent.parent / "Karpenkov"
    (root / "CertData1.lean").write_text(generate_certdata1())
    (root / "CertData2.lean").write_text(generate_certdata2())
    (root / "CertData4.lean").write_text(generate_certdata4())
    print("Generated CertData1.lean, CertData2.lean, CertData4.lean!")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    run_check()
