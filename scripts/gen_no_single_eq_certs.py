#!/usr/bin/env python3
"""
Exact certificate generator for the non-existence of a single strong geometric
equation / Cayley factorization for Karpenkov's 10-vertex framework.

Uses only the Python standard library. Produces `Karpenkov/CertData5.lean` with:
- The 19 admissible vertex-join lines `L2` and 26 admissible line-meet points `L4`.
- A compressed set of integer unstressed witness placements (with coordinates in [-9, 9])
  together with explicit 17x17 inverse matrices modulo 101 for `pinnedMat`.
- Witness assignment tables covering all 756 killed pairs (26 in L1xL1, 260 in L1xL4,
  325 in L4xL4, and 145 in L2xL2).
- Precomputed exact integer vectors at `P_sq` and mod-1000003 vectors at `H20`
  verifying all 8,793 terminal roots (`7140 + 969 + 684`).
"""
import random
from itertools import combinations
from pathlib import Path

P_PRIME = 101
Q_PRIME = 1000003

EDGES = [
    (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (0, 7),
    (0, 5), (1, 4), (2, 7), (3, 6),
    (5, 8), (7, 8), (1, 9), (3, 9), (8, 9),
]
PINNED_COLS = [c for c in range(20) if c not in (2, 3, 7)]
L2 = sorted(set(EDGES) | {(1, 3), (5, 7)})
L2_SET = set(L2)
assert len(L2) == 19

P_SQ = [
    (2, 3), (0, 0), (4, 7), (1, 0), (-3, 5),
    (1, 1), (5, -2), (0, 1), (8, 6), (2, -7),
]
D20 = 1773059
H20 = [
    (37990083, 759801660, D20),
    (0, 0, 1), (21, 441, 1), (1, 1, 1), (25, 625, 1),
    (3, 9, 1), (18, 324, 1), (7, 49, 1), (8, 6, 1), (2, -7, 1),
]


def cross3(a, b):
    return (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0])


def dot3(a, b):
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]


def det3(a, b, c):
    return dot3(a, cross3(b, c))


def cross3_m(a, b, q=Q_PRIME):
    return (
        (a[1]*b[2] - a[2]*b[1]) % q,
        (a[2]*b[0] - a[0]*b[2]) % q,
        (a[0]*b[1] - a[1]*b[0]) % q,
    )


def dot3_m(a, b, q=Q_PRIME):
    return (a[0]*b[0] + a[1]*b[1] + a[2]*b[2]) % q


def det3_m(a, b, c, q=Q_PRIME):
    return dot3_m(a, cross3_m(b, c, q), q)


def pinned_mat_mod(P, p=P_PRIME):
    M = []
    for (i, j) in EDGES:
        row = [0] * 20
        dx = (P[i][0] - P[j][0]) % p
        dy = (P[i][1] - P[j][1]) % p
        row[2*i] = dx
        row[2*i + 1] = dy
        row[2*j] = (-dx) % p
        row[2*j + 1] = (-dy) % p
        M.append([row[c] for c in PINNED_COLS])
    return M


def mat_inv_mod(M, p=P_PRIME):
    n = len(M)
    A = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] % p != 0:
                piv = r
                break
        if piv is None:
            return None
        A[col], A[piv] = A[piv], A[col]
        inv = pow(A[col][col], p - 2, p)
        A[col] = [(x * inv) % p for x in A[col]]
        for r in range(n):
            if r != col and A[r][col]:
                f = A[r][col]
                A[r] = [(A[r][k] - f * A[col][k]) % p for k in range(2 * n)]
    return [row[n:] for row in A]


def compute_L4():
    rng = random.Random(2026)
    L4 = []
    for i, j in combinations(range(19), 2):
        verts = sorted(set(L2[i]) | set(L2[j]))
        killed = False
        for _ in range(40):
            P = [(rng.randint(-15, 15), rng.randint(-15, 15)) for _ in range(10)]
            a, b = rng.randint(1, 4), rng.randint(-4, 4)
            for w in verts:
                t = rng.randint(-15, 15)
                P[w] = (t, a * t + b)
            if mat_inv_mod(pinned_mat_mod(P)) is not None:
                killed = True
                break
        if not killed:
            L4.append((i, j))
    assert len(L4) == 26
    return L4


def main():
    L4 = compute_L4()
    L4_SET = set(L4)

    targets = set()
    for a, b in combinations(range(36), 2):
        if a < 10 and b < 10 and (a, b) in L2_SET:
            continue
        targets.add(('J', a, b))
    for i, j in combinations(range(19), 2):
        if (i, j) not in L4_SET:
            targets.add(('M', i, j))
    assert len(targets) == 756

    def eval_all(P):
        H = [(x, y, 1) for (x, y) in P]
        lines = [cross3(H[u], H[v]) for (u, v) in L2]
        pts = H + [cross3(lines[i], lines[j]) for (i, j) in L4]
        return pts, lines

    def killed_by(P):
        pts, lines = eval_all(P)
        k = set()
        for a, b in combinations(range(36), 2):
            if a < 10 and b < 10 and (a, b) in L2_SET:
                continue
            if cross3(pts[a], pts[b]) == (0, 0, 0):
                k.add(('J', a, b))
        for i, j in combinations(range(19), 2):
            if (i, j) not in L4_SET:
                if cross3(lines[i], lines[j]) == (0, 0, 0):
                    k.add(('M', i, j))
        return k

    rng = random.Random(202608)
    candidates = []

    def try_add(P):
        if mat_inv_mod(pinned_mat_mod(P)) is not None:
            k = killed_by(P)
            if k:
                candidates.append((P, k))
                return True
        return False

    # Rich candidate pool on small grids, horizontal/vertical bands, and stars
    for _ in range(5000):
        g = rng.choice([2, 3, 4])
        P = [(rng.randint(0, g), rng.randint(0, g)) for _ in range(10)]
        try_add(P)

    for _ in range(2500):
        ys = rng.sample(range(-3, 4), rng.choice([2, 3]))
        P = [(rng.randint(-4, 4), rng.choice(ys)) for _ in range(10)]
        try_add(P)

    for hub in range(10):
        for _ in range(200):
            dirs = [(rng.randint(1, 3), rng.randint(-3, 3)) for _ in range(rng.choice([2, 3]))]
            P = [None] * 10
            P[hub] = (0, 0)
            for u in range(10):
                if u == hub:
                    continue
                d = rng.choice(dirs)
                t = rng.choice([-2, -1, 1, 2])
                P[u] = (t * d[0], t * d[1])
            try_add(P)

    covered = set()
    for _, k in candidates:
        covered |= k
    remaining = targets - covered
    print(f"Bulk pool size: {len(candidates)}, remaining uncovered: {len(remaining)}")

    for tgt in sorted(remaining):
        kind, x, y = tgt
        found = False
        if kind == 'M':
            verts = sorted(set(L2[x]) | set(L2[y]))
            for _ in range(100):
                P = [(rng.randint(-6, 6), rng.randint(-6, 6)) for _ in range(10)]
                for w in verts:
                    P[w] = (rng.randint(-6, 6), 0)
                if mat_inv_mod(pinned_mat_mod(P)) is not None and tgt in killed_by(P):
                    candidates.append((P, killed_by(P)))
                    found = True
                    break
        elif kind == 'J' and x < 10 and y < 10:
            for _ in range(100):
                P = [(rng.randint(-6, 6), rng.randint(-6, 6)) for _ in range(10)]
                P[y] = P[x]
                if mat_inv_mod(pinned_mat_mod(P)) is not None and tgt in killed_by(P):
                    candidates.append((P, killed_by(P)))
                    found = True
                    break
        elif kind == 'J' and x < 10 and y >= 10:
            A = L4[y - 10]
            l1, l2 = L2[A[0]], L2[A[1]]
            vs = set(l1) | set(l2)
            for _ in range(120):
                P = [(rng.randint(-6, 6), rng.randint(-6, 6)) for _ in range(10)]
                if x not in vs:
                    P[x] = (0, 0)
                    d1 = (rng.randint(1, 3), rng.randint(-3, 3))
                    d2 = (rng.randint(1, 3), rng.randint(-3, 3))
                    P[l1[0]] = d1
                    P[l1[1]] = (-2 * d1[0], -2 * d1[1])
                    P[l2[0]] = d2
                    P[l2[1]] = (-2 * d2[0], -2 * d2[1])
                else:
                    other = l2 if x in l1 else l1
                    for u in (x, other[0], other[1]):
                        P[u] = (rng.randint(-6, 6), 0)
                if mat_inv_mod(pinned_mat_mod(P)) is not None and tgt in killed_by(P):
                    candidates.append((P, killed_by(P)))
                    found = True
                    break
        elif kind == 'J' and x >= 10 and y >= 10:
            A, B = L4[x - 10], L4[y - 10]
            lines = sorted(set([A[0], A[1], B[0], B[1]]))
            parent = list(range(10))
            def find(z):
                while parent[z] != z:
                    parent[z] = parent[parent[z]]
                    z = parent[z]
                return z
            for li in lines:
                u, v = L2[li]
                pu, pv = find(u), find(v)
                if pu != pv:
                    parent[pu] = pv
            used = set()
            for li in lines:
                used.update(L2[li])
            for att in range(200):
                P = [(rng.randint(-6, 6), rng.randint(-6, 6)) for _ in range(10)]
                if att < 100:
                    comp_y = {}
                    for u in used:
                        r = find(u)
                        if r not in comp_y:
                            comp_y[r] = rng.randint(-4, 4)
                        P[u] = (rng.randint(-6, 6), comp_y[r])
                else:
                    deg = {}
                    for li in lines:
                        for u in L2[li]:
                            deg[u] = deg.get(u, 0) + 1
                    hi = [u for u, d in deg.items() if d >= 2]
                    if hi:
                        hub = rng.choice(hi)
                        P[hub] = (0, 0)
                        for li in lines:
                            u, v = L2[li]
                            if hub not in (u, v):
                                d = (rng.randint(1, 3), rng.randint(-3, 3))
                                P[u] = d
                                P[v] = (-2 * d[0], -2 * d[1])
                if mat_inv_mod(pinned_mat_mod(P)) is not None and tgt in killed_by(P):
                    candidates.append((P, killed_by(P)))
                    found = True
                    break
        assert found, f"Could not kill {tgt}"

    # Greedy set cover
    uncovered = set(targets)
    chosen_raw = []
    while uncovered:
        best_i = max(range(len(candidates)), key=lambda i: len(candidates[i][1] & uncovered))
        P, k = candidates[best_i]
        chosen_raw.append((P, k))
        uncovered -= k

    # Redundancy pruning
    kept = []
    for i in range(len(chosen_raw)):
        others = set()
        for j in range(len(chosen_raw)):
            if j != i:
                others |= chosen_raw[j][1]
        if targets - others:
            kept.append(chosen_raw[i])

    # Double-check cover & build witness assignments
    witnesses = [P for P, _ in kept]
    W = len(witnesses)
    print(f"Final witness count: W = {W}")

    invs = []
    for w, P in enumerate(witnesses):
        M = pinned_mat_mod(P)
        inv = mat_inv_mod(M)
        assert inv is not None
        # Verify M * inv == I mod P_PRIME
        for r in range(17):
            for c in range(17):
                s = sum(M[r][k] * inv[k][c] for k in range(17)) % P_PRIME
                assert s == (1 if r == c else 0)
        invs.append(inv)

    # Assign each target to its first killing witness
    join_wit = [[W for _ in range(36)] for _ in range(36)]
    meet_wit = [[W for _ in range(19)] for _ in range(19)]
    for w, (P, kset) in enumerate(kept):
        for tgt in kset:
            if tgt[0] == 'J':
                _, a, b = tgt
                if join_wit[a][b] == W:
                    join_wit[a][b] = w
            else:
                _, i, j = tgt
                if meet_wit[i][j] == W:
                    meet_wit[i][j] = w

    for a, b in combinations(range(36), 2):
        if a < 10 and b < 10 and (a, b) in L2_SET:
            continue
        assert join_wit[a][b] < W
    for i, j in combinations(range(19), 2):
        if (i, j) not in L4_SET:
            assert meet_wit[i][j] < W

    # Precompute exact vectors at P_SQ and mod-Q vectors at H20
    H_sq = [(x, y, 1) for (x, y) in P_SQ]
    lines_sq = [cross3(H_sq[u], H_sq[v]) for (u, v) in L2]
    pts_sq = H_sq + [cross3(lines_sq[i], lines_sq[j]) for (i, j) in L4]

    H20_m = [(x % Q_PRIME, y % Q_PRIME, z % Q_PRIME) for (x, y, z) in H20]
    lines_20 = [cross3_m(H20_m[u], H20_m[v]) for (u, v) in L2]
    pts_20 = H20_m + [cross3_m(lines_20[i], lines_20[j]) for (i, j) in L4]

    # Sanity-check all 8793 roots
    for a, b, c in combinations(range(36), 3):
        assert det3_m(pts_20[a], pts_20[b], pts_20[c]) != 0 or det3(pts_sq[a], pts_sq[b], pts_sq[c]) == 0
    for i, j, k in combinations(range(19), 3):
        assert det3_m(lines_20[i], lines_20[j], lines_20[k]) != 0 or det3(lines_sq[i], lines_sq[j], lines_sq[k]) == 0
    for p in range(36):
        for l in range(19):
            assert dot3_m(pts_20[p], lines_20[l]) != 0 or dot3(pts_sq[p], lines_sq[l]) == 0
    print("All 756 pairs and 8,793 roots double-checked!")

    # Emit Karpenkov/CertData5.lean
    out = []
    out.append("import Karpenkov.CertData1")
    out.append("")
    out.append("/-!")
    out.append("# Certificate Data 5: Non-Existence of a Single Strong Geometric Equation")
    out.append("")
    out.append(f"Auto-generated by `scripts/gen_no_single_eq_certs.py` ({W} compressed unstressed witnesses")
    out.append("with exact 17×17 inverse matrices modulo 101, covering all 756 non-admissible join/meet pairs,")
    out.append("plus precomputed exact vectors at `P_sq` and mod-`1000003` vectors at `H20` for all 8,793 roots).")
    out.append("-/")
    out.append("")
    out.append("namespace Karpenkov.CertData5")
    out.append("open Karpenkov.MatrixCert Karpenkov.CertData1")
    out.append("")
    out.append("def p101 : ℕ := 101")
    out.append("")
    out.append("theorem p101_prime : Nat.Prime p101 := by norm_num [p101]")
    out.append("")
    out.append("instance : Fact (Nat.Prime p101) := ⟨p101_prime⟩")
    out.append("")
    l2_str = ", ".join(f"({u}, {v})" for (u, v) in L2)
    out.append(f"def l2Pairs : Array (Fin 10 × Fin 10) := #[{l2_str}]")
    out.append("")
    out.append("def l2Pair (i : Fin 19) : Fin 10 × Fin 10 := l2Pairs.getD i.1 (0, 0)")
    out.append("")
    l4_str = ", ".join(f"({i}, {j})" for (i, j) in L4)
    out.append(f"def l4Pairs : Array (Fin 19 × Fin 19) := #[{l4_str}]")
    out.append("")
    out.append("def l4Pair (i : Fin 26) : Fin 19 × Fin 19 := l4Pairs.getD i.1 (0, 0)")
    out.append("")
    out.append(f"def numWitnesses : ℕ := {W}")
    out.append("")
    out.append("def witPts : Array (Array (ℤ × ℤ)) := #[")
    for w, P in enumerate(witnesses):
        pts_s = ", ".join(f"({x}, {y})" for (x, y) in P)
        comma = "," if w + 1 < W else ""
        out.append(f"  #[{pts_s}]{comma}")
    out.append("]")
    out.append("")
    out.append("def witPlacement (w : Fin numWitnesses) (v : Fin 10) : ℤ × ℤ :=")
    out.append("  (witPts.getD w.1 #[]).getD v.1 (0, 0)")
    out.append("")
    for w, inv in enumerate(invs):
        out.append(f"private def witInv_{w} : Array (Array ℕ) := #[")
        for r, row in enumerate(inv):
            row_s = ", ".join(str(x) for x in row)
            rcomma = "," if r + 1 < 17 else ""
            out.append(f"  #[{row_s}]{rcomma}")
        out.append("]")
    out.append("")
    out.append("def witInvOf (w : Fin numWitnesses) : Array (Array ℕ) :=")
    out.append("  match w.1 with")
    for w in range(W):
        out.append(f"  | {w} => witInv_{w}")
    out.append("  | _ => #[]")
    out.append("")
    out.append("def joinWitTable : Array (Array ℕ) := #[")
    for a in range(36):
        row_s = ", ".join(str(x) for x in join_wit[a])
        comma = "," if a + 1 < 36 else ""
        out.append(f"  #[{row_s}]{comma}")
    out.append("]")
    out.append("")
    out.append("def meetWitTable : Array (Array ℕ) := #[")
    for i in range(19):
        row_s = ", ".join(str(x) for x in meet_wit[i])
        comma = "," if i + 1 < 19 else ""
        out.append(f"  #[{row_s}]{comma}")
    out.append("]")
    out.append("")
    out.append("def H20Z : Fin 10 → ℤ × ℤ × ℤ")
    for idx, (x, y, z) in enumerate(H20):
        out.append(f"  | {idx} => ({x}, {y}, {z})")
    out.append("")
    out.append("def linesSqZ : Array (ℤ × ℤ × ℤ) := #[")
    for idx, (x, y, z) in enumerate(lines_sq):
        comma = "," if idx + 1 < 19 else ""
        out.append(f"  ({x}, {y}, {z}){comma}")
    out.append("]")
    out.append("")
    out.append("def ptsSqZ : Array (ℤ × ℤ × ℤ) := #[")
    for idx, (x, y, z) in enumerate(pts_sq):
        comma = "," if idx + 1 < 36 else ""
        out.append(f"  ({x}, {y}, {z}){comma}")
    out.append("]")
    out.append("")
    out.append("def lines20Q : Array (ℕ × ℕ × ℕ) := #[")
    for idx, (x, y, z) in enumerate(lines_20):
        comma = "," if idx + 1 < 19 else ""
        out.append(f"  ({x}, {y}, {z}){comma}")
    out.append("]")
    out.append("")
    out.append("def pts20Q : Array (ℕ × ℕ × ℕ) := #[")
    for idx, (x, y, z) in enumerate(pts_20):
        comma = "," if idx + 1 < 36 else ""
        out.append(f"  ({x}, {y}, {z}){comma}")
    out.append("]")
    out.append("")
    # Add sparse inverse checker, pair zero checkers, and root checkers directly in CertData5!
    # Precompute the <=4 nonzero pinned column indices for each edge row
    out.append("/-- Columns of `pinnedMat` that can be nonzero in row `r` (at most 4 entries). -/")
    out.append("def pinnedRowCols (r : Fin 17) : List (Fin 17) :=")
    out.append("  match r.1 with")
    for r, (u, v) in enumerate(EDGES):
        cols = [k for k, c in enumerate(PINNED_COLS) if (c // 2) in (u, v)]
        cols_s = ", ".join(str(k) for k in cols)
        out.append(f"  | {r} => [{cols_s}]")
    out.append("  | _ => []")
    out.append("")
    out.append("def mod101Int (x : ℤ) : ℕ := ((x % 101 + 101) % 101).toNat")
    out.append("")
    out.append("def sparseDot101 (P : Fin 10 → ℤ × ℤ) (B : Array (Array ℕ)) (r c : Fin 17) : ℕ :=")
    out.append("  (pinnedRowCols r).foldl (fun acc k =>")
    out.append("    (acc + mod101Int (pinnedMat P r k) * ((B.getD k.1 #[]).getD c.1 0)) % 101) 0")
    out.append("")
    out.append("def checkWitInv (w : Fin numWitnesses) : Bool :=")
    out.append("  let P := witPlacement w")
    out.append("  let B := witInvOf w")
    out.append("  (List.finRange 17).all fun r =>")
    out.append("    (List.finRange 17).all fun c =>")
    out.append("      sparseDot101 P B r c == (if r == c then 1 else 0)")
    out.append("")
    out.append("def cross3T (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=")
    out.append("  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)")
    out.append("")
    out.append("def dot3T (a b : ℤ × ℤ × ℤ) : ℤ :=")
    out.append("  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2")
    out.append("")
    out.append("def det3T (a b c : ℤ × ℤ × ℤ) : ℤ :=")
    out.append("  dot3T a (cross3T b c)")
    out.append("")
    out.append("def cross3ModQ (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=")
    out.append("  let q : ℤ := 1000003")
    out.append("  let x := (((a.2.1 : ℤ) * b.2.2 - (a.2.2 : ℤ) * b.2.1) % q + q) % q")
    out.append("  let y := (((a.2.2 : ℤ) * b.1 - (a.1 : ℤ) * b.2.2) % q + q) % q")
    out.append("  let z := (((a.1 : ℤ) * b.2.1 - (a.2.1 : ℤ) * b.1) % q + q) % q")
    out.append("  (x.toNat, y.toNat, z.toNat)")
    out.append("")
    out.append("def dot3ModQ (a b : ℕ × ℕ × ℕ) : ℕ :=")
    out.append("  (a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2) % 1000003")
    out.append("")
    out.append("def det3ModQ (a b c : ℕ × ℕ × ℕ) : ℕ :=")
    out.append("  dot3ModQ a (cross3ModQ b c)")
    out.append("")
    out.append("def evalLineZ (P : Fin 10 → ℤ × ℤ) (i : Fin 19) : ℤ × ℤ × ℤ :=")
    out.append("  let (u, v) := l2Pair i")
    out.append("  cross3T ((P u).1, (P u).2, 1) ((P v).1, (P v).2, 1)")
    out.append("")
    out.append("def evalPtZ (P : Fin 10 → ℤ × ℤ) (k : Fin 36) : ℤ × ℤ × ℤ :=")
    out.append("  if h : k.1 < 10 then")
    out.append("    let v : Fin 10 := ⟨k.1, h⟩")
    out.append("    ((P v).1, (P v).2, 1)")
    out.append("  else")
    out.append("    let (i, j) := l4Pair ⟨k.1 - 10, by omega⟩")
    out.append("    cross3T (evalLineZ P i) (evalLineZ P j)")
    out.append("")
    out.append("def H20Q (v : Fin 10) : ℕ × ℕ × ℕ :=")
    out.append("  let t := H20Z v")
    out.append("  let q : ℤ := 1000003")
    out.append("  (((t.1 % q + q) % q).toNat, ((t.2.1 % q + q) % q).toNat, ((t.2.2 % q + q) % q).toNat)")
    out.append("")
    out.append("def evalLine20Q (i : Fin 19) : ℕ × ℕ × ℕ :=")
    out.append("  let (u, v) := l2Pair i")
    out.append("  cross3ModQ (H20Q u) (H20Q v)")
    out.append("")
    out.append("def evalPt20Q (k : Fin 36) : ℕ × ℕ × ℕ :=")
    out.append("  if h : k.1 < 10 then H20Q ⟨k.1, h⟩")
    out.append("  else")
    out.append("    let (i, j) := l4Pair ⟨k.1 - 10, by omega⟩")
    out.append("    cross3ModQ (evalLine20Q i) (evalLine20Q j)")
    out.append("")
    out.append("def isL2Pair (a b : Fin 36) : Bool :=")
    out.append("  (List.finRange 19).any fun i => (l2Pair i).1.1 == a.1 && (l2Pair i).2.1 == b.1")
    out.append("")
    out.append("def isL4Pair (i j : Fin 19) : Bool :=")
    out.append("  (List.finRange 26).any fun m => (l4Pair m).1 == i && (l4Pair m).2 == j")
    out.append("")
    out.append("def checkJoinRow (a : Fin 36) : Bool :=")
    out.append("  (List.finRange 36).all fun b =>")
    out.append("    if a.1 < b.1 && !isL2Pair a b then")
    out.append("      let idx := (joinWitTable.getD a.1 #[]).getD b.1 numWitnesses")
    out.append("      if h : idx < numWitnesses then")
    out.append("        let P := witPlacement ⟨idx, h⟩")
    out.append("        cross3T (evalPtZ P a) (evalPtZ P b) == (0, 0, 0)")
    out.append("      else false")
    out.append("    else true")
    out.append("")
    out.append("def checkMeetRow (i : Fin 19) : Bool :=")
    out.append("  (List.finRange 19).all fun j =>")
    out.append("    if i.1 < j.1 && !isL4Pair i j then")
    out.append("      let idx := (meetWitTable.getD i.1 #[]).getD j.1 numWitnesses")
    out.append("      if h : idx < numWitnesses then")
    out.append("        let P := witPlacement ⟨idx, h⟩")
    out.append("        cross3T (evalLineZ P i) (evalLineZ P j) == (0, 0, 0)")
    out.append("      else false")
    out.append("    else true")
    out.append("")
    out.append("def checkOnLineRoot (p : Fin 36) : Bool :=")
    out.append("  let psq := ptsSqZ.getD p.1 (0, 0, 0)")
    out.append("  let p20 := pts20Q.getD p.1 (0, 0, 0)")
    out.append("  (List.finRange 19).all fun l =>")
    out.append("    dot3T psq (linesSqZ.getD l.1 (0, 0, 0)) == 0 ||")
    out.append("    dot3ModQ p20 (lines20Q.getD l.1 (0, 0, 0)) != 0")
    out.append("")
    out.append("def checkConcurrentRoot (i : Fin 19) : Bool :=")
    out.append("  let lsqi := linesSqZ.getD i.1 (0, 0, 0)")
    out.append("  let l20i := lines20Q.getD i.1 (0, 0, 0)")
    out.append("  (List.finRange 19).all fun j =>")
    out.append("    if i.1 < j.1 then")
    out.append("      let lsqj := linesSqZ.getD j.1 (0, 0, 0)")
    out.append("      let l20j := lines20Q.getD j.1 (0, 0, 0)")
    out.append("      (List.finRange 19).all fun k =>")
    out.append("        if j.1 < k.1 then")
    out.append("          det3T lsqi lsqj (linesSqZ.getD k.1 (0, 0, 0)) == 0 ||")
    out.append("          det3ModQ l20i l20j (lines20Q.getD k.1 (0, 0, 0)) != 0")
    out.append("        else true")
    out.append("    else true")
    out.append("")
    out.append("def checkCollinearRoot (a : Fin 36) : Bool :=")
    out.append("  let psqa := ptsSqZ.getD a.1 (0, 0, 0)")
    out.append("  let p20a := pts20Q.getD a.1 (0, 0, 0)")
    out.append("  (List.finRange 36).all fun b =>")
    out.append("    if a.1 < b.1 then")
    out.append("      let psqb := ptsSqZ.getD b.1 (0, 0, 0)")
    out.append("      let p20b := pts20Q.getD b.1 (0, 0, 0)")
    out.append("      (List.finRange 36).all fun c =>")
    out.append("        if b.1 < c.1 then")
    out.append("          det3T psqa psqb (ptsSqZ.getD c.1 (0, 0, 0)) == 0 ||")
    out.append("          det3ModQ p20a p20b (pts20Q.getD c.1 (0, 0, 0)) != 0")
    out.append("        else true")
    out.append("    else true")
    out.append("")
    # Individual witness inverse proofs (batched cleanly by fin_cases or individual theorems)
    out.append("-- Kernel-checked certificates (zero `native_decide`)")
    out.append("theorem linesSqZ_eq (i : Fin 19) : linesSqZ.getD i.1 (0, 0, 0) = evalLineZ P_sq i := by")
    out.append("  fin_cases i <;> rfl")
    out.append("")
    out.append("theorem ptsSqZ_eq (k : Fin 36) : ptsSqZ.getD k.1 (0, 0, 0) = evalPtZ P_sq k := by")
    out.append("  fin_cases k <;> rfl")
    out.append("")
    out.append("theorem lines20Q_eq (i : Fin 19) : lines20Q.getD i.1 (0, 0, 0) = evalLine20Q i := by")
    out.append("  fin_cases i <;> rfl")
    out.append("")
    out.append("theorem pts20Q_eq (k : Fin 36) : pts20Q.getD k.1 (0, 0, 0) = evalPt20Q k := by")
    out.append("  fin_cases k <;> rfl")
    out.append("")
    for w in range(W):
        out.append(f"private theorem checkWitInv_{w} : checkWitInv ⟨{w}, by decide⟩ = true := by decide")
    out.append("")
    out.append("theorem checkWitInv_all (w : Fin numWitnesses) : checkWitInv w = true := by")
    out.append("  fin_cases w")
    for w in range(W):
        out.append(f"  · exact checkWitInv_{w}")
    out.append("")
    out.append("theorem checkJoinRow_all (a : Fin 36) : checkJoinRow a = true := by")
    out.append("  fin_cases a <;> decide")
    out.append("")
    out.append("theorem checkMeetRow_all (i : Fin 19) : checkMeetRow i = true := by")
    out.append("  fin_cases i <;> decide")
    out.append("")
    out.append("theorem checkOnLineRoot_all (p : Fin 36) : checkOnLineRoot p = true := by")
    out.append("  fin_cases p <;> decide")
    out.append("")
    out.append("theorem checkConcurrentRoot_all (i : Fin 19) : checkConcurrentRoot i = true := by")
    out.append("  fin_cases i <;> decide")
    out.append("")
    out.append("theorem checkCollinearRoot_all (a : Fin 36) : checkCollinearRoot a = true := by")
    out.append("  fin_cases a <;> decide")
    out.append("")
    out.append("end Karpenkov.CertData5")

    dest = Path("/home/pc/karpenkov/Karpenkov/CertData5.lean")
    dest.write_text("\n".join(out) + "\n")
    print(f"Wrote {dest} ({len(out)} lines)")


if __name__ == "__main__":
    main()
