import Karpenkov.StrongEquations
import Karpenkov.CertData4
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots

/-!
# Counterexample to Karpenkov's Conjecture 8.6 and Exact Certificates for Section 3 & Appendix A.2

Formalizes:
- General position (`[4, Def. 3.14]` / Preprint 2 Def. 2.15–2.17) and its 658-triple reduction (`Appendix A.2`).
- Non-parallelizability (`[4, Def. 3.8]` / Preprint 2 Def. 2.7, Eq. (3.1)) and its 102-pair reduction.
- Reusable 6-point quadratic interpolation lemma `quad_eq_of_six_points`.
- Eq. (3.3) `D(P_with0 x y) = mu_val * f_quad x y` and the rational family `P_family m` (Eq. 3.4).
- Cofactor stress vector `cofactorStress` (Eq. 3.5) and equilibrium when `evalF P = 0`.
- Exact certificates at `P(19)` (general position, distinctness, rank 16, vanishing on last 5 edges,
  cube rank 11 vs comparison rank 12) and `P(20)` (full support, non-parallelizability).
- **Theorem 1.1(3)**: Non-closedness of the general-position non-parallelizable locus and refutation of
  `[4, Conjecture 8.6]` even for arbitrary (infinite) strong systems and finite unions thereof.
- **Remarks 3.1 & 3.2**: Smoothness at `P(19)`, parabola derivative `-13914688/629163`, and exact
  normalized stress derivatives `(-36043/279628, 11039/279628, 8113/11871, -9044/11871, 133/1319)`.
-/

namespace Karpenkov.Counterexample

open Karpenkov.Graph Karpenkov.MatrixCert Karpenkov.CertData1 Karpenkov.CertData4
open Karpenkov.Rigidity Karpenkov.StrongEquations
open scoped Matrix

/-! ## Section 1: 6-Point Quadratic Interpolation (Reusable in Counterexample and Irreducibility) -/

/-- A polynomial in 2 variables of total degree `≤ 2` over any commutative ring with an inverse of `2`
    is uniquely determined by its 6 evaluations at `(0,0), (1,0), (-1,0), (0,1), (0,-1), (1,1)`. -/
theorem quad_eq_of_six_points {R : Type*} [CommRing R] (inv2 : R) (hinv2 : 2 * inv2 = 1)
    (Q : MvPolynomial (Fin 2) R) (hdeg : Q.totalDegree ≤ 2) :
    let v00 := MvPolynomial.eval ![0, 0] Q
    let v10 := MvPolynomial.eval ![1, 0] Q
    let vm10 := MvPolynomial.eval ![-1, 0] Q
    let v01 := MvPolynomial.eval ![0, 1] Q
    let v0m1 := MvPolynomial.eval ![0, -1] Q
    let v11 := MvPolynomial.eval ![1, 1] Q
    let f := v00
    let a := inv2 * (v10 + vm10 - 2 * v00)
    let d := inv2 * (v10 - vm10)
    let c := inv2 * (v01 + v0m1 - 2 * v00)
    let e := inv2 * (v01 - v0m1)
    let b := v11 - a - c - d - e - f
    Q = MvPolynomial.C a * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C b * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C c * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C d * MvPolynomial.X 0 +
        MvPolynomial.C e * MvPolynomial.X 1 +
        MvPolynomial.C f := by
  have hm_sub : ∀ m ∈ Q.support,
      m ∈ ({Finsupp.single 0 0,
            Finsupp.single 0 1,
            Finsupp.single 1 1,
            Finsupp.single 0 2,
            Finsupp.single 0 1 + Finsupp.single 1 1,
            Finsupp.single 1 2} : Finset (Fin 2 →₀ ℕ)) := by
    intro m hm
    have hsum : m 0 + m 1 ≤ 2 := by
      have hle := MvPolynomial.le_totalDegree hm
      have hd : m.sum (fun _ k => k) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    have hm_eq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
      ext i; fin_cases i <;> simp
    have hcases : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) ∨
        (m 0 = 2 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 2) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have : m = Finsupp.single 0 0 := by ext i; fin_cases i <;> simp [h0, h1]
      simp [this]
    · have : m = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0, h1]
      simp [this]
    · have : m = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0, h1]
      simp [this]
    · have : m = Finsupp.single 0 2 := by ext i; fin_cases i <;> simp [h0, h1]
      simp [this]
    · have : m = Finsupp.single 0 1 + Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0, h1]
      simp [this]
    · have : m = Finsupp.single 1 2 := by ext i; fin_cases i <;> simp [h0, h1]
      simp [this]
  let a0 := Q.coeff (Finsupp.single 0 2)
  let b0 := Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let c0 := Q.coeff (Finsupp.single 1 2)
  let d0 := Q.coeff (Finsupp.single 0 1)
  let e0 := Q.coeff (Finsupp.single 1 1)
  let f0 := Q.coeff 0
  have hQ_eq : Q = MvPolynomial.C a0 * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C b0 * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C c0 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C d0 * MvPolynomial.X 0 +
      MvPolynomial.C e0 * MvPolynomial.X 1 +
      MvPolynomial.C f0 := by
    let S : Finset (Fin 2 →₀ ℕ) :=
      {Finsupp.single (0 : Fin 2) 0, Finsupp.single (0 : Fin 2) 1, Finsupp.single (1 : Fin 2) 1,
       Finsupp.single (0 : Fin 2) 2,
       Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1,
       Finsupp.single (1 : Fin 2) 2}
    have hsum : Q = ∑ m ∈ S, MvPolynomial.monomial m (Q.coeff m) := by
      conv_lhs => rw [Q.as_sum]
      refine Finset.sum_subset (fun m hm => hm_sub m hm) ?_
      intro m _ hmnot
      rw [MvPolynomial.notMem_support_iff.1 hmnot, map_zero]
    rw [hsum]
    have hS : ∑ m ∈ S, MvPolynomial.monomial m (Q.coeff m) =
        MvPolynomial.monomial 0 (Q.coeff 0) +
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) (Q.coeff (Finsupp.single (0 : Fin 2) 1)) +
        MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) (Q.coeff (Finsupp.single (1 : Fin 2) 1)) +
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2) (Q.coeff (Finsupp.single (0 : Fin 2) 2)) +
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1)
          (Q.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1)) +
        MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 2) (Q.coeff (Finsupp.single (1 : Fin 2) 2)) := by
      have h0 : (Finsupp.single (0 : Fin 2) 0) = 0 := by ext i; simp
      dsimp only [S]
      rw [h0]
      have hne1 : (0 : Fin 2 →₀ ℕ) ∉ ({Finsupp.single (0 : Fin 2) 1, Finsupp.single (1 : Fin 2) 1,
          Finsupp.single (0 : Fin 2) 2, Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1,
          Finsupp.single (1 : Fin 2) 2} : Finset (Fin 2 →₀ ℕ)) := by
        simp [Finsupp.ext_iff, Fin.forall_fin_two]
      have hne2 : Finsupp.single (0 : Fin 2) 1 ∉ ({Finsupp.single (1 : Fin 2) 1,
          Finsupp.single (0 : Fin 2) 2, Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1,
          Finsupp.single (1 : Fin 2) 2} : Finset (Fin 2 →₀ ℕ)) := by
        simp [Finsupp.ext_iff, Fin.forall_fin_two]
      have hne3 : Finsupp.single (1 : Fin 2) 1 ∉ ({Finsupp.single (0 : Fin 2) 2,
          Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1,
          Finsupp.single (1 : Fin 2) 2} : Finset (Fin 2 →₀ ℕ)) := by
        simp [Finsupp.ext_iff, Fin.forall_fin_two]
      have hne4 : Finsupp.single (0 : Fin 2) 2 ∉
          ({Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1,
            Finsupp.single (1 : Fin 2) 2} : Finset (Fin 2 →₀ ℕ)) := by
        simp [Finsupp.ext_iff, Fin.forall_fin_two]
      have hne5 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 ∉
          ({Finsupp.single (1 : Fin 2) 2} : Finset (Fin 2 →₀ ℕ)) := by
        simp [Finsupp.ext_iff, Fin.forall_fin_two]
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
          Finset.sum_insert hne4, Finset.sum_insert hne5, Finset.sum_singleton]
      ring
    rw [hS]
    have hmono : ∀ (i : Fin 2) (k : ℕ) (r : R),
        MvPolynomial.monomial (Finsupp.single i k) r = MvPolynomial.C r * MvPolynomial.X i ^ k := by
      intro i k r; rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
    have hm11 : ∀ r : R,
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) r =
        MvPolynomial.C r * MvPolynomial.X 0 * MvPolynomial.X 1 := by
      intro r
      simp only [MvPolynomial.C_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, zero_add, mul_one]
    rw [MvPolynomial.monomial_zero', hmono 0 1, hmono 1 1, hmono 0 2, hmono 1 2, hm11]
    dsimp only [a0, b0, c0, d0, e0, f0]; ring
  dsimp only
  have hv00 : MvPolynomial.eval ![0, 0] Q = f0 := by rw [hQ_eq]; simp
  have hv10 : MvPolynomial.eval ![1, 0] Q = a0 + d0 + f0 := by rw [hQ_eq]; simp
  have hvm10 : MvPolynomial.eval ![-1, 0] Q = a0 - d0 + f0 := by rw [hQ_eq]; simp; ring
  have hv01 : MvPolynomial.eval ![0, 1] Q = c0 + e0 + f0 := by rw [hQ_eq]; simp
  have hv0m1 : MvPolynomial.eval ![0, -1] Q = c0 - e0 + f0 := by rw [hQ_eq]; simp; ring
  have hv11 : MvPolynomial.eval ![1, 1] Q = a0 + b0 + c0 + d0 + e0 + f0 := by rw [hQ_eq]; simp
  have ha : inv2 * (MvPolynomial.eval ![1, 0] Q + MvPolynomial.eval ![-1, 0] Q -
      2 * MvPolynomial.eval ![0, 0] Q) = a0 := by
    rw [hv10, hvm10, hv00]
    calc inv2 * (a0 + d0 + f0 + (a0 - d0 + f0) - 2 * f0) = (2 * inv2) * a0 := by ring
      _ = a0 := by rw [hinv2, one_mul]
  have hd : inv2 * (MvPolynomial.eval ![1, 0] Q - MvPolynomial.eval ![-1, 0] Q) = d0 := by
    rw [hv10, hvm10]
    calc inv2 * (a0 + d0 + f0 - (a0 - d0 + f0)) = (2 * inv2) * d0 := by ring
      _ = d0 := by rw [hinv2, one_mul]
  have hc : inv2 * (MvPolynomial.eval ![0, 1] Q + MvPolynomial.eval ![0, -1] Q -
      2 * MvPolynomial.eval ![0, 0] Q) = c0 := by
    rw [hv01, hv0m1, hv00]
    calc inv2 * (c0 + e0 + f0 + (c0 - e0 + f0) - 2 * f0) = (2 * inv2) * c0 := by ring
      _ = c0 := by rw [hinv2, one_mul]
  have he : inv2 * (MvPolynomial.eval ![0, 1] Q - MvPolynomial.eval ![0, -1] Q) = e0 := by
    rw [hv01, hv0m1]
    calc inv2 * (c0 + e0 + f0 - (c0 - e0 + f0)) = (2 * inv2) * e0 := by ring
      _ = e0 := by rw [hinv2, one_mul]
  have hb : MvPolynomial.eval ![1, 1] Q - a0 - c0 - d0 - e0 - MvPolynomial.eval ![0, 0] Q = b0 := by
    rw [hv11, hv00]; ring
  rw [ha, hd, hc, he, hb, hv00]
  exact hQ_eq

/-! ## Section 2: General Position, Non-Star Triples (658), Non-Parallelizability, and 102 Pairs -/

/-- Homogeneous line vector of edge `e` in placement `P`: `p̂_i × p̂_j`. -/
def supportingLine {R : Type*} [CommRing R] (P : Placement R) (e : E) : Fin 3 → R :=
  cross3 ![(P (edgeFn e).1).1, (P (edgeFn e).1).2, 1] ![(P (edgeFn e).2).1, (P (edgeFn e).2).2, 1]

/-- Distinctness of all 10 vertex positions. -/
def HasDistinctVertices (P : Placement ℝ) : Prop :=
  Function.Injective P

/-- `C : Finset E` is a simple cycle in `G`: nonempty, connected, and every vertex has degree `0` or `2` in `C`. -/
def IsSimpleCycle (C : Finset E) : Prop :=
  C.Nonempty ∧
  (∀ v : V,
    (C.filter fun e => (edgeFn e).1 = v ∨ (edgeFn e).2 = v).card = 0 ∨
    (C.filter fun e => (edgeFn e).1 = v ∨ (edgeFn e).2 = v).card = 2) ∧
  (∀ C₁ C₂ : Finset E, C = C₁ ∪ C₂ → C₁.Nonempty → C₂.Nonempty →
    ∃ e₁ ∈ C₁, ∃ e₂ ∈ C₂,
      (edgeFn e₁).1 = (edgeFn e₂).1 ∨ (edgeFn e₁).1 = (edgeFn e₂).2 ∨
      (edgeFn e₁).2 = (edgeFn e₂).1 ∨ (edgeFn e₁).2 = (edgeFn e₂).2)

/-- A cycle `C` has its lines in projective general position (`[4, Def. 3.14]`, Preprint 2 Def. 2.15–2.16):
    all edge lines are well-defined (`≠ 0`), pairwise distinct (nonproportional), and no three are concurrent. -/
def LinesInGeneralPosition (P : Placement ℝ) (C : Finset E) : Prop :=
  (∀ e ∈ C, supportingLine P e ≠ 0) ∧
  (∀ e₁ ∈ C, ∀ e₂ ∈ C, e₁ ≠ e₂ → ¬ (∃ k : ℝ, supportingLine P e₁ = k • supportingLine P e₂)) ∧
  (∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ e₃ ∈ C, e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
    det3 (supportingLine P e₁) (supportingLine P e₂) (supportingLine P e₃) ≠ 0)

/-- Number of vertices spanned by a subgraph `C`. -/
def cycleVerts (C : Finset E) : Finset V :=
  Finset.univ.filter fun v : V => ∃ e ∈ C, (edgeFn e).1 = v ∨ (edgeFn e).2 = v

/-- Framework `G(P)` is in general position (`[4, Def. 3.14]`, Preprint 2 Def. 2.17):
    every simple cycle on at most `n - 1 = 9` vertices has its supporting lines in general position. -/
def InGeneralPosition (P : Placement ℝ) : Prop :=
  ∀ C : Finset E, IsSimpleCycle C → (cycleVerts C).card ≤ 9 → LinesInGeneralPosition P C

/-- Boolean check: whether three edges share a common vertex (direct 8-comparison check). -/
def hasCommonVertex (e₁ e₂ e₃ : E) : Bool :=
  let p1 := edgeFn e₁
  let p2 := edgeFn e₂
  let p3 := edgeFn e₃
  ((p1.1 == p2.1 || p1.1 == p2.2) && (p1.1 == p3.1 || p1.1 == p3.2)) ||
  ((p1.2 == p2.1 || p1.2 == p2.2) && (p1.2 == p3.1 || p1.2 == p3.2))

private theorem hasCommonVertex_eq_true_iff (e₁ e₂ e₃ : E) :
    hasCommonVertex e₁ e₂ e₃ = true ↔
      ∃ v : V, ((edgeFn e₁).1 = v ∨ (edgeFn e₁).2 = v) ∧
               ((edgeFn e₂).1 = v ∨ (edgeFn e₂).2 = v) ∧
               ((edgeFn e₃).1 = v ∨ (edgeFn e₃).2 = v) := by
  simp only [hasCommonVertex, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (⟨h2, h3⟩ | ⟨h2, h3⟩)
    · exact ⟨(edgeFn e₁).1, Or.inl rfl, h2.imp Eq.symm Eq.symm, h3.imp Eq.symm Eq.symm⟩
    · exact ⟨(edgeFn e₁).2, Or.inr rfl, h2.imp Eq.symm Eq.symm, h3.imp Eq.symm Eq.symm⟩
  · rintro ⟨v, (rfl | rfl), h2, h3⟩
    · exact Or.inl ⟨h2.imp Eq.symm Eq.symm, h3.imp Eq.symm Eq.symm⟩
    · exact Or.inr ⟨h2.imp Eq.symm Eq.symm, h3.imp Eq.symm Eq.symm⟩

private theorem hasCommonVertex_perm {e₁ e₂ e₃ a b c : E}
    (hns : hasCommonVertex e₁ e₂ e₃ = false)
    (hiff : ∀ x : E, (x = a ∨ x = b ∨ x = c) ↔ (x = e₁ ∨ x = e₂ ∨ x = e₃)) :
    hasCommonVertex a b c = false := by
  cases hc : hasCommonVertex a b c
  · rfl
  · rcases (hasCommonVertex_eq_true_iff a b c).1 hc with ⟨v, ha, hb, hc'⟩
    have hall : ∀ x : E, (x = e₁ ∨ x = e₂ ∨ x = e₃) → (edgeFn x).1 = v ∨ (edgeFn x).2 = v := fun x hx => by
      rcases (hiff x).2 hx with rfl | rfl | rfl <;> assumption
    have htrue : hasCommonVertex e₁ e₂ e₃ = true :=
      (hasCommonVertex_eq_true_iff e₁ e₂ e₃).2
        ⟨v, hall e₁ (Or.inl rfl), hall e₂ (Or.inr (Or.inl rfl)), hall e₃ (Or.inr (Or.inr rfl))⟩
    rw [hns] at htrue; exact Bool.noConfusion htrue

/-- Ordered pairs `(e₂, e₃)` completing `e₁` to a non-star triple `e₁ < e₂ < e₃` (each list has `≤ 114` items). -/
def nonStarTriplesFrom (e₁ : E) : List (E × E) :=
  ((List.finRange 17).filter fun e₂ => e₁.1 < e₂.1).flatMap fun e₂ =>
    ((List.finRange 17).filter fun e₃ =>
      e₂.1 < e₃.1 && !hasCommonVertex e₁ e₂ e₃).map fun e₃ => (e₂, e₃)

/-- The 658 ordered triples of edges `(e₁ < e₂ < e₃)` not all incident to a common vertex (Appendix A.2). -/
def nonStarTriples : List (E × E × E) :=
  (List.finRange 17).flatMap fun e₁ =>
    (nonStarTriplesFrom e₁).map fun p => (e₁, p.1, p.2)

private theorem mem_nonStarTriplesFrom_iff (e₁ e₂ e₃ : E) :
    (e₂, e₃) ∈ nonStarTriplesFrom e₁ ↔
      e₁.1 < e₂.1 ∧ e₂.1 < e₃.1 ∧ hasCommonVertex e₁ e₂ e₃ = false := by
  simp only [nonStarTriplesFrom, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hnc⟩, rfl, rfl⟩
    exact ⟨ha, hb, hnc⟩
  · rintro ⟨ha, hb, hnc⟩
    exact ⟨e₂, ha, e₃, ⟨hb, hnc⟩, rfl, rfl⟩

private theorem mem_nonStarTriples_iff (a b c : E) :
    (a, b, c) ∈ nonStarTriples ↔ a.1 < b.1 ∧ b.1 < c.1 ∧ hasCommonVertex a b c = false := by
  simp only [nonStarTriples, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨e₁, ⟨p, hp, rfl, rfl, rfl⟩⟩
    exact (mem_nonStarTriplesFrom_iff e₁ p.1 p.2).1 hp
  · intro h
    exact ⟨a, (b, c), (mem_nonStarTriplesFrom_iff a b c).2 h, rfl, rfl, rfl⟩

theorem nonStarTriples_length : nonStarTriples.length = 658 := by
  rw [nonStarTriples, List.length_flatMap]
  have hmap : ∀ e₁ : E, ((nonStarTriplesFrom e₁).map fun p => (e₁, p.1, p.2)).length =
      (nonStarTriplesFrom e₁).length := fun _ => List.length_map _
  simp only [hmap]
  have hsum : ((List.finRange 17).map fun e₁ => (nonStarTriplesFrom e₁).length).sum =
      ∑ e₁ : E, (nonStarTriplesFrom e₁).length := by rw [← Fin.sum_univ_def]
  rw [hsum]
  have hlen_eq : ∀ e₁ : E, (nonStarTriplesFrom e₁).length =
      ∑ e₂ : E, if e₁.1 < e₂.1 then
        (Finset.univ.filter fun e₃ : E => e₂.1 < e₃.1 ∧ hasCommonVertex e₁ e₂ e₃ = false).card
      else 0 := by
    intro e₁
    rw [nonStarTriplesFrom, List.length_flatMap]
    have h1 : ∀ l : List E,
        (l.map fun e₂ => (((List.finRange 17).filter fun e₃ =>
            e₂.1 < e₃.1 && !hasCommonVertex e₁ e₂ e₃).map fun e₃ => (e₂, e₃)).length).sum =
        (l.map fun e₂ =>
          (Finset.univ.filter fun e₃ : E => e₂.1 < e₃.1 ∧ hasCommonVertex e₁ e₂ e₃ = false).card).sum := by
      intro l; congr 1; apply List.map_congr_left; intro e₂ _
      rw [List.length_map]
      have hcard : (Finset.univ.filter fun e₃ : E => e₂.1 < e₃.1 ∧ hasCommonVertex e₁ e₂ e₃ = false).card =
          ((List.finRange 17).filter fun e₃ => e₂.1 < e₃.1 && !hasCommonVertex e₁ e₂ e₃).length := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 17).filter _)]
        congr 1; ext e₃
        simp [Bool.and_eq_true]
      exact hcard.symm
    rw [h1]
    have hnd : ((List.finRange 17).filter fun e₂ => decide (e₁.1 < e₂.1)).Nodup :=
      (List.nodup_finRange 17).filter _
    have hto : ((List.finRange 17).filter fun e₂ => decide (e₁.1 < e₂.1)).toFinset =
        Finset.univ.filter fun e₂ : E => e₁.1 < e₂.1 := by ext e₂; simp
    calc (((List.finRange 17).filter fun e₂ => decide (e₁.1 < e₂.1)).map fun e₂ =>
            (Finset.univ.filter fun e₃ : E => e₂.1 < e₃.1 ∧ hasCommonVertex e₁ e₂ e₃ = false).card).sum =
          ∑ e₂ ∈ ((List.finRange 17).filter fun e₂ => decide (e₁.1 < e₂.1)).toFinset,
            (Finset.univ.filter fun e₃ : E => e₂.1 < e₃.1 ∧ hasCommonVertex e₁ e₂ e₃ = false).card := by
            rw [List.sum_toFinset _ hnd]
      _ = ∑ e₂ : E, if e₁.1 < e₂.1 then
            (Finset.univ.filter fun e₃ : E => e₂.1 < e₃.1 ∧ hasCommonVertex e₁ e₂ e₃ = false).card
          else 0 := by rw [hto, Finset.sum_filter]
  simp only [hlen_eq]
  have hvals : ∀ e₁ : E,
      (∑ e₂ : E, if e₁.1 < e₂.1 then
        (Finset.univ.filter fun e₃ : E => e₂.1 < e₃.1 ∧ hasCommonVertex e₁ e₂ e₃ = false).card
      else 0) =
      (#[116, 103, 88, 76, 63, 53, 42, 35, 28, 21, 15, 10, 5, 3, 0, 0, 0]).getD e₁.1 0 := by
    intro e₁; fin_cases e₁ <;> decide
  simp only [hvals]
  decide

/-- Every pair of distinct edges extends to a triple in `nonStarTriples` (checked per pair). -/
theorem exists_nonStarTriple_of_ne (e₁ e₂ : E) (hne : e₁ ≠ e₂) :
    ∃ t ∈ nonStarTriples, (t.1 = e₁ ∨ t.2.1 = e₁ ∨ t.2.2 = e₁) ∧
      (t.1 = e₂ ∨ t.2.1 = e₂ ∨ t.2.2 = e₂) := by
  have hex3 : ∀ a b : E, a ≠ b →
      ∃ c : E, c ≠ a ∧ c ≠ b ∧ hasCommonVertex a b c = false := by
    have hchk : ∀ a : E, (List.finRange 17).all (fun b =>
        a == b || (List.finRange 17).any fun c =>
          c != a && c != b && !hasCommonVertex a b c) = true := by
      intro a; fin_cases a <;> decide
    intro a b hab
    have h1 := List.all_eq_true.1 (hchk a) b (List.mem_finRange b)
    rw [beq_false_of_ne hab, Bool.false_or, List.any_eq_true] at h1
    rcases h1 with ⟨c, _, hc⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc
    exact ⟨c, hc.1.1, hc.1.2, hc.2⟩
  obtain ⟨e₃, h31, h32, hnc⟩ := hex3 e₁ e₂ hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h12 | h21
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h32.symm) with h23 | h32'
    · exact ⟨(e₁, e₂, e₃), (mem_nonStarTriples_iff e₁ e₂ e₃).2 ⟨h12, h23, hnc⟩,
        Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h31.symm) with h13 | h31'
      · exact ⟨(e₁, e₃, e₂), (mem_nonStarTriples_iff e₁ e₃ e₂).2
          ⟨h13, h32', hasCommonVertex_perm hnc fun _ => by simp only [or_comm]⟩,
          Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · exact ⟨(e₃, e₁, e₂), (mem_nonStarTriples_iff e₃ e₁ e₂).2
          ⟨h31', h12, hasCommonVertex_perm hnc fun _ => by simp only [or_left_comm, or_comm]⟩,
          Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h31.symm) with h13 | h31'
    · exact ⟨(e₂, e₁, e₃), (mem_nonStarTriples_iff e₂ e₁ e₃).2
        ⟨h21, h13, hasCommonVertex_perm hnc fun _ => by simp only [or_left_comm]⟩,
        Or.inr (Or.inl rfl), Or.inl rfl⟩
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h32.symm) with h23 | h32'
      · exact ⟨(e₂, e₃, e₁), (mem_nonStarTriples_iff e₂ e₃ e₁).2
          ⟨h23, h31', hasCommonVertex_perm hnc fun _ => by simp only [or_left_comm, or_comm]⟩,
          Or.inr (Or.inr rfl), Or.inl rfl⟩
      · exact ⟨(e₃, e₂, e₁), (mem_nonStarTriples_iff e₃ e₂ e₁).2
          ⟨h32', h21, hasCommonVertex_perm hnc fun _ => by simp only [or_left_comm, or_comm]⟩,
          Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩

private theorem det3_perm_ne_zero {a b c : Fin 3 → ℝ} (h : det3 a b c ≠ 0) :
    det3 a c b ≠ 0 ∧ det3 b a c ≠ 0 ∧ det3 b c a ≠ 0 ∧ det3 c a b ≠ 0 ∧ det3 c b a ≠ 0 := by
  have h1 : det3 a c b = -det3 a b c := by simp [det3, Matrix.det_fin_three]; ring
  have h2 : det3 b a c = -det3 a b c := by simp [det3, Matrix.det_fin_three]; ring
  have h3 : det3 b c a = det3 a b c := by simp [det3, Matrix.det_fin_three]; ring
  have h4 : det3 c a b = det3 a b c := by simp [det3, Matrix.det_fin_three]; ring
  have h5 : det3 c b a = -det3 a b c := by simp [det3, Matrix.det_fin_three]; ring
  refine ⟨by rw [h1]; exact neg_ne_zero.2 h, by rw [h2]; exact neg_ne_zero.2 h,
    by rw [h3]; exact h, by rw [h4]; exact h, by rw [h5]; exact neg_ne_zero.2 h⟩

private theorem det3_ne_zero_of_all_triples {P : Placement ℝ}
    (h : ∀ t ∈ nonStarTriples,
      det3 (supportingLine P t.1) (supportingLine P t.2.1) (supportingLine P t.2.2) ≠ 0)
    {e₁ e₂ e₃ : E} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hns : hasCommonVertex e₁ e₂ e₃ = false) :
    det3 (supportingLine P e₁) (supportingLine P e₂) (supportingLine P e₃) ≠ 0 := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h12) with hab | hba
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h23) with hbc | hcb
    · exact h (e₁, e₂, e₃) ((mem_nonStarTriples_iff e₁ e₂ e₃).2 ⟨hab, hbc, hns⟩)
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h13) with hac | hca
      · exact (det3_perm_ne_zero (h (e₁, e₃, e₂) ((mem_nonStarTriples_iff e₁ e₃ e₂).2
          ⟨hac, hcb, hasCommonVertex_perm hns fun _ => by simp only [or_comm]⟩))).1
      · exact (det3_perm_ne_zero (h (e₃, e₁, e₂) ((mem_nonStarTriples_iff e₃ e₁ e₂).2
          ⟨hca, hab, hasCommonVertex_perm hns fun _ => by simp only [or_left_comm, or_comm]⟩))).2.2.1
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h13) with hac | hca
    · exact (det3_perm_ne_zero (h (e₂, e₁, e₃) ((mem_nonStarTriples_iff e₂ e₁ e₃).2
        ⟨hba, hac, hasCommonVertex_perm hns fun _ => by simp only [or_left_comm]⟩))).2.1
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h23) with hbc | hcb
      · exact (det3_perm_ne_zero (h (e₂, e₃, e₁) ((mem_nonStarTriples_iff e₂ e₃ e₁).2
          ⟨hbc, hca, hasCommonVertex_perm hns fun _ => by simp only [or_left_comm, or_comm]⟩))).2.2.2.1
      · exact (det3_perm_ne_zero (h (e₃, e₂, e₁) ((mem_nonStarTriples_iff e₃ e₂ e₁).2
          ⟨hcb, hba, hasCommonVertex_perm hns fun _ => by simp only [or_left_comm, or_comm]⟩))).2.2.2.2

/-- Nonvanishing of `det3` on all 658 `nonStarTriples` suffices for `InGeneralPosition P` (Appendix A.2). -/
theorem inGeneralPosition_of_nonStarTriples {P : Placement ℝ}
    (h : ∀ t ∈ nonStarTriples,
      det3 (supportingLine P t.1) (supportingLine P t.2.1) (supportingLine P t.2.2) ≠ 0) :
    InGeneralPosition P := by
  have hall_nz : ∀ e : E, supportingLine P e ≠ 0 := by
    intro e he0
    let e2 : E := if e = 0 then 1 else 0
    have hne : e ≠ e2 := by
      dsimp [e2]; split_ifs with h0
      · subst h0; decide
      · exact h0
    obtain ⟨t, ht, h1, _⟩ := exists_nonStarTriple_of_ne e e2 hne
    have hd := h t ht
    rcases h1 with hte | hte | hte
    · rw [hte, he0] at hd; simp [det3, Matrix.det_fin_three] at hd
    · rw [hte, he0] at hd; simp [det3, Matrix.det_fin_three] at hd
    · rw [hte, he0] at hd; simp [det3, Matrix.det_fin_three] at hd
  have hall_nonprop : ∀ e₁ e₂ : E, e₁ ≠ e₂ →
      ¬ (∃ k : ℝ, supportingLine P e₁ = k • supportingLine P e₂) := by
    intro e₁ e₂ hne ⟨k, hk⟩
    obtain ⟨t, ht, h1, h2⟩ := exists_nonStarTriple_of_ne e₁ e₂ hne
    have hdet0 : det3 (supportingLine P t.1) (supportingLine P t.2.1) (supportingLine P t.2.2) = 0 := by
      have hdep : ∀ x y z : E, (x = e₁ ∧ y = e₂) ∨ (x = e₂ ∧ y = e₁) →
          det3 (supportingLine P x) (supportingLine P y) (supportingLine P z) = 0 := fun x y z hxy => by
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hk]; simp [det3, Matrix.det_fin_three]; ring
        · rw [hk]; simp [det3, Matrix.det_fin_three]; ring
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
      · exact absurd (h1.symm.trans h2) hne
      · exact hdep t.1 t.2.1 t.2.2 (Or.inl ⟨h1, h2⟩)
      · have hd' := hdep t.1 t.2.2 t.2.1 (Or.inl ⟨h1, h2⟩)
        calc det3 (supportingLine P t.1) (supportingLine P t.2.1) (supportingLine P t.2.2) =
            -det3 (supportingLine P t.1) (supportingLine P t.2.2) (supportingLine P t.2.1) := by
              simp [det3, Matrix.det_fin_three]; ring
          _ = 0 := by rw [hd', neg_zero]
      · exact hdep t.1 t.2.1 t.2.2 (Or.inr ⟨h2, h1⟩)
      · exact absurd (h1.symm.trans h2) hne
      · have hd' := hdep t.2.1 t.2.2 t.1 (Or.inl ⟨h1, h2⟩)
        calc det3 (supportingLine P t.1) (supportingLine P t.2.1) (supportingLine P t.2.2) =
            det3 (supportingLine P t.2.1) (supportingLine P t.2.2) (supportingLine P t.1) := by
              simp [det3, Matrix.det_fin_three]; ring
          _ = 0 := hd'
      · have hd' := hdep t.1 t.2.2 t.2.1 (Or.inr ⟨h2, h1⟩)
        calc det3 (supportingLine P t.1) (supportingLine P t.2.1) (supportingLine P t.2.2) =
            -det3 (supportingLine P t.1) (supportingLine P t.2.2) (supportingLine P t.2.1) := by
              simp [det3, Matrix.det_fin_three]; ring
          _ = 0 := by rw [hd', neg_zero]
      · have hd' := hdep t.2.1 t.2.2 t.1 (Or.inr ⟨h2, h1⟩)
        calc det3 (supportingLine P t.1) (supportingLine P t.2.1) (supportingLine P t.2.2) =
            det3 (supportingLine P t.2.1) (supportingLine P t.2.2) (supportingLine P t.1) := by
              simp [det3, Matrix.det_fin_three]; ring
          _ = 0 := hd'
      · exact absurd (h1.symm.trans h2) hne
    exact h t ht hdet0
  intro C hC _
  refine ⟨fun e _ => hall_nz e, fun e₁ _ e₂ _ hne => hall_nonprop e₁ e₂ hne, ?_⟩
  intro e₁ he1 e₂ he2 e₃ he3 h12 h13 h23
  have hnc : hasCommonVertex e₁ e₂ e₃ = false := by
    cases hc : hasCommonVertex e₁ e₂ e₃
    · rfl
    · rcases (hasCommonVertex_eq_true_iff e₁ e₂ e₃).1 hc with ⟨v, hv1, hv2, hv3⟩
      have hcard : ({e₁, e₂, e₃} : Finset E).card ≤
          (C.filter fun e => (edgeFn e).1 = v ∨ (edgeFn e).2 = v).card := by
        refine Finset.card_le_card fun e he => ?_
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at he ⊢
        rcases he with rfl | rfl | rfl
        · exact ⟨he1, hv1⟩
        · exact ⟨he2, hv2⟩
        · exact ⟨he3, hv3⟩
      have hc3 : ({e₁, e₂, e₃} : Finset E).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      have hdeg := hC.2.1 v
      omega
  exact det3_ne_zero_of_all_triples h h12 h13 h23 hnc

/-- The other endpoint of edge `e` from `v`. -/
def otherEnd (v : V) (e : E) : V :=
  if (edgeFn e).1 = v then (edgeFn e).2 else (edgeFn e).1

/-- 2D determinant of two vectors in `ℝ × ℝ`. -/
def det2 {R : Type*} [Ring R] (a b : R × R) : R :=
  a.1 * b.2 - a.2 * b.1

/-- Force exerted on vertex `v` along incident edge `e` by scalar stress `s`. -/
def forceAt {R : Type*} [Ring R] (P : Placement R) (s : E → R) (v : V) (e : E) : R × R :=
  (s e * ((P (otherEnd v e)).1 - (P v).1), s e * ((P (otherEnd v e)).2 - (P v).2))

/-- Equilibrium Eq. (2.1) written in terms of `incEdges v` and `forceAt`. -/
theorem sum_incEdges_forceAt_eq_zero {P : Placement ℝ} {s : E → ℝ} (hs : s ∈ StressSpace P)
    (v : V) : (∑ e ∈ incEdges v, forceAt P s v e) = 0 := by
  rw [mem_stressSpace_iff] at hs
  rcases hs v with ⟨hx, hy⟩
  have hf : incEdges v = Finset.univ.filter (fun e : E => (edgeOf e).1 = v ∨ (edgeOf e).2 = v) := by
    ext e; simp [incEdges, Bool.or_eq_true, beq_iff_eq]
  ext
  · calc (∑ e ∈ incEdges v, forceAt P s v e).1 = ∑ e ∈ incEdges v, (forceAt P s v e).1 := by
          rw [Prod.fst_sum]
      _ = ∑ e : E, if (edgeOf e).1 = v then s e * ((P (edgeOf e).2).1 - (P v).1)
            else if (edgeOf e).2 = v then s e * ((P (edgeOf e).1).1 - (P v).1) else 0 := by
          rw [hf, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h1 : (edgeOf e).1 = v
          · have h1' : (edgeFn e).1 = v := h1
            simp [forceAt, otherEnd, edgeOf, h1']
          · by_cases h2 : (edgeOf e).2 = v
            · have h1' : (edgeFn e).1 ≠ v := h1
              have h2' : (edgeFn e).2 = v := h2
              simp [forceAt, otherEnd, edgeOf, h1', h2']
            · simp [h1, h2]
      _ = 0 := hx
  · calc (∑ e ∈ incEdges v, forceAt P s v e).2 = ∑ e ∈ incEdges v, (forceAt P s v e).2 := by
          rw [Prod.snd_sum]
      _ = ∑ e : E, if (edgeOf e).1 = v then s e * ((P (edgeOf e).2).2 - (P v).2)
            else if (edgeOf e).2 = v then s e * ((P (edgeOf e).1).2 - (P v).2) else 0 := by
          rw [hf, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h1 : (edgeOf e).1 = v
          · have h1' : (edgeFn e).1 = v := h1
            simp [forceAt, otherEnd, edgeOf, h1']
          · by_cases h2 : (edgeOf e).2 = v
            · have h1' : (edgeFn e).1 ≠ v := h1
              have h2' : (edgeFn e).2 = v := h2
              simp [forceAt, otherEnd, edgeOf, h1', h2']
            · simp [h1, h2]
      _ = 0 := hy

/-- Non-parallelizability at a vertex `v` (`[4, Def. 3.8]`, Preprint 2 Def. 2.7, Eq. (3.1)). -/
def IsNonParallelizableAt (P : Placement ℝ) (s : E → ℝ) (v : V) : Prop :=
  (∀ A : Finset E, A.Nonempty → A ⊂ incEdges v → ∑ e ∈ A, forceAt P s v e ≠ 0) ∧
  (∃ ev ∈ incEdges v,
    ∀ A ∈ (incEdges v).powerset, ev ∈ A → A ≠ incEdges v →
    ∀ B ∈ (incEdges v).powerset, ev ∈ B → B ≠ incEdges v →
    A ≠ B → det2 (∑ e ∈ A, forceAt P s v e) (∑ e ∈ B, forceAt P s v e) ≠ 0)

/-- Non-parallelizability of a self-stress `(P, s)` (`[4, Def. 3.8]`). -/
def IsNonParallelizable (P : Placement ℝ) (s : E → ℝ) : Prop :=
  ∀ v : V, IsNonParallelizableAt P s v

/-- First incident edge of vertex `v` (in `incEdges v`). -/
def firstEdge (v : V) : E :=
  ((List.finRange 17).filter fun e => (edgeFn e).1 == v || (edgeFn e).2 == v).headD 0

theorem firstEdge_mem_incEdges (v : V) : firstEdge v ∈ incEdges v := by
  revert v; decide

/-- Nonempty proper subsets of `incEdges v` containing `firstEdge v`. -/
def parSubsets (v : V) : List (List E) :=
  let inc := (List.finRange 17).filter fun e => (edgeFn e).1 == v || (edgeFn e).2 == v
  let rest := inc.erase (firstEdge v)
  let subs := rest.sublists.filter fun l => l.length < rest.length
  subs.map fun l => firstEdge v :: l

/-- All 102 unordered pairs of distinct subsets `e_v ∈ A, B ⊊ E(v)` (`6 * 3 + 4 * 21 = 102`). -/
def nonParPairs : List (V × List E × List E) :=
  (List.finRange 10).flatMap fun v =>
    let subs := parSubsets v
    (List.finRange subs.length).flatMap fun i =>
      ((List.finRange subs.length).filter fun j => i.1 < j.1).map fun j =>
        (v, subs.get i, subs.get j)

theorem nonParPairs_length : nonParPairs.length = 102 := by decide

theorem isNonParallelizable_of_nonParPairs {P : Placement ℝ} {s : E → ℝ}
    (hs : s ∈ StressSpace P)
    (hpairs : ∀ p ∈ nonParPairs,
      det2 (p.2.1.map (forceAt P s p.1)).sum (p.2.2.map (forceAt P s p.1)).sum ≠ 0) :
    IsNonParallelizable P s := by
  have hsub_match : ∀ v : V, ∀ A : Finset E, A ⊆ incEdges v → firstEdge v ∈ A → A ≠ incEdges v →
      ∃ l ∈ parSubsets v, (∀ e : E, e ∈ l ↔ e ∈ A) ∧ l.Nodup := by
    intro v A hA hfe hAne
    -- Finite verification helper over all subsets `A` of `Fin 17`:
    have hfin : (List.finRange 10).all (fun v =>
        let incL := (List.finRange 17).filter fun e => (edgeFn e).1 == v || (edgeFn e).2 == v
        let rest := incL.erase (firstEdge v)
        rest.sublists.all fun sub =>
          let cand := firstEdge v :: sub
          sub.length == rest.length ||
          (parSubsets v).any fun l => l.Nodup && incL.all fun e => (e ∈ l) == (e ∈ cand)) = true := by
      decide
    let incL := (List.finRange 17).filter fun e => (edgeFn e).1 == v || (edgeFn e).2 == v
    have hrest_sub : ∀ e ∈ A.erase (firstEdge v), e ∈ incL.erase (firstEdge v) := by
      intro e he
      rw [Finset.mem_erase] at he
      have heinc : e ∈ incL := by
        have := hA he.2
        simpa [incL, incEdges, edgeOf] using this
      exact (List.mem_erase_of_ne he.1).2 heinc
    let sub := (incL.erase (firstEdge v)).filter fun e => decide (e ∈ A.erase (firstEdge v))
    have hsub_mem : sub ∈ (incL.erase (firstEdge v)).sublists :=
      List.mem_sublists.2 List.filter_sublist
    have hsub_iff : ∀ e : E, e ∈ sub ↔ e ∈ A.erase (firstEdge v) := fun e => by
      simp only [sub, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hrest_sub e h, h⟩⟩
    have hlen : sub.length < (incL.erase (firstEdge v)).length := by
      by_contra hge
      have hge' : (incL.erase (firstEdge v)).length ≤ sub.length := by omega
      have hsub_sl : sub.Sublist (incL.erase (firstEdge v)) := List.mem_sublists.1 hsub_mem
      have hle' := hsub_sl.length_le
      have heq_sub : sub = incL.erase (firstEdge v) :=
        List.Sublist.eq_of_length hsub_sl (le_antisymm hle' hge')
      apply hAne
      ext e
      constructor
      · intro he; exact hA he
      · intro he
        have heL : e ∈ incL := by simpa [incL, incEdges, edgeOf] using he
        by_cases hefe : e = firstEdge v
        · exact hefe ▸ hfe
        · have : e ∈ sub := heq_sub ▸ (List.mem_erase_of_ne hefe).2 heL
          exact Finset.mem_of_mem_erase ((hsub_iff e).1 this)
    rw [List.all_eq_true] at hfin
    have hfinv := hfin v (List.mem_finRange v)
    dsimp only at hfinv
    rw [List.all_eq_true] at hfinv
    have hsubf := hfinv sub hsub_mem
    have hne_len : (sub.length == (incL.erase (firstEdge v)).length) = false :=
      beq_false_of_ne (Nat.ne_of_lt hlen)
    rw [hne_len, Bool.false_or, List.any_eq_true] at hsubf
    rcases hsubf with ⟨l, hl, hcond⟩
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filter, List.mem_finRange, true_and,
      beq_iff_eq] at hcond
    refine ⟨l, hl, fun e => ?_, of_decide_eq_true hcond.1⟩
    by_cases heinc : e ∈ incEdges v
    · have heL : ((edgeFn e).1 == v || (edgeFn e).2 == v) = true := by
        simpa [incEdges, edgeOf] using heinc
      have hcongr := hcond.2 e heL
      simp only [decide_eq_decide] at hcongr
      rw [hcongr]
      simp only [List.mem_cons, hsub_iff e, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, heA⟩); exact hfe; exact heA
      · intro heA
        by_cases hefe : e = firstEdge v
        · exact Or.inl hefe
        · exact Or.inr ⟨hefe, heA⟩
    · have hnA : e ∉ A := fun h => heinc (hA h)
      have hnl : e ∉ l := fun h => by
        have hsubl : ∀ x ∈ l, x ∈ incEdges v := by
          have : ∀ x ∈ parSubsets v, ∀ y ∈ x, y ∈ incEdges v := fun x hx y hy => by
            simp only [parSubsets, List.mem_map, List.mem_filter, List.mem_sublists] at hx
            rcases hx with ⟨s, hs, rfl⟩
            rcases List.mem_cons.1 hy with rfl | hys
            · exact firstEdge_mem_incEdges v
            · have := List.mem_of_mem_erase (hs.1.subset hys)
              simpa [incEdges, edgeOf] using (List.mem_filter.1 this).2
          exact this l hl
        exact heinc (hsubl e h)
      simp [hnA, hnl]
  have hsum_eq : ∀ (v : V) (A : Finset E) (l : List E),
      (∀ e : E, e ∈ l ↔ e ∈ A) → l.Nodup →
      (l.map (forceAt P s v)).sum = ∑ e ∈ A, forceAt P s v e := by
    intro v A l hiff hnd
    have hl : l.toFinset = A := by ext e; simp [hiff]
    rw [← hl, List.sum_toFinset _ hnd]
  intro v
  have hpar2 : ∀ A ∈ (incEdges v).powerset, firstEdge v ∈ A → A ≠ incEdges v →
      ∀ B ∈ (incEdges v).powerset, firstEdge v ∈ B → B ≠ incEdges v →
      A ≠ B → det2 (∑ e ∈ A, forceAt P s v e) (∑ e ∈ B, forceAt P s v e) ≠ 0 := by
    intro A hA hfeA hneA B hB hfeB hneB hAB
    rw [Finset.mem_powerset] at hA hB
    obtain ⟨lA, hlA, hiffA, hndA⟩ := hsub_match v A hA hfeA hneA
    obtain ⟨lB, hlB, hiffB, hndB⟩ := hsub_match v B hB hfeB hneB
    have hlne : lA ≠ lB := fun heq => hAB (by ext e; rw [← hiffA, ← hiffB, heq])
    rw [← hsum_eq v A lA hiffA hndA, ← hsum_eq v B lB hiffB hndB]
    obtain ⟨i, hgetA⟩ := List.get_of_mem hlA
    obtain ⟨j, hgetB⟩ := List.get_of_mem hlB
    have hij : i.1 ≠ j.1 := fun h => hlne (by
      rw [← hgetA, ← hgetB]
      congr 1; exact Fin.ext h)
    have hmem_pair : ∀ x y : Fin (parSubsets v).length, x.1 < y.1 →
        (v, (parSubsets v).get x, (parSubsets v).get y) ∈ nonParPairs := fun x y hxy => by
      simp only [nonParPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq]
      exact ⟨v, x, y, hxy, rfl⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hp := hpairs _ (hmem_pair i j hlt)
      rw [← hgetA, ← hgetB]
      exact hp
    · have hp := hpairs _ (hmem_pair j i hgt)
      have hdet : det2 ((parSubsets v).get i |>.map (forceAt P s v)).sum
          ((parSubsets v).get j |>.map (forceAt P s v)).sum =
          -det2 ((parSubsets v).get j |>.map (forceAt P s v)).sum
            ((parSubsets v).get i |>.map (forceAt P s v)).sum := by
        simp [det2]; ring
      rw [← hgetA, ← hgetB, hdet]
      exact neg_ne_zero.2 hp
  refine ⟨?_, firstEdge v, firstEdge_mem_incEdges v, hpar2⟩
  intro A hAne hAss hzero
  have hdeg_all : ∀ w : V, 3 ≤ (incEdges w).card := by decide
  have hdeg : 3 ≤ (incEdges v).card := hdeg_all v
  have hmem_sub : ∀ e ∈ incEdges v, {firstEdge v, e} ⊆ incEdges v := fun e he x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exact firstEdge_mem_incEdges v; exact he
  have exists_other : ∀ X : Finset E, X ⊆ incEdges v → firstEdge v ∈ X → X ≠ incEdges v →
      ∃ Y ∈ (incEdges v).powerset, firstEdge v ∈ Y ∧ Y ≠ incEdges v ∧ X ≠ Y := by
    intro X hX hfeX hneX
    by_cases hsing : X = {firstEdge v}
    · have hex : ∃ e ∈ incEdges v, e ≠ firstEdge v := by
        by_contra hno
        have hsub : incEdges v ⊆ {firstEdge v} := fun e he => by
          by_contra hne; exact hno ⟨e, he, Finset.notMem_singleton.1 hne⟩
        have := Finset.card_le_card hsub; simp at this; omega
      rcases hex with ⟨e, he, hene⟩
      refine ⟨{firstEdge v, e}, Finset.mem_powerset.2 (hmem_sub e he), by simp, ?_, ?_⟩
      · intro heq
        have hcard := congrArg Finset.card heq
        have hc2 : ({firstEdge v, e} : Finset E).card ≤ 2 := Finset.card_le_two
        omega
      · intro heq; rw [hsing] at heq
        have : e ∈ ({firstEdge v} : Finset E) := heq ▸ by simp
        exact hene (Finset.mem_singleton.1 this)
    · refine ⟨{firstEdge v}, Finset.mem_powerset.2 (by simp [firstEdge_mem_incEdges v]),
        Finset.mem_singleton_self _, ?_, fun h => hsing h⟩
      intro heq
      have hcard := congrArg Finset.card heq
      simp at hcard; omega
  by_cases hfeA : firstEdge v ∈ A
  · obtain ⟨B, hB, hfeB, hneB, hne⟩ := exists_other A hAss.subset hfeA hAss.ne
    have hdet := hpar2 A (Finset.mem_powerset.2 hAss.subset) hfeA hAss.ne B hB hfeB hneB hne
    rw [hzero] at hdet
    simp [det2] at hdet
  · let A' := incEdges v \ A
    have hfeA' : firstEdge v ∈ A' := Finset.mem_sdiff.2 ⟨firstEdge_mem_incEdges v, hfeA⟩
    have hA'sub : A' ⊆ incEdges v := Finset.sdiff_subset
    have hA'ne : A' ≠ incEdges v := by
      intro heq
      rcases hAne with ⟨e, he⟩
      have heinc : e ∈ incEdges v := hAss.subset he
      have : e ∈ A' := heq ▸ heinc
      exact (Finset.mem_sdiff.1 this).2 he
    have hsum_split : ∑ e ∈ A, forceAt P s v e + ∑ e ∈ A', forceAt P s v e =
        ∑ e ∈ incEdges v, forceAt P s v e := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1
      exact Finset.union_sdiff_of_subset hAss.subset
    rw [sum_incEdges_forceAt_eq_zero hs v, hzero, zero_add] at hsum_split
    obtain ⟨B, hB, hfeB, hneB, hne⟩ := exists_other A' hA'sub hfeA' hA'ne
    have hdet := hpar2 A' (Finset.mem_powerset.2 hA'sub) hfeA' hA'ne B hB hfeB hneB hne
    rw [hsum_split] at hdet
    simp [det2] at hdet

/-! ## Section 3: Appendix A.2 Quadratic (Eq. 3.3), Rational Family (Eq. 3.4), Cofactors (Eq. 3.5) -/

def mu_val : ℤ := -73151527680000

def f_quad (x y : ℝ) : ℝ :=
  286681 * x ^ 2 - 331847 * x * y + 11443 * y ^ 2 - 4565757 * x + 2127792 * y

def P_with0_R (x y : ℝ) : Placement ℝ := fun i =>
  if i == 0 then (x, y) else ((P_with0 0 0 i).1, (P_with0 0 0 i).2)

def denom_m (m : ℝ) : ℝ :=
  11443 * m ^ 2 - 331847 * m + 286681

noncomputable def t_rat (m : ℝ) : ℝ :=
  (4565757 - 2127792 * m) / denom_m m

/-- Rational family `P(m)` in Eq. (3.4). -/
noncomputable def P_family (m : ℝ) : Placement ℝ :=
  P_with0_R (t_rat m) (m * t_rat m)

/-- Specialize `F_poly` at the fixed points `p₁,...,p₉` of (3.2) into `MvPolynomial (Fin 2) ℤ`. -/
noncomputable def F_0_poly : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun (vc : Fin 10 × Fin 2) =>
      if vc.1 == 0 then MvPolynomial.X vc.2
      else MvPolynomial.C (if vc.2 == 0 then (P_with0 0 0 vc.1).1 else (P_with0 0 0 vc.1).2))
    F_poly

private theorem F_0_poly_totalDegree_le : F_0_poly.totalDegree ≤ 2 := by
  have hle := F_poly_blockDeg_le 0
  let φ : MvPolynomial (Fin 10 × Fin 2) ℤ →+* MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun vc =>
      if vc.1 == 0 then MvPolynomial.X vc.2
      else MvPolynomial.C (if vc.2 == 0 then (P_with0 0 0 vc.1).1 else (P_with0 0 0 vc.1).2)
  change (φ F_poly).totalDegree ≤ 2
  conv_lhs => rw [F_poly.as_sum]
  rw [map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun m hm => ?_)
  have hm2 : m (0, 0) + m (0, 1) ≤ 2 := hle m hm
  have hmon : φ (MvPolynomial.monomial m (F_poly.coeff m)) =
      MvPolynomial.C (F_poly.coeff m) *
        (∏ vc ∈ m.support,
          (if vc.1 == 0 then MvPolynomial.X vc.2
           else MvPolynomial.C (if vc.2 == 0 then (P_with0 0 0 vc.1).1 else (P_with0 0 0 vc.1).2)) ^
          m vc) := by
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd, MvPolynomial.eval₂Hom_C,
      Finsupp.prod]
    simp [φ]
  rw [hmon]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  have hsum_le : ∑ vc ∈ m.support,
      ((if vc.1 == 0 then MvPolynomial.X vc.2
        else MvPolynomial.C (if vc.2 == 0 then (P_with0 0 0 vc.1).1
          else (P_with0 0 0 vc.1).2) : MvPolynomial (Fin 2) ℤ) ^ m vc).totalDegree ≤
      ∑ vc ∈ m.support, (if vc.1 == 0 then m vc else 0) := by
    refine Finset.sum_le_sum fun vc _ => ?_
    by_cases h0 : vc.1 = 0
    · have hb : (vc.1 == 0) = true := beq_iff_eq.2 h0
      simp only [hb, ↓reduceIte]
      refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
      simp [MvPolynomial.totalDegree_X]
    · have hb : (vc.1 == 0) = false := beq_false_of_ne h0
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [← map_pow, MvPolynomial.totalDegree_C]
  refine le_trans hsum_le ?_
  have hsplit : ∑ vc ∈ m.support, (if vc.1 == 0 then m vc else 0) ≤ m (0, 0) + m (0, 1) := by
    calc ∑ vc ∈ m.support, (if vc.1 == 0 then m vc else 0) ≤
          ∑ vc : Fin 10 × Fin 2, (if vc.1 == 0 then m vc else 0) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = m (0, 0) + m (0, 1) := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (0 : Fin 10) (fun v _ hv => by
          simp [beq_false_of_ne hv]) (fun h => absurd (Finset.mem_univ _) h)]
        simp [Fin.sum_univ_two]
  omega

private theorem eval_F_0_poly {R : Type*} [CommRing R] (x y : R) :
    MvPolynomial.eval ![x, y] (MvPolynomial.map (Int.castRingHom R) F_0_poly) =
      evalF (fun i => if i == 0 then (x, y) else ((P_with0 0 0 i).1, (P_with0 0 0 i).2)) := by
  have hcomp : ∀ P : MvPolynomial (Fin 10 × Fin 2) ℤ,
      MvPolynomial.eval₂ (Int.castRingHom R) ![x, y]
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun vc : Fin 10 × Fin 2 =>
            if vc.1 == 0 then MvPolynomial.X vc.2
            else MvPolynomial.C (if vc.2 == 0 then (P_with0 0 0 vc.1).1 else (P_with0 0 0 vc.1).2)) P) =
      MvPolynomial.eval₂ (Int.castRingHom R)
        (coordVec (fun i => if i == 0 then (x, y) else ((P_with0 0 0 i).1, (P_with0 0 0 i).2))) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂_C]
    | add p q hp hq =>
      simp only [map_add, MvPolynomial.eval₂_add, hp, hq]
    | mul_X p vc hp =>
      rw [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, hp]
      congr 1
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂_X]
      rcases vc with ⟨v, c⟩
      fin_cases c <;> by_cases hv : v = 0
      · subst hv; simp [coordVec]
      · simp only [beq_false_of_ne hv, Bool.false_eq_true, ↓reduceIte, Fin.zero_eta,
          beq_self_eq_true, coordVec]
        rw [MvPolynomial.eval₂_C]; rfl
      · subst hv; simp [coordVec]
      · simp only [beq_false_of_ne hv, Bool.false_eq_true, ↓reduceIte, Fin.mk_one, Fin.isValue,
          beq_iff_eq, one_ne_zero, coordVec]
        rw [MvPolynomial.eval₂_C]; rfl
  have h1 := hcomp F_poly
  rw [MvPolynomial.eval_map]
  simpa [F_0_poly, evalF, MvPolynomial.aeval_def, Algebra.algebraMap_eq_smul_one] using h1

private theorem map_intCast_det {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (M.map (Int.cast : ℤ → R)).det = (M.det : R) := by
  have h := (RingHom.map_det (Int.castRingHom R) M).symm
  simpa [RingHom.mapMatrix_apply] using h

private theorem pinnedMat_eq_pinnedMatrixAt_1_3 {R : Type*} [CommRing R] (P : Placement R) :
    Matrix.of (pinnedMat P) = pinnedMatrixAt 1 3 (by decide) false P := by
  ext e c; simp [pinnedMat, pinnedMatrixAt_1_3_eq_pinnedMat]

/-- **Eq. (3.3)** & **Appendix A.2**: For any `x, y : ℝ`,
    `det(pinnedMat (P_with0_R x y)) = mu_val * f_quad x y`. -/
theorem eval_D_P_with0 (x y : ℝ) :
    (Matrix.of (pinnedMat (P_with0_R x y))).det = (mu_val : ℝ) * f_quad x y := by
  let Q := MvPolynomial.map (Int.castRingHom ℚ) F_0_poly
  have hdegQ : Q.totalDegree ≤ 2 := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm => ?_
    exact le_trans (MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset _ _ hm)) F_0_poly_totalDegree_le
  have hfixed : ∀ a b : ℤ,
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q =
        (((Matrix.of (pinnedMat (P_with0 a b))).det : ℤ) : ℚ) := fun a b => by
    have hsub : (fun i => if i == 0 then ((a : ℚ), (b : ℚ))
        else (((P_with0 0 0 i).1 : ℚ), ((P_with0 0 0 i).2 : ℚ))) =
        fun i => (((P_with0 a b i).1 : ℚ), ((P_with0 a b i).2 : ℚ)) := by
      ext i <;> fin_cases i <;> rfl
    have hdet : (Matrix.of (pinnedMat (fun i => (((P_with0 a b i).1 : ℚ), ((P_with0 a b i).2 : ℚ))))).det =
        ((Matrix.of (pinnedMat (P_with0 a b))).det : ℚ) := by
      have hmat : Matrix.of (pinnedMat (fun i => (((P_with0 a b i).1 : ℚ), ((P_with0 a b i).2 : ℚ)))) =
          (Matrix.of (pinnedMat (P_with0 a b))).map (Int.cast : ℤ → ℚ) := by
        ext r c; simp [pinnedMat, rigidityEntry]
      rw [hmat, map_intCast_det]
    have h13 : (((P_with0 a b 3).1 : ℚ) - ((P_with0 a b 1).1 : ℚ)) = 1 := by
      norm_num [P_with0]
    have hevF := eval_F_0_poly (a : ℚ) (b : ℚ)
    rw [hsub] at hevF
    have hD := eval_D_eq_mul_evalF (fun i => (((P_with0 a b i).1 : ℚ), ((P_with0 a b i).2 : ℚ)))
    rw [← pinnedMat_eq_pinnedMatrixAt_1_3, h13, one_mul, hdet] at hD
    exact hevF.trans hD.symm
  have hv00 : MvPolynomial.eval ![0, 0] Q = 0 := by simpa [a2_00_det] using hfixed 0 0
  have hv10 : MvPolynomial.eval ![1, 0] Q = (313020946458823680000 : ℚ) := by
    simpa [a2_10_det] using hfixed 1 0
  have hvm10 : MvPolynomial.eval ![-1, 0] Q = (-354963252672483840000 : ℚ) := by
    simpa [a2_m10_det] using hfixed (-1) 0
  have hv01 : MvPolynomial.eval ![0, 1] Q = (-156488308316524800000 : ℚ) := by
    simpa [a2_01_det] using hfixed 0 1
  have hv0m1 : MvPolynomial.eval ![0, -1] Q = (154814162454040320000 : ℚ) := by
    simpa [a2_0m1_det] using hfixed 0 (-1)
  have hv11 : MvPolynomial.eval ![1, 1] Q = (180807753148323840000 : ℚ) := by
    simpa [a2_11_det] using hfixed 1 1
  have hQ_eq := quad_eq_of_six_points (R := ℚ) (1 / 2) (by norm_num) Q hdegQ
  have hQ_explicit : Q =
      MvPolynomial.C ((mu_val : ℚ) * 286681) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (-(mu_val : ℚ) * 331847) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C ((mu_val : ℚ) * 11443) * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C (-(mu_val : ℚ) * 4565757) * MvPolynomial.X 0 +
      MvPolynomial.C ((mu_val : ℚ) * 2127792) * MvPolynomial.X 1 + 0 := by
    rw [hQ_eq]
    rw [hv00, hv10, hvm10, hv01, hv0m1, hv11]
    norm_num [mu_val]
  have hmapR := congr_arg (MvPolynomial.map (algebraMap ℚ ℝ)) hQ_explicit
  have hF0_eq : MvPolynomial.map (Int.castRingHom ℝ) F_0_poly =
      MvPolynomial.map (algebraMap ℚ ℝ) Q := by
    dsimp only [Q]
    rw [MvPolynomial.map_map]
    congr 1
  have hevR := congr_arg (MvPolynomial.eval ![x, y]) hmapR
  rw [← hF0_eq, eval_F_0_poly x y] at hevR
  have hPeq : (fun i => if i == 0 then (x, y) else (((P_with0 0 0 i).1 : ℝ), ((P_with0 0 0 i).2 : ℝ))) =
      P_with0_R x y := rfl
  rw [hPeq] at hevR
  have h13 : (P_with0_R x y 3).1 - (P_with0_R x y 1).1 = 1 := by
    dsimp [P_with0_R, P_with0]; norm_num
  have hD := eval_D_eq_mul_evalF (P_with0_R x y)
  rw [← pinnedMat_eq_pinnedMatrixAt_1_3, h13, one_mul] at hD
  rw [hD, hevR]
  simp only [map_add, map_mul, map_neg, map_pow, map_zero,
    MvPolynomial.map_C, MvPolynomial.map_X,
    MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, eq_ratCast]
  push_cast [f_quad]
  ring

/-- Along the rational family `P(m)` (Eq. 3.4), `evalF (P_family m) = 0` wherever `denom_m m ≠ 0`. -/
theorem evalF_P_family {m : ℝ} (hm : denom_m m ≠ 0) : evalF (P_family m) = 0 := by
  have h13 : (P_family m 3).1 - (P_family m 1).1 = 1 := by
    dsimp [P_family, P_with0_R, P_with0]; norm_num
  have hD := eval_D_eq_mul_evalF (P_family m)
  rw [← pinnedMat_eq_pinnedMatrixAt_1_3, h13, one_mul, P_family, eval_D_P_with0] at hD
  have hf : f_quad (t_rat m) (m * t_rat m) = 0 := by
    dsimp only [f_quad, t_rat]
    field_simp [hm]
    dsimp only [denom_m]
    ring
  rw [hf, mul_zero] at hD
  exact hD.symm

/-- Explicit cofactor stress vector `s_i(P) = (-1)^i det(R(P)_{\hat i, J})` from Eq. (3.5). -/
noncomputable def cofactorStress {R : Type*} [CommRing R] (P : Placement R) (e : E) : R :=
  (-1 : R) ^ e.1 * (Matrix.of (cofactorSub P e)).det

/-- **Eq. (3.5) equilibrium**: On `{P | evalF P = 0}`, the cofactor vector `cofactorStress P`
    belongs to `StressSpace P`. -/
theorem cofactorStress_mem_stressSpace {P : Placement ℝ} (hF : evalF P = 0) :
    cofactorStress P ∈ StressSpace P := by
  have hrk : (rigidityMatrix P).rank ≤ 16 := by
    by_contra hnot
    have hgt : 16 < (rigidityMatrix P).rank := by omega
    have hr17 : (rigidityMatrix P).rank = 17 := le_antisymm (Matrix.rank_le_height _) hgt
    obtain ⟨s, hsne, hsmem⟩ := (evalF_eq_zero_iff_exists_stress P).1 hF
    have htr : (rigidityMatrix P)ᵀ.rank = 17 := by simpa [Matrix.rank_transpose] using hr17
    have hdim := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (rigidityMatrix P)ᵀ)
    have htr' : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (rigidityMatrix P)ᵀ)) = 17 := htr
    have hfin : Module.finrank ℝ (E → ℝ) = 17 := Module.finrank_fin_fun ℝ
    have hker0 : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (rigidityMatrix P)ᵀ)) = 0 := by omega
    have hmem_ker : s ∈ LinearMap.ker (Matrix.mulVecLin (rigidityMatrix P)ᵀ) := by
      simpa [StressSpaceK, LinearMap.mem_ker, Matrix.mulVecLin_apply] using hsmem
    have hs0 : s = 0 := by
      have hbot : LinearMap.ker (Matrix.mulVecLin (rigidityMatrix P)ᵀ) = ⊥ :=
        Submodule.finrank_eq_zero.1 hker0
      rw [hbot, Submodule.mem_bot] at hmem_ker
      exact hmem_ker
    exact hsne hs0
  have hmul : ∀ c : Fin 20, ((rigidityMatrix P)ᵀ *ᵥ cofactorStress P) c = 0 := by
    intro c
    let augCol : Fin 17 → Fin 20 := Fin.cases c jColFn
    let M : Matrix E (Fin 17) ℝ := (rigidityMatrix P).submatrix id augCol
    have hdet0 : M.det = 0 := by
      have hrM : M.rank ≤ 16 := le_trans (Matrix.rank_submatrix_le _ _ _) hrk
      by_contra hnz
      have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hnz)
      have hr17 : M.rank = 17 := by simpa [Fintype.card_fin] using Matrix.rank_of_isUnit M hunit
      omega
    have hexp := Matrix.det_succ_column_zero M
    have hsum : (∑ e : E, (-1 : ℝ) ^ (e : ℕ) * M e 0 * (M.submatrix e.succAbove Fin.succ).det) =
        ((rigidityMatrix P)ᵀ *ᵥ cofactorStress P) c := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hM0 : M e 0 = (rigidityMatrix P)ᵀ c e := by simp [M, augCol]
      have hsub : M.submatrix e.succAbove Fin.succ = Matrix.of (cofactorSub P e) := by
        ext r c'; simp [M, augCol, cofactorSub, rigidityMatrix]
      rw [hM0, hsub, cofactorStress]
      ring
    rw [hexp, hsum] at hdet0
    exact hdet0
  change (rigidityMatrix P)ᵀ *ᵥ cofactorStress P = 0
  ext c; exact hmul c

/-! ## Section 4: Certificates at `P(19)` and `P(20)` -/

theorem denom_19 : denom_m 19 = -1887489 := by norm_num [denom_m]
theorem denom_19_ne_zero : denom_m 19 ≠ 0 := by norm_num [denom_m]

theorem t_rat_19 : t_rat 19 = 19 := by norm_num [t_rat, denom_m]

theorem P_family_19 : P_family 19 = fun v => (((P19_pts v).1 : ℝ), ((P19_pts v).2 : ℝ)) := by
  ext v <;> fin_cases v <;> (simp [P_family, P_with0_R, P19_pts, P_with0, t_rat_19]; try norm_num)

def s19_R (e : E) : ℝ := (s19_vec.getD e.1 0 : ℝ)

theorem s19_mem_stressSpace : s19_R ∈ StressSpace (P_family 19) := by
  have hc := s19_in_kernel
  rw [List.all_eq_true] at hc
  change (rigidityMatrix (P_family 19))ᵀ *ᵥ s19_R = 0
  ext c
  have hcz := hc c (List.mem_finRange c)
  rw [beq_iff_eq, dotF_eq_sum] at hcz
  have hcast := congr_arg (Int.cast : ℤ → ℝ) hcz
  push_cast at hcast
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct]
  rw [← hcast]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hr : (rigidityMatrix (P_family 19))ᵀ c e = ((rigidityEntry P19_pts e c : ℤ) : ℝ) := by
    rw [P_family_19]
    simp [rigidityMatrix, rigidityEntry]
  rw [hr, s19_R, mul_comm]

private theorem int_ne_zero_of_zmod_q_ne {z : ℤ} {a : ℕ} (ha : 0 < a) (haq : a < q)
    (hz : (z : ZMod q) = (a : ZMod q)) : (z : ℝ) ≠ 0 := by
  intro hr
  have hz0 : z = 0 := Int.cast_eq_zero.1 hr
  rw [hz0, Int.cast_zero] at hz
  have hmod : (a : ZMod q) = 0 := hz.symm
  rw [ZMod.natCast_eq_zero_iff] at hmod
  exact absurd (Nat.le_of_dvd ha hmod) (not_le_of_gt haq)

theorem P19_cof0_ne_zero : cofactorStress (P_family 19) 0 ≠ 0 := by
  have hz := p19_cof0_det_mod
  rw [map_intCast_det] at hz
  have hne : ((Matrix.of (cofactorSub P19_pts 0)).det : ℝ) ≠ 0 :=
    int_ne_zero_of_zmod_q_ne (by decide) (by decide) hz
  have hR : (Matrix.of (cofactorSub (P_family 19) 0)).det =
      ((Matrix.of (cofactorSub P19_pts 0)).det : ℝ) := by
    have hmat : Matrix.of (cofactorSub (P_family 19) 0) =
        (Matrix.of (cofactorSub P19_pts 0)).map (Int.cast : ℤ → ℝ) := by
      rw [P_family_19]; ext r c; simp [cofactorSub, rigidityEntry]
    rw [hmat, map_intCast_det]
  simpa [cofactorStress, hR] using hne

theorem P19_rank16 : (rigidityMatrix (P_family 19)).rank = 16 := by
  have hle : (rigidityMatrix (P_family 19)).rank ≤ 16 := by
    by_contra hnot
    have hr17 : (rigidityMatrix (P_family 19)).rank = 17 :=
      le_antisymm (Matrix.rank_le_height _) (by omega)
    have htr : (rigidityMatrix (P_family 19))ᵀ.rank = 17 := by
      simpa [Matrix.rank_transpose] using hr17
    have hdim := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (rigidityMatrix (P_family 19))ᵀ)
    have htr' : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (rigidityMatrix (P_family 19))ᵀ)) = 17 := htr
    have hfin : Module.finrank ℝ (E → ℝ) = 17 := Module.finrank_fin_fun ℝ
    have hker0 : LinearMap.ker (Matrix.mulVecLin (rigidityMatrix (P_family 19))ᵀ) = ⊥ :=
      Submodule.finrank_eq_zero.1 (by omega)
    have hmem := s19_mem_stressSpace
    change s19_R ∈ LinearMap.ker (Matrix.mulVecLin (rigidityMatrix (P_family 19))ᵀ) at hmem
    rw [hker0, Submodule.mem_bot] at hmem
    have hs0 : s19_R 0 ≠ 0 := by norm_num [s19_R, s19_vec]
    exact hs0 (congrFun hmem 0)
  have hge : 16 ≤ (rigidityMatrix (P_family 19)).rank := by
    have hsub : Matrix.of (cofactorSub (P_family 19) 0) =
        (rigidityMatrix (P_family 19)).submatrix (Fin.succAbove 0) jColFn := by
      ext r c; simp [cofactorSub, rigidityMatrix]
    have hnz : (Matrix.of (cofactorSub (P_family 19) 0)).det ≠ 0 := by
      have hc := P19_cof0_ne_zero; simpa [cofactorStress] using hc
    have hrk16 : (Matrix.of (cofactorSub (P_family 19) 0)).rank = 16 := by
      simpa [Fintype.card_fin] using
        Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hnz))
    rw [hsub] at hrk16
    calc 16 = ((rigidityMatrix (P_family 19)).submatrix (Fin.succAbove 0) jColFn).rank := hrk16.symm
      _ ≤ (rigidityMatrix (P_family 19)).rank := Matrix.rank_submatrix_le _ _ _
  omega

theorem P19_stress_vanishes_last5 {s : E → ℝ} (hs : s ∈ StressSpace (P_family 19))
    {e : E} (he : 12 ≤ e.1) : s e = 0 := by
  have htr : (rigidityMatrix (P_family 19))ᵀ.rank = 16 := by
    rw [Matrix.rank_transpose, P19_rank16]
  have hdim := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (rigidityMatrix (P_family 19))ᵀ)
  have htr' : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (rigidityMatrix (P_family 19))ᵀ)) = 16 := htr
  have hfin : Module.finrank ℝ (E → ℝ) = 17 := Module.finrank_fin_fun ℝ
  have hker1 : Module.finrank ℝ (StressSpace (P_family 19)) = 1 := by
    change Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (rigidityMatrix (P_family 19))ᵀ)) = 1
    omega
  have hs19_ne : s19_R ≠ 0 := fun h => by
    have : s19_R 0 = 0 := congrFun h 0
    norm_num [s19_R, s19_vec] at this
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (by
    have hsp : Submodule.span ℝ {s19_R} = StressSpace (P_family 19) := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.2 (Set.singleton_subset_iff.2 s19_mem_stressSpace)) ?_
      rw [finrank_span_singleton hs19_ne, hker1]
    rw [hsp]; exact hs)
  have hs_e : s e = c * s19_R e := by rw [← hc]; simp [smul_eq_mul]
  have hz : s19_R e = 0 := by
    fin_cases e <;> simp at he <;> norm_num [s19_R, s19_vec]
  rw [hs_e, hz, mul_zero]

/-- `P(19)` admits NO non-parallelizable stress (Preprint 1 Sec. 3, p. 4). -/
theorem P19_no_nonParallelizable :
    ¬ ∃ s ∈ StressSpace (P_family 19), IsNonParallelizable (P_family 19) s := by
  rintro ⟨s, hs, hnp⟩
  have hs12 : s 12 = 0 := P19_stress_vanishes_last5 hs (by decide)
  have hA_ne : ({(12 : E)} : Finset E).Nonempty := ⟨12, by simp⟩
  have hA_sub : ({(12 : E)} : Finset E) ⊂ incEdges 5 := by decide
  have hsum0 : ∑ e ∈ ({(12 : E)} : Finset E), forceAt (P_family 19) s 5 e = 0 := by
    simp [forceAt, hs12]
  exact (hnp 5).1 {12} hA_ne hA_sub hsum0

/-! ### `P(19)` General Position via 7 Chunked `ZMod q` Certificates over the 658 `nonStarTriples` -/

private def p19LineZMod (e : E) (i : Fin 3) : ZMod q :=
  let (u, v) := edgeFn e
  let a : Fin 3 → ZMod q := ![(P19_pts u).1, (P19_pts u).2, 1]
  let b : Fin 3 → ZMod q := ![(P19_pts v).1, (P19_pts v).2, 1]
  cross3 a b i

private theorem p19_gp_from_all (e₁ : E) :
    (nonStarTriplesFrom e₁).all (fun p =>
      det3 (p19LineZMod e₁) (p19LineZMod p.1) (p19LineZMod p.2) != 0) = true := by
  fin_cases e₁ <;> decide

theorem P19_nonStarTriples_nonzero :
    ∀ t ∈ nonStarTriples,
      det3 (supportingLine (P_family 19) t.1) (supportingLine (P_family 19) t.2.1)
        (supportingLine (P_family 19) t.2.2) ≠ 0 := by
  intro t ht hdet0
  rcases t with ⟨e₁, e₂, e₃⟩
  have hmem : (e₂, e₃) ∈ nonStarTriplesFrom e₁ := by
    simp only [nonStarTriples, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
      Prod.mk.injEq] at ht
    rcases ht with ⟨a, ⟨p, hp, rfl, rfl, rfl⟩⟩
    exact hp
  have hz := List.all_eq_true.1 (p19_gp_from_all e₁) (e₂, e₃) hmem
  simp only [bne_iff_ne, ne_eq] at hz
  apply hz
  let detZ : ℤ := det3 (supportingLine P19_pts e₁) (supportingLine P19_pts e₂)
    (supportingLine P19_pts e₃)
  have hcastR : det3 (supportingLine (P_family 19) e₁) (supportingLine (P_family 19) e₂)
      (supportingLine (P_family 19) e₃) = (detZ : ℝ) := by
    rw [P_family_19]
    have hline : ∀ e : E, supportingLine (fun v => (((P19_pts v).1 : ℝ), ((P19_pts v).2 : ℝ))) e =
        fun i => ((supportingLine P19_pts e i : ℤ) : ℝ) := fun e => by
      ext i; fin_cases i <;> simp [supportingLine, cross3]
    simp [detZ, hline, det3, Matrix.det_fin_three]
  have hZ0 : detZ = 0 := Int.cast_eq_zero.1 (by rw [← hcastR]; exact hdet0)
  have hlineZ : ∀ e : E, p19LineZMod e = fun i => ((supportingLine P19_pts e i : ℤ) : ZMod q) := fun e => by
    ext i; fin_cases i <;> simp [p19LineZMod, supportingLine, cross3]
  have hcastQ : det3 (p19LineZMod e₁) (p19LineZMod e₂) (p19LineZMod e₃) = (detZ : ZMod q) := by
    simp [detZ, hlineZ, det3, Matrix.det_fin_three]
  rw [hcastQ, hZ0, Int.cast_zero]

theorem P19_inGeneralPosition : InGeneralPosition (P_family 19) :=
  inGeneralPosition_of_nonStarTriples P19_nonStarTriples_nonzero

theorem P19_distinct : HasDistinctVertices (P_family 19) := by
  have hc : (List.finRange 10).all (fun u =>
      (List.finRange 10).all fun v =>
        u == v || !(P19_pts u == P19_pts v)) = true := by decide
  rw [List.all_eq_true] at hc
  intro u v huv
  by_contra hne
  have hc2 := (List.all_eq_true.1 (hc u (List.mem_finRange u))) v (List.mem_finRange v)
  rw [beq_false_of_ne hne, Bool.false_or, Bool.not_eq_true', beq_eq_false_iff_ne] at hc2
  apply hc2
  rw [P_family_19] at huv
  have h1 : ((P19_pts u).1 : ℝ) = ((P19_pts v).1 : ℝ) := congrArg Prod.fst huv
  have h2 : ((P19_pts u).2 : ℝ) = ((P19_pts v).2 : ℝ) := congrArg Prod.snd huv
  ext
  · exact Int.cast_injective h1
  · exact Int.cast_injective h2

/-! ### Cube Subgraph Rank Comparison (`P(19)` rank 11 vs `P_comp` rank 12) -/

/-- `12 × 16` rigidity matrix of the cube subgraph (edges `0..11`, vertices `0..7`). -/
def cubeRigidityMatrix {R : Type*} [Ring R] (P : Fin 10 → R × R) : Matrix (Fin 12) (Fin 16) R :=
  Matrix.of fun r c => rigidityEntry P ⟨r.1, by omega⟩ ⟨c.1, by omega⟩

theorem P19_cube_rank11 : (cubeRigidityMatrix (P_family 19)).rank = 11 := by
  have hdet_mod := cube19_rank11_det_mod
  rw [map_intCast_det] at hdet_mod
  have hnzR : ((Matrix.of cube19Sub).det : ℝ) ≠ 0 :=
    int_ne_zero_of_zmod_q_ne (by decide) (by decide) hdet_mod
  have hdetR : (Matrix.of (fun r c => (cube19Sub r c : ℝ))).det = ((Matrix.of cube19Sub).det : ℝ) := by
    have hm : Matrix.of (fun r c => (cube19Sub r c : ℝ)) =
        (Matrix.of cube19Sub).map (Int.cast : ℤ → ℝ) := rfl
    rw [hm, map_intCast_det]
  have hge11 : 11 ≤ (cubeRigidityMatrix (P_family 19)).rank := by
    have hr11 : (Matrix.of (fun r c => (cube19Sub r c : ℝ))).rank = 11 := by
      have h := Matrix.rank_of_isUnit (Matrix.of (fun r c => (cube19Sub r c : ℝ)))
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (by rw [hdetR]; exact hnzR)))
      rw [Fintype.card_fin] at h
      exact h
    have hsm : Matrix.of (fun r c => (cube19Sub r c : ℝ)) =
        (cubeRigidityMatrix (P_family 19)).submatrix (fun r : Fin 11 => ⟨r.1, by omega⟩)
          (fun c : Fin 11 => ⟨cube19Cols.getD c.1 0 % 20, by
            have : cube19Cols.getD c.1 0 % 20 < 16 := by revert c; decide
            omega⟩) := by
      ext r c; rw [P_family_19]; simp [cube19Sub, cubeRigidityMatrix, rigidityEntry]
    rw [hsm] at hr11
    calc 11 = ((cubeRigidityMatrix (P_family 19)).submatrix (fun r : Fin 11 => ⟨r.1, by omega⟩) _).rank := hr11.symm
      _ ≤ (cubeRigidityMatrix (P_family 19)).rank := Matrix.rank_submatrix_le _ _ _
  have hle11 : (cubeRigidityMatrix (P_family 19)).rank ≤ 11 := by
    let sCube : Fin 12 → ℝ := fun r => s19_R ⟨r.1, by omega⟩
    have hsne : sCube ≠ 0 := fun h => by
      have : sCube 0 = 0 := congrFun h 0
      norm_num [sCube, s19_R, s19_vec] at this
    have hker : (cubeRigidityMatrix (P_family 19))ᵀ *ᵥ sCube = 0 := by
      have hfull := congrFun (by exact s19_mem_stressSpace : (rigidityMatrix (P_family 19))ᵀ *ᵥ s19_R = 0)
      ext c
      have hcol := hfull ⟨c.1, by omega⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hcol ⊢
      have hsplit : ∑ e : E, (rigidityMatrix (P_family 19))ᵀ ⟨c.1, by omega⟩ e * s19_R e =
          ∑ r : Fin 12, (cubeRigidityMatrix (P_family 19))ᵀ c r * sCube r := by
        rw [← Fintype.sum_subtype_add_sum_subtype (p := fun e : E => e.1 < 12)]
        have hhi : ∑ e : {e : E // ¬ e.1 < 12},
            (rigidityMatrix (P_family 19))ᵀ ⟨c.1, by omega⟩ e.1 * s19_R e.1 = 0 := by
          refine Finset.sum_eq_zero fun e _ => ?_
          have h12 : 12 ≤ e.1.1 := Nat.not_lt.1 e.2
          have hs0 : s19_R e.1 = 0 := P19_stress_vanishes_last5 s19_mem_stressSpace h12
          simp [hs0]
        rw [hhi, add_zero]
        refine Finset.sum_bij (fun e _ => (⟨e.1.1, e.2⟩ : Fin 12)) (fun _ _ => Finset.mem_univ _)
          (fun a b _ _ h => Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h)))
          (fun r _ => ⟨⟨⟨r.1, by omega⟩, r.2⟩, Finset.mem_univ _, rfl⟩)
          (fun a _ => by simp [cubeRigidityMatrix, rigidityMatrix, sCube])
      rw [← hsplit]; exact hcol
    have htr_le : (cubeRigidityMatrix (P_family 19))ᵀ.rank ≤ 11 := by
      have hdim := LinearMap.finrank_range_add_finrank_ker
        (Matrix.mulVecLin (cubeRigidityMatrix (P_family 19))ᵀ)
      have hfin : Module.finrank ℝ (Fin 12 → ℝ) = 12 := Module.finrank_fin_fun ℝ
      have hmem : sCube ∈ LinearMap.ker (Matrix.mulVecLin (cubeRigidityMatrix (P_family 19))ᵀ) := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hker
      have hpos : 1 ≤ Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (cubeRigidityMatrix (P_family 19))ᵀ)) := by
        have hne_bot : LinearMap.ker (Matrix.mulVecLin (cubeRigidityMatrix (P_family 19))ᵀ) ≠ ⊥ := by
          intro hb; rw [hb, Submodule.mem_bot] at hmem; exact hsne hmem
        exact Nat.pos_of_ne_zero fun hz => hne_bot (Submodule.finrank_eq_zero.1 hz)
      change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (cubeRigidityMatrix (P_family 19))ᵀ)) ≤ 11
      omega
    rwa [← Matrix.rank_transpose (cubeRigidityMatrix (P_family 19))]
  omega

theorem P_comp_cube_rank12 :
    (cubeRigidityMatrix (fun i => (((P_comp i).1 : ℝ), ((P_comp i).2 : ℝ)))).rank = 12 := by
  have hle : (cubeRigidityMatrix (fun i => (((P_comp i).1 : ℝ), ((P_comp i).2 : ℝ)))).rank ≤ 12 :=
    Matrix.rank_le_height _
  have hdet_mod := cubeComp_rank12_det_mod
  rw [map_intCast_det] at hdet_mod
  have hnzR : ((Matrix.of cubeCompSub).det : ℝ) ≠ 0 :=
    int_ne_zero_of_zmod_q_ne (by decide) (by decide) hdet_mod
  have hdetR : (Matrix.of (fun r c => (cubeCompSub r c : ℝ))).det = ((Matrix.of cubeCompSub).det : ℝ) := by
    have hm : Matrix.of (fun r c => (cubeCompSub r c : ℝ)) =
        (Matrix.of cubeCompSub).map (Int.cast : ℤ → ℝ) := rfl
    rw [hm, map_intCast_det]
  have hge : 12 ≤ (cubeRigidityMatrix (fun i => (((P_comp i).1 : ℝ), ((P_comp i).2 : ℝ)))).rank := by
    have hr12 : (Matrix.of (fun r c => (cubeCompSub r c : ℝ))).rank = 12 := by
      have h := Matrix.rank_of_isUnit (Matrix.of (fun r c => (cubeCompSub r c : ℝ)))
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (by rw [hdetR]; exact hnzR)))
      rw [Fintype.card_fin] at h
      exact h
    have hsm : Matrix.of (fun r c => (cubeCompSub r c : ℝ)) =
        (cubeRigidityMatrix (fun i => (((P_comp i).1 : ℝ), ((P_comp i).2 : ℝ)))).submatrix id
          (fun c : Fin 12 => ⟨cubeCompCols.getD c.1 0 % 20, by
            have : cubeCompCols.getD c.1 0 % 20 < 16 := by revert c; decide
            omega⟩) := by
      ext r c; simp [cubeCompSub, cubeRigidityMatrix, rigidityEntry]
    rw [hsm] at hr12
    calc 12 = ((cubeRigidityMatrix (fun i => (((P_comp i).1 : ℝ), ((P_comp i).2 : ℝ)))).submatrix id _).rank :=
          hr12.symm
      _ ≤ (cubeRigidityMatrix (fun i => (((P_comp i).1 : ℝ), ((P_comp i).2 : ℝ)))).rank :=
          Matrix.rank_submatrix_le _ _ _
  omega

/-! ### Certificates at `P(20)`: Full Support & Non-Parallelizability -/

theorem denom_20 : denom_m 20 = -(D20 : ℝ) := by norm_num [denom_m, D20]
theorem denom_20_ne_zero : denom_m 20 ≠ 0 := by norm_num [denom_m]
theorem D20_R_ne_zero : (D20 : ℝ) ≠ 0 := by norm_num [D20]

theorem t_rat_20 : t_rat 20 = (x20_num : ℝ) / D20 := by
  norm_num [t_rat, denom_m, x20_num, D20]

theorem y_rat_20 : 20 * t_rat 20 = (y20_num : ℝ) / D20 := by
  norm_num [t_rat, denom_m, y20_num, D20]

/-- Scaled integer placement at `P(20)`: `P20_scaled v = D20 • P(20)_v`. -/
def P20_scaled (v : V) : ℤ × ℤ :=
  if v == 0 then (x20_num, y20_num) else (D20 * (P19_pts v).1, D20 * (P19_pts v).2)

theorem P20_scaled_eq (v : V) :
    ((P20_scaled v).1 : ℝ) = D20 * (P_family 20 v).1 ∧
    ((P20_scaled v).2 : ℝ) = D20 * (P_family 20 v).2 := by
  fin_cases v
  · simp [P20_scaled, P_family, P_with0_R, t_rat_20]
    norm_num [x20_num, y20_num, D20]
  all_goals
    simp [P20_scaled, P_family, P_with0_R, P19_pts, P_with0]

private def powD20 (e : E) : ℕ :=
  if e == 0 || e == 7 || e == 8 then 2 else 3

private theorem R20Z_eq_scaled (e : E) (c : Fin 20) :
    (R20Z e c : ℝ) = (if e == 0 || e == 7 || e == 8 then (D20 : ℝ) else 1) *
      rigidityEntry (P_family 20) e c := by
  have hsc : ∀ v : V,
      ((P20_scaled v).1 : ℝ) = D20 * (P_family 20 v).1 ∧
      ((P20_scaled v).2 : ℝ) = D20 * (P_family 20 v).2 := P20_scaled_eq
  dsimp only [R20Z]
  split_ifs with he0
  · have hcast : ((rigidityEntry P20_scaled e c : ℤ) : ℝ) =
        rigidityEntry (fun i => (((P20_scaled i).1 : ℝ), ((P20_scaled i).2 : ℝ))) e c := by
      dsimp [rigidityEntry]; split_ifs <;> simp
    change ((rigidityEntry P20_scaled e c : ℤ) : ℝ) = (D20 : ℝ) * rigidityEntry (P_family 20) e c
    rw [hcast]
    dsimp [rigidityEntry]
    split_ifs <;> simp [(hsc _).1, (hsc _).2, mul_sub]
  · rw [one_mul]
    have hnot0 : (edgeFn e).1 ≠ 0 ∧ (edgeFn e).2 ≠ 0 := by
      revert e he0; decide
    have hPeq : ∀ v : V, v ≠ 0 → ((P19_pts v).1 : ℝ) = (P_family 20 v).1 ∧
        ((P19_pts v).2 : ℝ) = (P_family 20 v).2 := fun v hv => by
      fin_cases v <;> simp at hv ⊢ <;> simp [P_family, P_with0_R, P19_pts, P_with0]
    have hcast : ((rigidityEntry P19_pts e c : ℤ) : ℝ) =
        rigidityEntry (fun i => (((P19_pts i).1 : ℝ), ((P19_pts i).2 : ℝ))) e c := by
      dsimp [rigidityEntry]; split_ifs <;> simp
    rw [hcast]
    dsimp [rigidityEntry]
    split_ifs with h1 h2 h3 h4 <;> simp [(hPeq _ hnot0.1).1, (hPeq _ hnot0.1).2,
      (hPeq _ hnot0.2).1, (hPeq _ hnot0.2).2]

private theorem cofactorSub20Z_det_eq (e : E) :
    ((Matrix.of (cofactorSub20Z e)).det : ℝ) =
      (D20 : ℝ) ^ powD20 e * (Matrix.of (cofactorSub (P_family 20) e)).det := by
  let rowScale (r : Fin 16) : ℝ :=
    if e.succAbove r == 0 || e.succAbove r == 7 || e.succAbove r == 8 then D20 else 1
  have hmat : Matrix.of (fun r c => (cofactorSub20Z e r c : ℝ)) =
      Matrix.of (fun r c => rowScale r * cofactorSub (P_family 20) e r c) := by
    ext r c
    simpa [cofactorSub20Z, cofactorSub, rowScale] using R20Z_eq_scaled (e.succAbove r) (jColFn c)
  have hdet_int : ((Matrix.of (cofactorSub20Z e)).det : ℝ) =
      (Matrix.of (fun r c => (cofactorSub20Z e r c : ℝ))).det := by
    have hm : Matrix.of (fun r c => (cofactorSub20Z e r c : ℝ)) =
        (Matrix.of (cofactorSub20Z e)).map (Int.cast : ℤ → ℝ) := rfl
    rw [hm, map_intCast_det]
  rw [hdet_int, hmat]
  have hmul : Matrix.of (fun r c => rowScale r * cofactorSub (P_family 20) e r c) =
      Matrix.diagonal rowScale * Matrix.of (cofactorSub (P_family 20) e) := by
    ext r c
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single r (fun r' _ hr' => by simp [hr'.symm]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  rw [hmul, Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  have hcnt_all : ∀ e' : E, (Finset.univ.filter fun r : Fin 16 =>
      e'.succAbove r == 0 || e'.succAbove r == 7 || e'.succAbove r == 8).card = powD20 e' := by
    decide
  have hcnt := hcnt_all e
  have hprod : ∏ r : Fin 16, rowScale r = (D20 : ℝ) ^ powD20 e := by
    dsimp only [rowScale]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcnt]
  exact hprod

/-- Integer-scaled stress vector at `P(20)`: `s20Z e = D20^3 * cofactorStress (P_family 20) e`. -/
def s20Z (e : E) : ℤ :=
  (-1 : ℤ) ^ e.1 * (if e == 0 || e == 7 || e == 8 then D20 else 1) *
    (Matrix.of (cofactorSub20Z e)).det

theorem s20Z_eq_scaled (e : E) :
    (s20Z e : ℝ) = (D20 : ℝ) ^ 3 * cofactorStress (P_family 20) e := by
  dsimp only [s20Z]
  rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    cofactorSub20Z_det_eq e, cofactorStress]
  by_cases he : e = 0 ∨ e = 7 ∨ e = 8
  · have hb : (e == 0 || e == 7 || e == 8) = true := by
      rcases he with rfl | rfl | rfl <;> decide
    have hp : powD20 e = 2 := by simp [powD20, hb]
    simp only [hb, ↓reduceIte, hp]
    ring
  · have hb : (e == 0 || e == 7 || e == 8) = false := by
      fin_cases e <;> simp_all
    have hp : powD20 e = 3 := by simp [powD20, hb]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Int.cast_one, hp]
    ring

private def cof20ModVals : Array ℕ :=
  #[865879, 522597, 865182, 711890, 986144, 451086, 932314, 319444, 432733,
    744394, 619353, 793482, 63656, 779646, 595247, 729128, 743563]

private theorem cofactorSub20Z_det_mod_all (e : E) :
    (((Matrix.of (cofactorSub20Z e)).det : ℤ) : ZMod q) = (cof20ModVals.getD e.1 0 : ZMod q) := by
  rw [← map_intCast_det (R := ZMod q)]
  fin_cases e
  · exact p20_cof0_det_mod
  · exact p20_cof1_det_mod
  · exact p20_cof2_det_mod
  · exact p20_cof3_det_mod
  · exact p20_cof4_det_mod
  · exact p20_cof5_det_mod
  · exact p20_cof6_det_mod
  · exact p20_cof7_det_mod
  · exact p20_cof8_det_mod
  · exact p20_cof9_det_mod
  · exact p20_cof10_det_mod
  · exact p20_cof11_det_mod
  · exact p20_cof12_det_mod
  · exact p20_cof13_det_mod
  · exact p20_cof14_det_mod
  · exact p20_cof15_det_mod
  · exact p20_cof16_det_mod

theorem P20_cofactor_ne_zero (e : E) : cofactorStress (P_family 20) e ≠ 0 := by
  have hz := cofactorSub20Z_det_mod_all e
  have hpos : 0 < cof20ModVals.getD e.1 0 ∧ cof20ModVals.getD e.1 0 < q := by
    fin_cases e <;> norm_num [cof20ModVals, q]
  have hdet_nz : ((Matrix.of (cofactorSub20Z e)).det : ℝ) ≠ 0 :=
    int_ne_zero_of_zmod_q_ne hpos.1 hpos.2 hz
  rw [cofactorSub20Z_det_eq e] at hdet_nz
  have hcof_nz : (Matrix.of (cofactorSub (P_family 20) e)).det ≠ 0 :=
    right_ne_zero_of_mul hdet_nz
  intro h0
  rw [cofactorStress] at h0
  rcases mul_eq_zero.1 h0 with h1 | h2
  · exact absurd h1 (pow_ne_zero _ (by norm_num))
  · exact hcof_nz h2

private def s20ModArr : Array (ZMod q) :=
  #[948114, 477406, 865182, 288113, 986144, 548917, 932314, 639980, 838473,
    255609, 619353, 206521, 63656, 220357, 595247, 270875, 743563]

private theorem s20Z_mod_eq (e : E) : (s20Z e : ZMod q) = s20ModArr.getD e.1 0 := by
  dsimp only [s20Z]
  rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    cofactorSub20Z_det_mod_all e]
  fin_cases e <;> decide

private def p20ZMod (v : V) : ZMod q × ZMod q :=
  ((P20_scaled v).1, (P20_scaled v).2)

private theorem p20_nonParPairs_check :
    nonParPairs.all (fun p =>
      det2 (p.2.1.map (fun e => forceAt p20ZMod (fun e' => s20ModArr.getD e'.1 0) p.1 e)).sum
           (p.2.2.map (fun e => forceAt p20ZMod (fun e' => s20ModArr.getD e'.1 0) p.1 e)).sum != 0) = true := by
  decide

theorem P20_nonParPairs_nonzero :
    ∀ p ∈ nonParPairs,
      det2 (p.2.1.map (forceAt (P_family 20) (cofactorStress (P_family 20)) p.1)).sum
           (p.2.2.map (forceAt (P_family 20) (cofactorStress (P_family 20)) p.1)).sum ≠ 0 := by
  have hc := p20_nonParPairs_check
  rw [List.all_eq_true] at hc
  intro p hp hdet0
  have hcz := hc p hp
  simp only [bne_iff_ne, ne_eq] at hcz
  apply hcz
  have hforce_sc : ∀ v e,
      ((forceAt P20_scaled s20Z v e).1 : ℝ) =
        (D20 : ℝ) ^ 4 * (forceAt (P_family 20) (cofactorStress (P_family 20)) v e).1 ∧
      ((forceAt P20_scaled s20Z v e).2 : ℝ) =
        (D20 : ℝ) ^ 4 * (forceAt (P_family 20) (cofactorStress (P_family 20)) v e).2 := fun v e => by
    simp only [forceAt, Int.cast_mul, Int.cast_sub, s20Z_eq_scaled e,
      (P20_scaled_eq _).1, (P20_scaled_eq _).2]
    constructor <;> ring
  have hsum_sc : ∀ (v : V) (l : List E),
      ((l.map (forceAt P20_scaled s20Z v)).sum.1 : ℝ) =
        (D20 : ℝ) ^ 4 * (l.map (forceAt (P_family 20) (cofactorStress (P_family 20)) v)).sum.1 ∧
      ((l.map (forceAt P20_scaled s20Z v)).sum.2 : ℝ) =
        (D20 : ℝ) ^ 4 * (l.map (forceAt (P_family 20) (cofactorStress (P_family 20)) v)).sum.2 := fun v l => by
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Prod.fst_add, Prod.snd_add, Int.cast_add]
      constructor
      · rw [(hforce_sc v x).1, ih.1]; ring
      · rw [(hforce_sc v x).2, ih.2]; ring
  let detZ : ℤ := det2 (p.2.1.map (forceAt P20_scaled s20Z p.1)).sum
                       (p.2.2.map (forceAt P20_scaled s20Z p.1)).sum
  have hdetR : (detZ : ℝ) = (D20 : ℝ) ^ 8 *
      det2 (p.2.1.map (forceAt (P_family 20) (cofactorStress (P_family 20)) p.1)).sum
           (p.2.2.map (forceAt (P_family 20) (cofactorStress (P_family 20)) p.1)).sum := by
    simp only [detZ, det2, Int.cast_sub, Int.cast_mul,
      (hsum_sc p.1 p.2.1).1, (hsum_sc p.1 p.2.1).2,
      (hsum_sc p.1 p.2.2).1, (hsum_sc p.1 p.2.2).2]
    ring
  rw [hdet0, mul_zero] at hdetR
  have hZ0 : detZ = 0 := Int.cast_eq_zero.1 hdetR
  have hforceQ : ∀ v e,
      forceAt p20ZMod (fun e' => s20ModArr.getD e'.1 0) v e =
        (((forceAt P20_scaled s20Z v e).1 : ZMod q), ((forceAt P20_scaled s20Z v e).2 : ZMod q)) := fun v e => by
    simp [forceAt, p20ZMod, s20Z_mod_eq e]
  have hsumQ : ∀ (v : V) (l : List E),
      (l.map (forceAt p20ZMod (fun e' => s20ModArr.getD e'.1 0) v)).sum =
        (((l.map (forceAt P20_scaled s20Z v)).sum.1 : ZMod q),
         ((l.map (forceAt P20_scaled s20Z v)).sum.2 : ZMod q)) := fun v l => by
    induction l with
    | nil => ext <;> simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, hforceQ v x, ih]
      ext <;> simp
  rw [hsumQ p.1 p.2.1, hsumQ p.1 p.2.2]
  have hcast : det2 (((p.2.1.map (forceAt P20_scaled s20Z p.1)).sum.1 : ZMod q),
      ((p.2.1.map (forceAt P20_scaled s20Z p.1)).sum.2 : ZMod q))
      (((p.2.2.map (forceAt P20_scaled s20Z p.1)).sum.1 : ZMod q),
       ((p.2.2.map (forceAt P20_scaled s20Z p.1)).sum.2 : ZMod q)) = (detZ : ZMod q) := by
    simp [detZ, det2]
  rw [hcast, hZ0, Int.cast_zero]

theorem P20_nonParallelizable :
    IsNonParallelizable (P_family 20) (cofactorStress (P_family 20)) :=
  isNonParallelizable_of_nonParPairs
    (cofactorStress_mem_stressSpace (evalF_P_family denom_20_ne_zero))
    P20_nonParPairs_nonzero

/-! ## Section 5: Rational Polynomial Root Finiteness Near `m = 19` -/

/-- Cleared polynomial coordinates `!(x_v(m), y_v(m), z_v(m))` for `P(m)`. -/
noncomputable def polyHomog (v : V) (i : Fin 3) : Polynomial ℝ :=
  if v == 0 then
    ![Polynomial.C 4565757 - Polynomial.C 2127792 * Polynomial.X,
      Polynomial.X * (Polynomial.C 4565757 - Polynomial.C 2127792 * Polynomial.X),
      Polynomial.C 11443 * Polynomial.X ^ 2 - Polynomial.C 331847 * Polynomial.X + Polynomial.C 286681] i
  else
    ![Polynomial.C ((P19_pts v).1 : ℝ), Polynomial.C ((P19_pts v).2 : ℝ), 1] i

noncomputable def denomPoly : Polynomial ℝ :=
  Polynomial.C 11443 * Polynomial.X ^ 2 - Polynomial.C 331847 * Polynomial.X + Polynomial.C 286681

private theorem eval_denomPoly (m : ℝ) : denomPoly.eval m = denom_m m := by
  simp [denomPoly, denom_m]

private theorem eval_polyHomog (v : V) (m : ℝ) (hm : denom_m m ≠ 0) :
    (fun i => (polyHomog v i).eval m) =
      (if v = 0 then denom_m m else 1) • ![(P_family m v).1, (P_family m v).2, 1] := by
  by_cases hv : v = 0
  · subst hv
    ext i; fin_cases i
    · dsimp only [polyHomog, P_family, P_with0_R, t_rat]
      simp only [beq_self_eq_true, ↓reduceIte, Fin.zero_eta, Matrix.cons_val_zero,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Pi.smul_apply, smul_eq_mul]
      rw [mul_div_cancel₀ _ hm]
    · dsimp only [polyHomog, P_family, P_with0_R, t_rat]
      simp only [beq_self_eq_true, ↓reduceIte, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        Pi.smul_apply, smul_eq_mul]
      field_simp [hm]
    · dsimp only [polyHomog]
      simp [denom_m]
  · have hvb : (v == 0) = false := beq_false_of_ne hv
    have hP19 : P19_pts v = P_with0 0 0 v := by fin_cases v <;> simp at hv ⊢ <;> rfl
    ext i; fin_cases i <;>
      simp [polyHomog, hvb, hv, P_family, P_with0_R, hP19]

private def edgeScalePow (e : E) : ℕ :=
  if (edgeFn e).1 == 0 || (edgeFn e).2 == 0 then 1 else 0

private noncomputable def polyLine (e : E) : Fin 3 → Polynomial ℝ :=
  cross3 (polyHomog (edgeFn e).1) (polyHomog (edgeFn e).2)

private theorem eval_polyLine (e : E) (m : ℝ) (hm : denom_m m ≠ 0) :
    (fun i => (polyLine e i).eval m) =
      ((denom_m m) ^ edgeScalePow e) • supportingLine (P_family m) e := by
  have he : (edgeFn e).1 ≠ (edgeFn e).2 := edge_ne e
  have h1 := eval_polyHomog (edgeFn e).1 m hm
  have h2 := eval_polyHomog (edgeFn e).2 m hm
  have hcross : (fun i => (polyLine e i).eval m) =
      cross3 (fun i => (polyHomog (edgeFn e).1 i).eval m)
             (fun i => (polyHomog (edgeFn e).2 i).eval m) := by
    ext i; fin_cases i <;> simp [polyLine, cross3]
  rw [hcross, h1, h2]
  by_cases h01 : (edgeFn e).1 = 0
  · have h02 : (edgeFn e).2 ≠ 0 := h01 ▸ he.symm
    ext i; fin_cases i <;> simp [edgeScalePow, h01, h02, cross3, supportingLine] <;> ring
  · by_cases h02 : (edgeFn e).2 = 0
    · ext i; fin_cases i <;> simp [edgeScalePow, h01, h02, cross3, supportingLine] <;> ring
    · ext i; fin_cases i <;> simp [edgeScalePow, h01, h02, cross3, supportingLine]

private theorem eval_det3_poly (a b c : Fin 3 → Polynomial ℝ) (m : ℝ) :
    (det3 a b c).eval m =
      det3 (fun i => (a i).eval m) (fun i => (b i).eval m) (fun i => (c i).eval m) := by
  simp [det3, Matrix.det_fin_three]

private theorem det3_smul_all (r₁ r₂ r₃ : ℝ) (a b c : Fin 3 → ℝ) :
    det3 (r₁ • a) (r₂ • b) (r₃ • c) = (r₁ * r₂ * r₃) * det3 a b c := by
  simp [det3, Matrix.det_fin_three]
  ring

private noncomputable def polyGP (t : E × E × E) : Polynomial ℝ :=
  det3 (polyLine t.1) (polyLine t.2.1) (polyLine t.2.2)

private theorem eval_polyGP (t : E × E × E) (m : ℝ) (hm : denom_m m ≠ 0) :
    ∃ k : ℕ, (polyGP t).eval m =
      (denom_m m) ^ k * det3 (supportingLine (P_family m) t.1)
        (supportingLine (P_family m) t.2.1) (supportingLine (P_family m) t.2.2) := by
  refine ⟨edgeScalePow t.1 + edgeScalePow t.2.1 + edgeScalePow t.2.2, ?_⟩
  rw [polyGP, eval_det3_poly, eval_polyLine t.1 m hm, eval_polyLine t.2.1 m hm,
    eval_polyLine t.2.2 m hm, det3_smul_all, pow_add, pow_add]

private noncomputable def polyDiff (u v : V) : Polynomial ℝ :=
  (polyHomog u 0 * polyHomog v 2 - polyHomog v 0 * polyHomog u 2) ^ 2 +
  (polyHomog u 1 * polyHomog v 2 - polyHomog v 1 * polyHomog u 2) ^ 2

private theorem eval_polyDiff (u v : V) (m : ℝ) (hm : denom_m m ≠ 0) :
    ∃ k : ℕ, (polyDiff u v).eval m =
      (denom_m m) ^ k * (((P_family m u).1 - (P_family m v).1) ^ 2 +
        ((P_family m u).2 - (P_family m v).2) ^ 2) := by
  have hev : (polyDiff u v).eval m =
      ((polyHomog u 0).eval m * (polyHomog v 2).eval m - (polyHomog v 0).eval m * (polyHomog u 2).eval m) ^ 2 +
      ((polyHomog u 1).eval m * (polyHomog v 2).eval m - (polyHomog v 1).eval m * (polyHomog u 2).eval m) ^ 2 := by
    simp [polyDiff]
  rw [hev, congrFun (eval_polyHomog u m hm) 0, congrFun (eval_polyHomog u m hm) 1,
    congrFun (eval_polyHomog u m hm) 2, congrFun (eval_polyHomog v m hm) 0,
    congrFun (eval_polyHomog v m hm) 1, congrFun (eval_polyHomog v m hm) 2]
  by_cases hu : u = 0 <;> by_cases hv : v = 0
  · refine ⟨4, ?_⟩; simp [hu, hv]
  · refine ⟨2, ?_⟩; simp [hu, hv]; ring
  · refine ⟨2, ?_⟩; simp [hu, hv]; ring
  · refine ⟨0, ?_⟩; simp [hu, hv]

private noncomputable def polyRigEntry (e : E) (c : Fin 20) : Polynomial ℝ :=
  let (i, j) := edgeFn e
  let v : V := ⟨c.1 / 2, by omega⟩
  let coord : Fin 2 := ⟨c.1 % 2, by omega⟩
  let d (a b : V) : Polynomial ℝ :=
    if coord == 0 then polyHomog a 0 * polyHomog b 2 - polyHomog b 0 * polyHomog a 2
    else polyHomog a 1 * polyHomog b 2 - polyHomog b 1 * polyHomog a 2
  if v == i then d i j else if v == j then d j i else 0

private theorem eval_polyRigEntry (e : E) (c : Fin 20) (m : ℝ) (hm : denom_m m ≠ 0) :
    (polyRigEntry e c).eval m =
      (denom_m m) ^ edgeScalePow e * rigidityEntry (P_family m) e c := by
  have he := edge_ne e
  have hd : ∀ (a b : V) (hab : a ≠ b) (coord : Fin 2),
      (if coord == 0 then polyHomog a 0 * polyHomog b 2 - polyHomog b 0 * polyHomog a 2
       else polyHomog a 1 * polyHomog b 2 - polyHomog b 1 * polyHomog a 2).eval m =
        (denom_m m) ^ (if a == 0 || b == 0 then 1 else 0) *
          (if coord == 0 then (P_family m a).1 - (P_family m b).1
           else (P_family m a).2 - (P_family m b).2) := by
    intro a b hab coord
    have ha0 := congrFun (eval_polyHomog a m hm) 0
    have ha1 := congrFun (eval_polyHomog a m hm) 1
    have ha2 := congrFun (eval_polyHomog a m hm) 2
    have hb0 := congrFun (eval_polyHomog b m hm) 0
    have hb1 := congrFun (eval_polyHomog b m hm) 1
    have hb2 := congrFun (eval_polyHomog b m hm) 2
    fin_cases coord
    · change (polyHomog a 0 * polyHomog b 2 - polyHomog b 0 * polyHomog a 2).eval m =
          (denom_m m) ^ (if a == 0 || b == 0 then 1 else 0) * ((P_family m a).1 - (P_family m b).1)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, ha0, ha2, hb0, hb2]
      by_cases ha : a = 0
      · have hb : b ≠ 0 := ha ▸ hab.symm
        simp [ha, hb]; ring
      · by_cases hb : b = 0
        · simp [ha, hb]; ring
        · simp [ha, hb]
    · change (polyHomog a 1 * polyHomog b 2 - polyHomog b 1 * polyHomog a 2).eval m =
          (denom_m m) ^ (if a == 0 || b == 0 then 1 else 0) * ((P_family m a).2 - (P_family m b).2)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, ha1, ha2, hb1, hb2]
      by_cases ha : a = 0
      · have hb : b ≠ 0 := ha ▸ hab.symm
        simp [ha, hb]; ring
      · by_cases hb : b = 0
        · simp [ha, hb]; ring
        · simp [ha, hb]
  dsimp only [polyRigEntry, rigidityEntry, edgeScalePow]
  by_cases h1 : (⟨c.1 / 2, by omega⟩ : V) = (edgeFn e).1
  · have hb1 : ((⟨c.1 / 2, by omega⟩ : V) == (edgeFn e).1) = true := beq_iff_eq.2 h1
    simp only [hb1, ↓reduceIte]
    exact hd (edgeFn e).1 (edgeFn e).2 he ⟨c.1 % 2, by omega⟩
  · have hb1 : ((⟨c.1 / 2, by omega⟩ : V) == (edgeFn e).1) = false := beq_false_of_ne h1
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (⟨c.1 / 2, by omega⟩ : V) = (edgeFn e).2
    · have hb2 : ((⟨c.1 / 2, by omega⟩ : V) == (edgeFn e).2) = true := beq_iff_eq.2 h2
      simp only [hb2, ↓reduceIte]
      have h := hd (edgeFn e).2 (edgeFn e).1 he.symm ⟨c.1 % 2, by omega⟩
      rw [Bool.or_comm] at h
      exact h
    · have hb2 : ((⟨c.1 / 2, by omega⟩ : V) == (edgeFn e).2) = false := beq_false_of_ne h2
      simp only [hb2, Bool.false_eq_true, ↓reduceIte, Polynomial.eval_zero, mul_zero]

private theorem exists_poly_det {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℝ)) :
    ∃ p : Polynomial ℝ, ∀ m : ℝ, p.eval m = (M.map (Polynomial.eval m)).det :=
  ⟨M.det, fun m => by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    exact congrArg Matrix.det (by ext r c; rfl)⟩

private theorem edgeScalePow_sum_le (e : E) : (∑ r : Fin 16, edgeScalePow (e.succAbove r)) ≤ 3 := by
  revert e; decide

private theorem exists_poly_cofactorUnif (e : E) :
    ∃ p : Polynomial ℝ, ∀ m : ℝ, denom_m m ≠ 0 →
      p.eval m = (denom_m m) ^ 3 * cofactorStress (P_family m) e := by
  let M : Matrix (Fin 16) (Fin 16) (Polynomial ℝ) :=
    Matrix.of fun r c => polyRigEntry (e.succAbove r) (jColFn c)
  obtain ⟨q, hq⟩ := exists_poly_det M
  refine ⟨denomPoly ^ (3 - ∑ r : Fin 16, edgeScalePow (e.succAbove r)) *
      ((-1 : Polynomial ℝ) ^ e.1 * q), fun m hm => ?_⟩
  have hmat : M.map (Polynomial.eval m) =
      Matrix.diagonal (fun r : Fin 16 => (denom_m m) ^ edgeScalePow (e.succAbove r)) *
        Matrix.of (cofactorSub (P_family m) e) := by
    ext r c
    simp only [Matrix.map_apply, Matrix.of_apply, M, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single r (fun r' _ hr' => by simp [hr'.symm]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [eval_polyRigEntry (e.succAbove r) (jColFn c) m hm, cofactorSub]
  rw [Polynomial.eval_mul, Polynomial.eval_pow, eval_denomPoly, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one, hq m, hmat,
    Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, cofactorStress]
  have hp : denom_m m ^ (3 - ∑ r : Fin 16, edgeScalePow (e.succAbove r)) *
      denom_m m ^ (∑ r : Fin 16, edgeScalePow (e.succAbove r)) = denom_m m ^ 3 := by
    rw [← pow_add, Nat.sub_add_cancel (edgeScalePow_sum_le e)]
  calc denom_m m ^ (3 - ∑ r : Fin 16, edgeScalePow (e.succAbove r)) *
        ((-1 : ℝ) ^ e.1 * (denom_m m ^ (∑ r : Fin 16, edgeScalePow (e.succAbove r)) *
          (Matrix.of (cofactorSub (P_family m) e)).det)) =
      (denom_m m ^ (3 - ∑ r : Fin 16, edgeScalePow (e.succAbove r)) *
        denom_m m ^ (∑ r : Fin 16, edgeScalePow (e.succAbove r))) *
        ((-1 : ℝ) ^ e.1 * (Matrix.of (cofactorSub (P_family m) e)).det) := by ring
    _ = denom_m m ^ 3 * ((-1 : ℝ) ^ e.1 * (Matrix.of (cofactorSub (P_family m) e)).det) := by rw [hp]

private noncomputable def polyCofactorUnif (e : E) : Polynomial ℝ :=
  (exists_poly_cofactorUnif e).choose

private theorem eval_polyCofactorUnif (e : E) (m : ℝ) (hm : denom_m m ≠ 0) :
    (polyCofactorUnif e).eval m = (denom_m m) ^ 3 * cofactorStress (P_family m) e :=
  (exists_poly_cofactorUnif e).choose_spec m hm

private noncomputable def polyForceUnif (v : V) (e : E) : Polynomial ℝ × Polynomial ℝ :=
  let u := otherEnd v e
  let extra : Polynomial ℝ := if u == 0 || v == 0 then 1 else denomPoly
  let dx := extra * (polyHomog u 0 * polyHomog v 2 - polyHomog v 0 * polyHomog u 2)
  let dy := extra * (polyHomog u 1 * polyHomog v 2 - polyHomog v 1 * polyHomog u 2)
  (polyCofactorUnif e * dx, polyCofactorUnif e * dy)

private theorem eval_polyForceUnif (v : V) (e : E) (m : ℝ) (hm : denom_m m ≠ 0) :
    ((polyForceUnif v e).1.eval m, (polyForceUnif v e).2.eval m) =
      ((denom_m m) ^ 4 * (forceAt (P_family m) (cofactorStress (P_family m)) v e).1,
       (denom_m m) ^ 4 * (forceAt (P_family m) (cofactorStress (P_family m)) v e).2) := by
  let u := otherEnd v e
  have h1 : ((if u == 0 || v == 0 then (1 : Polynomial ℝ) else denomPoly) *
      (polyHomog u 0 * polyHomog v 2 - polyHomog v 0 * polyHomog u 2)).eval m =
      denom_m m * ((P_family m u).1 - (P_family m v).1) := by
    have hu0 := congrFun (eval_polyHomog u m hm) 0
    have hu2 := congrFun (eval_polyHomog u m hm) 2
    have hv0 := congrFun (eval_polyHomog v m hm) 0
    have hv2 := congrFun (eval_polyHomog v m hm) 2
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, hu0, hu2, hv0, hv2]
    by_cases huv0 : u = 0 <;> by_cases hv0' : v = 0
    · simp [huv0, hv0']
    · simp [huv0, hv0']; ring
    · simp [huv0, hv0']; ring
    · simp [huv0, hv0', eval_denomPoly]
  have h2 : ((if u == 0 || v == 0 then (1 : Polynomial ℝ) else denomPoly) *
      (polyHomog u 1 * polyHomog v 2 - polyHomog v 1 * polyHomog u 2)).eval m =
      denom_m m * ((P_family m u).2 - (P_family m v).2) := by
    have hu1 := congrFun (eval_polyHomog u m hm) 1
    have hu2 := congrFun (eval_polyHomog u m hm) 2
    have hv1 := congrFun (eval_polyHomog v m hm) 1
    have hv2 := congrFun (eval_polyHomog v m hm) 2
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, hu1, hu2, hv1, hv2]
    by_cases huv0 : u = 0 <;> by_cases hv0' : v = 0
    · simp [huv0, hv0']
    · simp [huv0, hv0']; ring
    · simp [huv0, hv0']; ring
    · simp [huv0, hv0', eval_denomPoly]
  ext
  · dsimp only [polyForceUnif, forceAt]
    rw [Polynomial.eval_mul, eval_polyCofactorUnif e m hm]
    change denom_m m ^ 3 * cofactorStress (P_family m) e *
        ((if u == 0 || v == 0 then (1 : Polynomial ℝ) else denomPoly) *
          (polyHomog u 0 * polyHomog v 2 - polyHomog v 0 * polyHomog u 2)).eval m = _
    rw [h1]; ring
  · dsimp only [polyForceUnif, forceAt]
    rw [Polynomial.eval_mul, eval_polyCofactorUnif e m hm]
    change denom_m m ^ 3 * cofactorStress (P_family m) e *
        ((if u == 0 || v == 0 then (1 : Polynomial ℝ) else denomPoly) *
          (polyHomog u 1 * polyHomog v 2 - polyHomog v 1 * polyHomog u 2)).eval m = _
    rw [h2]; ring

private theorem eval_polyForceUnif_sum (v : V) (l : List E) (m : ℝ) (hm : denom_m m ≠ 0) :
    (l.map (polyForceUnif v)).sum.1.eval m =
      (denom_m m) ^ 4 * (l.map (forceAt (P_family m) (cofactorStress (P_family m)) v)).sum.1 ∧
    (l.map (polyForceUnif v)).sum.2.eval m =
      (denom_m m) ^ 4 * (l.map (forceAt (P_family m) (cofactorStress (P_family m)) v)).sum.2 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Prod.fst_add, Prod.snd_add, Polynomial.eval_add]
    have hx := eval_polyForceUnif v x m hm
    have hx1 : (polyForceUnif v x).1.eval m =
        (denom_m m) ^ 4 * (forceAt (P_family m) (cofactorStress (P_family m)) v x).1 :=
      congrArg Prod.fst hx
    have hx2 : (polyForceUnif v x).2.eval m =
        (denom_m m) ^ 4 * (forceAt (P_family m) (cofactorStress (P_family m)) v x).2 :=
      congrArg Prod.snd hx
    constructor
    · rw [hx1, ih.1]; ring
    · rw [hx2, ih.2]; ring

private noncomputable def polyDet2Unif (p : V × List E × List E) : Polynomial ℝ :=
  det2 (p.2.1.map (polyForceUnif p.1)).sum (p.2.2.map (polyForceUnif p.1)).sum

private theorem eval_polyDet2Unif (p : V × List E × List E) (m : ℝ) (hm : denom_m m ≠ 0) :
    (polyDet2Unif p).eval m =
      (denom_m m) ^ 8 *
        det2 (p.2.1.map (forceAt (P_family m) (cofactorStress (P_family m)) p.1)).sum
             (p.2.2.map (forceAt (P_family m) (cofactorStress (P_family m)) p.1)).sum := by
  simp only [polyDet2Unif, det2, Polynomial.eval_sub, Polynomial.eval_mul]
  have ha := eval_polyForceUnif_sum p.1 p.2.1 m hm
  have hb := eval_polyForceUnif_sum p.1 p.2.2 m hm
  rw [ha.1, ha.2, hb.1, hb.2]
  ring

private theorem exists_eps_avoiding_polys (S : Finset (Polynomial ℝ)) (hS : ∀ p ∈ S, p ≠ 0) :
    ∃ ε > 0, ∀ m : ℝ, m ∈ Set.Ioo (19 - ε) (19 + ε) \ {19} → ∀ p ∈ S, p.eval m ≠ 0 := by
  classical
  let badRoots : Finset ℝ := (S.biUnion fun p => p.roots.toFinset).erase 19
  have hpos_dist : ∀ x ∈ badRoots, 0 < |x - 19| := fun x hx =>
    abs_pos.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hx))
  obtain ⟨ε, hε, hε_min⟩ : ∃ ε > 0, ∀ m : ℝ, |m - 19| < ε → m ≠ 19 → m ∉ badRoots := by
    by_cases hbe : badRoots.Nonempty
    · obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image badRoots (fun x => |x - 19|) hbe
      refine ⟨|x0 - 19|, hpos_dist x0 hx0, fun m hm _ hmb => ?_⟩
      exact absurd (hmin m hmb) (not_le_of_gt hm)
    · rw [Finset.not_nonempty_iff_eq_empty] at hbe
      exact ⟨1, zero_lt_one, fun m _ _ hmb => by rw [hbe] at hmb; simp at hmb⟩
  refine ⟨ε, hε, fun m ⟨hm_int, hm19⟩ p hp hev => ?_⟩
  have hm_abs : |m - 19| < ε := abs_sub_lt_iff.2 ⟨by linarith [hm_int.2], by linarith [hm_int.1]⟩
  apply hε_min m hm_abs hm19
  rw [Finset.mem_erase, Finset.mem_biUnion]
  refine ⟨hm19, p, hp, Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hS p hp)).2 hev)⟩

/-- **Main Neighborhood Lemma**: There exists `ε > 0` such that every `m ∈ (19 - ε, 19 + ε) \ {19}`
    produces a valid placement `P(m)` that is in general position, has pairwise distinct vertices,
    and admits `cofactorStress (P(m))` as a full-support, non-parallelizable self-stress. -/
theorem exists_eps_P_family_good :
    ∃ ε > 0, ∀ m : ℝ, m ∈ Set.Ioo (19 - ε) (19 + ε) \ {19} →
      denom_m m ≠ 0 ∧
      InGeneralPosition (P_family m) ∧
      HasDistinctVertices (P_family m) ∧
      (∀ e : E, cofactorStress (P_family m) e ≠ 0) ∧
      IsNonParallelizable (P_family m) (cofactorStress (P_family m)) := by
  classical
  let gpPolys : Finset (Polynomial ℝ) :=
    (Finset.univ : Finset E).biUnion fun e₁ =>
      (nonStarTriplesFrom e₁).toFinset.image fun p => polyGP (e₁, p.1, p.2)
  let diffPolys : Finset (Polynomial ℝ) :=
    (Finset.univ : Finset V).biUnion fun u =>
      ((Finset.univ : Finset V).filter fun v => u.1 < v.1).image fun v => polyDiff u v
  let cofPolys : Finset (Polynomial ℝ) := (Finset.univ : Finset E).image polyCofactorUnif
  let parPolys : Finset (Polynomial ℝ) := nonParPairs.toFinset.image polyDet2Unif
  let allPolys : Finset (Polynomial ℝ) :=
    {denomPoly} ∪ (gpPolys ∪ (diffPolys ∪ (cofPolys ∪ parPolys)))
  have hall_nz : ∀ p ∈ allPolys, p ≠ 0 := by
    intro p hp h0
    simp only [allPolys, Finset.mem_union, Finset.mem_singleton] at hp
    rcases hp with rfl | hgp | hdiff | hcof | hpar
    · have := congr_arg (Polynomial.eval 19) h0
      rw [eval_denomPoly] at this; exact denom_19_ne_zero (by simpa using this)
    · simp only [gpPolys, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        List.mem_toFinset] at hgp
      rcases hgp with ⟨e₁, ⟨e₂, e₃⟩, hmem, rfl⟩
      have ht : (e₁, e₂, e₃) ∈ nonStarTriples :=
        (mem_nonStarTriples_iff e₁ e₂ e₃).2 ((mem_nonStarTriplesFrom_iff e₁ e₂ e₃).1 hmem)
      have := congr_arg (Polynomial.eval 19) h0
      rcases eval_polyGP (e₁, e₂, e₃) 19 denom_19_ne_zero with ⟨k, hk⟩
      rw [this, Polynomial.eval_zero, eq_comm, mul_eq_zero] at hk
      rcases hk with hdm | hd
      · exact denom_19_ne_zero (eq_zero_of_pow_eq_zero hdm)
      · exact P19_nonStarTriples_nonzero (e₁, e₂, e₃) ht hd
    · simp only [diffPolys, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_filter] at hdiff
      rcases hdiff with ⟨u, v, huv, rfl⟩
      have := congr_arg (Polynomial.eval 19) h0
      rcases eval_polyDiff u v 19 denom_19_ne_zero with ⟨k, hk⟩
      rw [this, Polynomial.eval_zero, eq_comm, mul_eq_zero] at hk
      rcases hk with hdm | hd
      · exact denom_19_ne_zero (eq_zero_of_pow_eq_zero hdm)
      · have hne : u ≠ v := fun h => by rw [h] at huv; exact Nat.lt_irrefl _ huv
        have hpne : P_family 19 u ≠ P_family 19 v := fun h => hne (P19_distinct h)
        apply hpne; ext
        · have hsq : ((P_family 19 u).1 - (P_family 19 v).1) ^ 2 = 0 := by
            have hn1 : 0 ≤ ((P_family 19 u).1 - (P_family 19 v).1) ^ 2 := sq_nonneg _
            have hn2 : 0 ≤ ((P_family 19 u).2 - (P_family 19 v).2) ^ 2 := sq_nonneg _
            linarith
          linarith [sq_eq_zero_iff.1 hsq]
        · have hsq : ((P_family 19 u).2 - (P_family 19 v).2) ^ 2 = 0 := by
            have hn1 : 0 ≤ ((P_family 19 u).1 - (P_family 19 v).1) ^ 2 := sq_nonneg _
            have hn2 : 0 ≤ ((P_family 19 u).2 - (P_family 19 v).2) ^ 2 := sq_nonneg _
            linarith
          linarith [sq_eq_zero_iff.1 hsq]
    · simp only [cofPolys, Finset.mem_image, Finset.mem_univ, true_and] at hcof
      rcases hcof with ⟨e, rfl⟩
      have := congr_arg (Polynomial.eval 20) h0
      have hk := eval_polyCofactorUnif e 20 denom_20_ne_zero
      rw [this, Polynomial.eval_zero, eq_comm, mul_eq_zero] at hk
      rcases hk with hdm | hc
      · exact denom_20_ne_zero (eq_zero_of_pow_eq_zero hdm)
      · exact P20_cofactor_ne_zero e hc
    · simp only [parPolys, Finset.mem_image, List.mem_toFinset] at hpar
      rcases hpar with ⟨q', hq', rfl⟩
      have := congr_arg (Polynomial.eval 20) h0
      have hk := eval_polyDet2Unif q' 20 denom_20_ne_zero
      rw [this, Polynomial.eval_zero, eq_comm, mul_eq_zero] at hk
      rcases hk with hdm | hd
      · exact denom_20_ne_zero (eq_zero_of_pow_eq_zero hdm)
      · exact P20_nonParPairs_nonzero q' hq' hd
  obtain ⟨ε, hε, hm_eval_all⟩ := exists_eps_avoiding_polys allPolys hall_nz
  refine ⟨ε, hε, fun m hm => ?_⟩
  have hm_eval : ∀ p ∈ allPolys, p.eval m ≠ 0 := hm_eval_all m hm
  have hden : denom_m m ≠ 0 := by
    have := hm_eval denomPoly (by simp [allPolys])
    rwa [eval_denomPoly] at this
  have hgp : InGeneralPosition (P_family m) := by
    refine inGeneralPosition_of_nonStarTriples fun t ht hdet0 => ?_
    rcases t with ⟨e₁, e₂, e₃⟩
    have hfrom : (e₂, e₃) ∈ nonStarTriplesFrom e₁ :=
      (mem_nonStarTriplesFrom_iff e₁ e₂ e₃).2 ((mem_nonStarTriples_iff e₁ e₂ e₃).1 ht)
    have hmem : polyGP (e₁, e₂, e₃) ∈ allPolys := by
      simp only [allPolys, Finset.mem_union]
      right; left
      simp only [gpPolys, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        List.mem_toFinset]
      exact ⟨e₁, (e₂, e₃), hfrom, rfl⟩
    rcases eval_polyGP (e₁, e₂, e₃) m hden with ⟨_, hk⟩
    rw [hdet0, mul_zero] at hk
    exact hm_eval (polyGP (e₁, e₂, e₃)) hmem hk
  have hdist : HasDistinctVertices (P_family m) := by
    intro u v huv
    by_contra hne
    have hlt : u.1 < v.1 ∨ v.1 < u.1 := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    have hpair : ∀ a b : V, a.1 < b.1 → P_family m a = P_family m b → False := fun a b hab heq => by
      have hmem : polyDiff a b ∈ allPolys := by
        simp only [allPolys, Finset.mem_union]
        right; right; left
        simp only [diffPolys, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_filter]
        exact ⟨a, b, hab, rfl⟩
      rcases eval_polyDiff a b m hden with ⟨_, hk⟩
      have hz : ((P_family m a).1 - (P_family m b).1) ^ 2 +
          ((P_family m a).2 - (P_family m b).2) ^ 2 = 0 := by simp [heq]
      rw [hz, mul_zero] at hk
      exact hm_eval (polyDiff a b) hmem hk
    rcases hlt with huv' | hvu'
    · exact hpair u v huv' huv
    · exact hpair v u hvu' huv.symm
  have hcof : ∀ e : E, cofactorStress (P_family m) e ≠ 0 := fun e hc0 => by
    have hmem : polyCofactorUnif e ∈ allPolys := by
      simp only [allPolys, Finset.mem_union]
      right; right; right; left
      exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
    have hk := eval_polyCofactorUnif e m hden
    rw [hc0, mul_zero] at hk
    exact hm_eval (polyCofactorUnif e) hmem hk
  have hnp : IsNonParallelizable (P_family m) (cofactorStress (P_family m)) := by
    refine isNonParallelizable_of_nonParPairs (cofactorStress_mem_stressSpace (evalF_P_family hden)) ?_
    intro q' hq' hdet0
    have hmem : polyDet2Unif q' ∈ allPolys := by
      simp only [allPolys, Finset.mem_union]
      right; right; right; right
      exact Finset.mem_image_of_mem _ (List.mem_toFinset.2 hq')
    have hk := eval_polyDet2Unif q' m hden
    rw [hdet0, mul_zero] at hk
    exact hm_eval (polyDet2Unif q') hmem hk
  exact ⟨hden, hgp, hdist, hcof, hnp⟩

/-! ## Section 6: Theorem 1.1(3) — Refutation of Karpenkov's `[4, Conjecture 8.6]` -/

/-- Helper: an injective cyclic 9-tuple of edges in `G` whose consecutive edges share a vertex
    and whose induced degrees are `0` or `2` forms a simple cycle. -/
private theorem isSimpleCycle_of_fin9 (es : Fin 9 → E)
    (hdeg : ∀ v : V,
      ((Finset.univ.image es).filter fun e => (edgeFn e).1 = v ∨ (edgeFn e).2 = v).card = 0 ∨
      ((Finset.univ.image es).filter fun e => (edgeFn e).1 = v ∨ (edgeFn e).2 = v).card = 2)
    (hstep : ∀ k : Fin 9,
      (edgeFn (es k)).1 = (edgeFn (es (k + 1))).1 ∨
      (edgeFn (es k)).1 = (edgeFn (es (k + 1))).2 ∨
      (edgeFn (es k)).2 = (edgeFn (es (k + 1))).1 ∨
      (edgeFn (es k)).2 = (edgeFn (es (k + 1))).2) :
    IsSimpleCycle (Finset.univ.image es) := by
  refine ⟨⟨es 0, Finset.mem_image_of_mem es (Finset.mem_univ 0)⟩, hdeg, ?_⟩
  intro C₁ C₂ hCeq hC₁ hC₂
  obtain ⟨e₁, he₁⟩ := hC₁
  obtain ⟨e₂, he₂⟩ := hC₂
  have he₁C : e₁ ∈ Finset.univ.image es := by rw [hCeq]; exact Finset.mem_union_left _ he₁
  have he₂C : e₂ ∈ Finset.univ.image es := by rw [hCeq]; exact Finset.mem_union_right _ he₂
  obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.1 he₁C
  obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.1 he₂C
  let walk : ℕ → Fin 9 := fun i => ⟨(k₁.1 + i) % 9, Nat.mod_lt _ (by decide)⟩
  have hwalk_zero : walk 0 = k₁ := by
    apply Fin.ext; dsimp [walk]; exact Nat.mod_eq_of_lt k₁.isLt
  have hwalk_succ : ∀ i : ℕ, walk (i + 1) = walk i + 1 := by
    intro i; apply Fin.ext; simp [walk, Fin.val_add]; omega
  have hwalk_end : walk (k₂ - k₁).1 = k₂ := by
    apply Fin.ext; simp [walk, Fin.val_sub]; omega
  by_cases h12 : es k₁ ∈ C₂
  · exact ⟨es k₁, hk₁.symm ▸ he₁, es k₁, h12, Or.inl rfl⟩
  · have hind : ∀ n : ℕ,
        (∀ i : ℕ, i ≤ n → es (walk i) ∉ C₂) ∨
        ∃ k : Fin 9, es k ∈ C₁ ∧ es (k + 1) ∈ C₂ := by
      intro n
      induction n with
      | zero =>
        left; intro i hi
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        subst hi0; rwa [hwalk_zero]
      | succ n ih =>
        rcases ih with hall | hex
        · by_cases hnext : es (walk (n + 1)) ∈ C₂
          · right
            have hprev_notC₂ : es (walk n) ∉ C₂ := hall n le_rfl
            have hprev_C : es (walk n) ∈ C₁ ∪ C₂ := by
              rw [← hCeq]; exact Finset.mem_image_of_mem es (Finset.mem_univ _)
            have hprev_C₁ : es (walk n) ∈ C₁ :=
              (Finset.mem_union.1 hprev_C).resolve_right hprev_notC₂
            refine ⟨walk n, hprev_C₁, ?_⟩
            rwa [← hwalk_succ n]
          · left
            intro i hi
            rcases Nat.eq_or_lt_of_le hi with rfl | hlt
            · exact hnext
            · exact hall i (Nat.lt_succ_iff.1 hlt)
        · exact Or.inr hex
    have hfin := hind (k₂ - k₁).1
    have hnotleft : ¬ (∀ i : ℕ, i ≤ (k₂ - k₁).1 → es (walk i) ∉ C₂) := by
      intro hall
      have hmem := hall (k₂ - k₁).1 le_rfl
      rw [hwalk_end] at hmem
      exact hmem (hk₂.symm ▸ he₂)
    obtain ⟨k, hkC₁, hkC₂⟩ := hfin.resolve_left hnotleft
    exact ⟨es k, hkC₁, es (k + 1), hkC₂, hstep k⟩

private def cycle9No6Arr : Fin 9 → E := ![0, 14, 16, 12, 4, 3, 2, 10, 7]
private def cycle9No2Arr : Fin 9 → E := ![0, 14, 16, 12, 4, 3, 11, 6, 7]
private def cycle9No4Arr : Fin 9 → E := ![0, 14, 16, 12, 5, 11, 2, 10, 7]

private theorem cycle9No6_simple : IsSimpleCycle (Finset.univ.image cycle9No6Arr) :=
  isSimpleCycle_of_fin9 cycle9No6Arr (by decide) (by decide)

private theorem cycle9No2_simple : IsSimpleCycle (Finset.univ.image cycle9No2Arr) :=
  isSimpleCycle_of_fin9 cycle9No2Arr (by decide) (by decide)

private theorem cycle9No4_simple : IsSimpleCycle (Finset.univ.image cycle9No4Arr) :=
  isSimpleCycle_of_fin9 cycle9No4Arr (by decide) (by decide)

private theorem dot3_lift1_supportingLine_zero {P : Placement ℝ} {e : E} {v : V}
    (hv : (edgeFn e).1 = v ∨ (edgeFn e).2 = v) :
    dot3 (lift1 P v) (supportingLine P e) = 0 := by
  rcases hv with h | h <;> (simp [dot3, lift1, supportingLine, cross3, h]; ring)

private theorem det3_eq_zero_of_dot3_lift1 {P : Placement ℝ} {v : V}
    {l₁ l₂ l₃ : Fin 3 → ℝ}
    (h1 : dot3 (lift1 P v) l₁ = 0)
    (h2 : dot3 (lift1 P v) l₂ = 0)
    (h3 : dot3 (lift1 P v) l₃ = 0) :
    det3 l₁ l₂ l₃ = 0 := by
  have hl1 : l₁ 2 = -((P v).1 * l₁ 0 + (P v).2 * l₁ 1) := by
    simp [dot3, lift1] at h1; linarith
  have hl2 : l₂ 2 = -((P v).1 * l₂ 0 + (P v).2 * l₂ 1) := by
    simp [dot3, lift1] at h2; linarith
  have hl3 : l₃ 2 = -((P v).1 * l₃ 0 + (P v).2 * l₃ 1) := by
    simp [dot3, lift1] at h3; linarith
  rw [det3_eq_dot_cross]
  simp [dot3, cross3, hl1, hl2, hl3]
  ring

private theorem ne_of_mem_cycleVerts {P : Placement ℝ} (hGP : InGeneralPosition P)
    {C : Finset E} (hC : IsSimpleCycle C) (hcard : (cycleVerts C).card ≤ 9)
    {u v : V} (hu : u ∈ cycleVerts C) (hv : v ∈ cycleVerts C) (huv : u ≠ v) :
    P u ≠ P v := by
  intro hP
  have hLGP := hGP C hC hcard
  let Eu := C.filter fun e => (edgeFn e).1 = u ∨ (edgeFn e).2 = u
  let Ev := C.filter fun e => (edgeFn e).1 = v ∨ (edgeFn e).2 = v
  have hEu_ne : Eu.Nonempty := by
    obtain ⟨e, heC, heu⟩ := (Finset.mem_filter.1 hu).2
    exact ⟨e, Finset.mem_filter.2 ⟨heC, heu⟩⟩
  have hEv_ne : Ev.Nonempty := by
    obtain ⟨e, heC, hev⟩ := (Finset.mem_filter.1 hv).2
    exact ⟨e, Finset.mem_filter.2 ⟨heC, hev⟩⟩
  have hEu2 : Eu.card = 2 :=
    (hC.2.1 u).resolve_left (Finset.card_ne_zero.2 hEu_ne)
  have hEv2 : Ev.card = 2 :=
    (hC.2.1 v).resolve_left (Finset.card_ne_zero.2 hEv_ne)
  by_cases hshared : ∃ e, e ∈ Eu ∧ e ∈ Ev
  · obtain ⟨e, heu, hev⟩ := hshared
    have heC : e ∈ C := (Finset.mem_filter.1 heu).1
    have h1 := (Finset.mem_filter.1 heu).2
    have h2 := (Finset.mem_filter.1 hev).2
    have hPe : P (edgeFn e).1 = P (edgeFn e).2 := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.symm.trans h2) huv
      · rw [h1, h2, hP]
      · rw [h1, h2, hP]
      · exact absurd (h1.symm.trans h2) huv
    have hzero : supportingLine P e = 0 := by
      unfold supportingLine
      rw [hPe]
      exact cross3_self _
    exact hLGP.1 e heC hzero
  · push Not at hshared
    obtain ⟨e₁, e₂, he₁₂, hEu_eq⟩ := Finset.card_eq_two.1 hEu2
    obtain ⟨e₃, he₃v⟩ := hEv_ne
    have he₁u : e₁ ∈ Eu := hEu_eq ▸ Finset.mem_insert_self e₁ {e₂}
    have he₂u : e₂ ∈ Eu := hEu_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
    have he₁₃ : e₁ ≠ e₃ := fun h => hshared e₁ he₁u (h ▸ he₃v)
    have he₂₃ : e₂ ≠ e₃ := fun h => hshared e₂ he₂u (h ▸ he₃v)
    have hd1 : dot3 (lift1 P u) (supportingLine P e₁) = 0 :=
      dot3_lift1_supportingLine_zero (Finset.mem_filter.1 he₁u).2
    have hd2 : dot3 (lift1 P u) (supportingLine P e₂) = 0 :=
      dot3_lift1_supportingLine_zero (Finset.mem_filter.1 he₂u).2
    have hd3 : dot3 (lift1 P u) (supportingLine P e₃) = 0 := by
      have hl : lift1 P u = lift1 P v := by simp [lift1, hP]
      rw [hl]
      exact dot3_lift1_supportingLine_zero (Finset.mem_filter.1 he₃v).2
    exact hLGP.2.2 e₁ (Finset.mem_filter.1 he₁u).1 e₂ (Finset.mem_filter.1 he₂u).1
      e₃ (Finset.mem_filter.1 he₃v).1 he₁₂ he₁₃ he₂₃
      (det3_eq_zero_of_dot3_lift1 hd1 hd2 hd3)

/-- For Karpenkov's 10-vertex graph `G`, general position `[4, Def. 3.14]` automatically
    implies pairwise distinctness of all 10 vertices (covered by three simple 9-cycles). -/
theorem hasDistinctVertices_of_inGeneralPosition {P : Placement ℝ}
    (hGP : InGeneralPosition P) : HasDistinctVertices P := by
  intro u v hP
  by_contra huv
  by_cases h6 : u ≠ 6 ∧ v ≠ 6
  · have hmem : ∀ w : V, w ≠ 6 → w ∈ cycleVerts (Finset.univ.image cycle9No6Arr) := by decide
    exact ne_of_mem_cycleVerts hGP cycle9No6_simple (by decide) (hmem u h6.1) (hmem v h6.2) huv hP
  · by_cases h2 : u ≠ 2 ∧ v ≠ 2
    · have hmem : ∀ w : V, w ≠ 2 → w ∈ cycleVerts (Finset.univ.image cycle9No2Arr) := by decide
      exact ne_of_mem_cycleVerts hGP cycle9No2_simple (by decide) (hmem u h2.1) (hmem v h2.2) huv hP
    · have h4_aux : ∀ a b : V, a ≠ b → ¬(a ≠ 6 ∧ b ≠ 6) → ¬(a ≠ 2 ∧ b ≠ 2) → a ≠ 4 ∧ b ≠ 4 := by
        decide
      have h4 : u ≠ 4 ∧ v ≠ 4 := h4_aux u v huv h6 h2
      have hmem : ∀ w : V, w ≠ 4 → w ∈ cycleVerts (Finset.univ.image cycle9No4Arr) := by decide
      exact ne_of_mem_cycleVerts hGP cycle9No4_simple (by decide) (hmem u h4.1) (hmem v h4.2) huv hP

/-- General-position locus `[4, Def. 3.14]` (Preprint 2, Def. 2.15–2.17).
    By `hasDistinctVertices_of_inGeneralPosition`, every `P ∈ GPLocus` has pairwise distinct vertices. -/
def GPLocus : Set (Placement ℝ) :=
  {P : Placement ℝ | InGeneralPosition P}

theorem GPLocus_subset_hasDistinctVertices {P : Placement ℝ} (hP : P ∈ GPLocus) :
    HasDistinctVertices P :=
  hasDistinctVertices_of_inGeneralPosition hP

/-- Locus of placements in `GPLocus` admitting a non-parallelizable self-stress (`[4, Def. 3.8]`). -/
def NonParGPLocus : Set (Placement ℝ) :=
  {P : Placement ℝ | P ∈ GPLocus ∧ ∃ s ∈ StressSpace P, IsNonParallelizable P s}

theorem continuousAt_P_family_19 : ContinuousAt P_family 19 := by
  have ht_cont : ContinuousAt t_rat 19 := by
    have hnum : ContinuousAt (fun m : ℝ => 4565757 - 2127792 * m) 19 := by fun_prop
    have hden : ContinuousAt denom_m 19 := by unfold denom_m; fun_prop
    exact hnum.div hden denom_19_ne_zero
  rw [continuousAt_pi]
  intro v
  by_cases hv : v = 0
  · subst hv
    have heq : (fun m => P_family m 0) = fun m => (t_rat m, m * t_rat m) := by
      ext m <;> simp [P_family, P_with0_R]
    rw [heq]
    exact ht_cont.prodMk (continuousAt_id.mul ht_cont)
  · have hvb : (v == 0) = false := beq_false_of_ne hv
    have heq : (fun m => P_family m v) = fun _ => (((P_with0 0 0 v).1 : ℝ), ((P_with0 0 0 v).2 : ℝ)) := by
      ext m <;> simp [P_family, P_with0_R, hvb]
    rw [heq]; exact continuousAt_const

/-- **Theorem 1.1(3)**:
    1. `NonParGPLocus` is NOT closed relative to `GPLocus` (nor relative to `GPLocus ∩ {evalF = 0}`).
    2. Refutation of `[4, Conjecture 8.6]` (Preprint 2 Conjecture 1): NO strong geometric system
       (finite or arbitrary/infinite) and NO finite union of such systems can cut out
       `NonParGPLocus` inside `GPLocus`. -/
theorem theorem_1_1_part3 :
    (¬ ∃ K : Set (Placement ℝ), IsClosed K ∧ K ∩ GPLocus = NonParGPLocus) ∧
    (¬ ∃ K : Set (Placement ℝ), IsClosed K ∧ K ∩ (GPLocus ∩ {P | evalF P = 0}) = NonParGPLocus) ∧
    (¬ ∃ S : StrongSystem, solutionSet S ∩ GPLocus = NonParGPLocus) ∧
    (∀ {ι : Type*} [Finite ι], ¬ ∃ F : ι → StrongSystem,
      (⋃ i, solutionSet (F i)) ∩ GPLocus = NonParGPLocus) ∧
    (¬ ∃ S : Set StrongEq, solutionSetOf S ∩ GPLocus = NonParGPLocus) ∧
    (∀ {ι : Type*} [Finite ι], ¬ ∃ F : ι → Set StrongEq,
      (⋃ i, solutionSetOf (F i)) ∩ GPLocus = NonParGPLocus) := by
  obtain ⟨ε, hε, hgood⟩ := exists_eps_P_family_good
  have hlimit_in_closed : ∀ K : Set (Placement ℝ), IsClosed K → NonParGPLocus ⊆ K →
      P_family 19 ∈ K := by
    intro K hK hsub
    have hm_seq : ∀ n : ℕ, 19 + ε / ((n : ℝ) + 2) ∈ Set.Ioo (19 - ε) (19 + ε) \ {19} := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hd : 0 < ε / ((n : ℝ) + 2) := div_pos hε hpos
      have hlt : ε / ((n : ℝ) + 2) < ε := div_lt_self hε (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      simp only [Set.mem_singleton_iff]
      linarith
    have hseqK : ∀ n : ℕ, P_family (19 + ε / ((n : ℝ) + 2)) ∈ K := fun n => by
      have hg := hgood _ (hm_seq n)
      exact hsub ⟨hg.2.1, cofactorStress _,
        cofactorStress_mem_stressSpace (evalF_P_family hg.1), hg.2.2.2.2⟩
    have htend : Filter.Tendsto (fun n : ℕ => 19 + ε / ((n : ℝ) + 2)) Filter.atTop (nhds 19) := by
      have h0 : Filter.Tendsto (fun n : ℕ => ε / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa using (tendsto_const_nhds (x := (19 : ℝ))).add h0
    have hPtend : Filter.Tendsto (fun n : ℕ => P_family (19 + ε / ((n : ℝ) + 2)))
        Filter.atTop (nhds (P_family 19)) :=
      continuousAt_P_family_19.tendsto.comp htend
    exact hK.mem_of_tendsto hPtend (Filter.Eventually.of_forall hseqK)
  have hnot1 : ¬ ∃ K : Set (Placement ℝ), IsClosed K ∧ K ∩ GPLocus = NonParGPLocus := by
    rintro ⟨K, hK, hEq⟩
    have hsub : NonParGPLocus ⊆ K := fun P hP => by rw [← hEq] at hP; exact hP.1
    have h19K : P_family 19 ∈ K := hlimit_in_closed K hK hsub
    have h19GP : P_family 19 ∈ GPLocus := P19_inGeneralPosition
    have h19NP : P_family 19 ∈ NonParGPLocus := by rw [← hEq]; exact ⟨h19K, h19GP⟩
    exact P19_no_nonParallelizable h19NP.2
  have hnot2 : ¬ ∃ K : Set (Placement ℝ),
      IsClosed K ∧ K ∩ (GPLocus ∩ {P | evalF P = 0}) = NonParGPLocus := by
    rintro ⟨K, hK, hEq⟩
    have hsub : NonParGPLocus ⊆ K := fun P hP => by rw [← hEq] at hP; exact hP.1
    have h19K : P_family 19 ∈ K := hlimit_in_closed K hK hsub
    have h19GP : P_family 19 ∈ GPLocus := P19_inGeneralPosition
    have h19F : evalF (P_family 19) = 0 := evalF_P_family denom_19_ne_zero
    have h19NP : P_family 19 ∈ NonParGPLocus := by rw [← hEq]; exact ⟨h19K, h19GP, h19F⟩
    exact P19_no_nonParallelizable h19NP.2
  refine ⟨hnot1, hnot2, ?_, ?_, ?_, ?_⟩
  · rintro ⟨S, hEq⟩
    exact hnot1 ⟨solutionSet S, isClosed_solutionSet S, hEq⟩
  · intro ι _
    rintro ⟨F', hEq⟩
    exact hnot1 ⟨⋃ i, solutionSet (F' i), isClosed_iUnion_solutionSet F', hEq⟩
  · rintro ⟨S, hEq⟩
    exact hnot1 ⟨solutionSetOf S, isClosed_solutionSetOf S, hEq⟩
  · intro ι _
    rintro ⟨F', hEq⟩
    exact hnot1 ⟨⋃ i, solutionSetOf (F' i), isClosed_iUnion_solutionSetOf F', hEq⟩

/-! ## Section 7: Remarks 3.1 and 3.2 -/

/-- Any polynomial in the coordinates of `P : Placement ℝ` is smooth (`Differentiable ℝ`). -/
theorem differentiable_eval_mvPoly (p : MvPolynomial (Fin 10 × Fin 2) ℝ) :
    Differentiable ℝ (fun P : Placement ℝ => MvPolynomial.eval (coordVec P) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const a
  | add f g hf hg =>
    simp only [MvPolynomial.eval_add]
    exact hf.fun_add hg
  | mul_X f vc hf =>
    have hX : Differentiable ℝ (fun P : Placement ℝ => coordVec P vc) := by
      rcases vc with ⟨v, c⟩
      fin_cases c <;> (dsimp only [coordVec]; fun_prop)
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact hf.fun_mul hX

theorem differentiable_evalF : Differentiable ℝ (fun P : Placement ℝ => evalF P) := by
  have heq : (fun P : Placement ℝ => evalF P) =
      fun P => MvPolynomial.eval (coordVec P) (MvPolynomial.map (Int.castRingHom ℝ) F_poly) := by
    ext P; rw [evalF, MvPolynomial.eval_map, MvPolynomial.aeval_def]; rfl
  rw [heq]
  exact differentiable_eval_mvPoly _

/-- **Remark 3.1**: The pure condition hypersurface `{evalF = 0}` is smooth at `P(19)` (`fderiv ≠ 0`). -/
theorem remark_3_1 : fderiv ℝ (fun P : Placement ℝ => evalF P) (P_family 19) ≠ 0 := by
  let γ : ℝ → Placement ℝ := fun x => P_with0_R x 361
  let dx : Placement ℝ := fun v => if v = 0 then (1, 0) else (0, 0)
  have hγ19 : γ 19 = P_family 19 := by
    dsimp only [γ, P_family]; rw [t_rat_19]; norm_num
  have hγ_deriv : HasDerivAt γ dx 19 := by
    rw [hasDerivAt_pi]
    intro v
    by_cases hv : v = 0
    · subst hv
      have h0 : (fun x => γ x 0) = fun x => (x, 361) := by ext x <;> simp [γ, P_with0_R]
      rw [h0]
      simpa [dx] using (hasDerivAt_id' (19 : ℝ)).prodMk (hasDerivAt_const (19 : ℝ) (361 : ℝ))
    · have hvb : (v == 0) = false := beq_false_of_ne hv
      have hc : (fun x => γ x v) = fun _ => (((P_with0 0 0 v).1 : ℝ), ((P_with0 0 0 v).2 : ℝ)) := by
        ext x <;> simp [γ, P_with0_R, hvb]
      rw [hc]
      have hdx : dx v = (0 : ℝ × ℝ) := by simp [dx, hv]
      rw [hdx]
      exact hasDerivAt_const (19 : ℝ) (((P_with0 0 0 v).1 : ℝ), ((P_with0 0 0 v).2 : ℝ))
  have hcomp_eq : (fun x => evalF (γ x)) = fun x => (mu_val : ℝ) * f_quad x 361 := by
    ext x
    have h13 : (γ x 3).1 - (γ x 1).1 = 1 := by dsimp [γ, P_with0_R, P_with0]; norm_num
    have hD := eval_D_eq_mul_evalF (γ x)
    rw [← pinnedMat_eq_pinnedMatrixAt_1_3, h13, one_mul] at hD
    rw [← hD]; exact eval_D_P_with0 x 361
  have hderiv_val : HasDerivAt (fun x => (mu_val : ℝ) * f_quad x 361)
      ((mu_val : ℝ) * (2 * 286681 * 19 - 331847 * 361 - 4565757)) 19 := by
    have hpoly : (fun x : ℝ => (mu_val : ℝ) * f_quad x 361) =
        fun x => (mu_val : ℝ) * 286681 * x ^ 2 +
          (-(mu_val : ℝ) * 331847 * 361 - (mu_val : ℝ) * 4565757) * x +
          ((mu_val : ℝ) * 11443 * 361 ^ 2 + (mu_val : ℝ) * 2127792 * 361) := by
      ext x; simp [f_quad]; ring
    rw [hpoly]
    have hx := hasDerivAt_id' (19 : ℝ)
    have hsq : HasDerivAt (fun x : ℝ => (mu_val : ℝ) * 286681 * x ^ 2)
        ((mu_val : ℝ) * 286681 * (2 * (19 : ℝ) ^ (2 - 1))) 19 :=
      (hasDerivAt_pow 2 (19 : ℝ)).const_mul ((mu_val : ℝ) * 286681)
    have hlin : HasDerivAt (fun x : ℝ => (-(mu_val : ℝ) * 331847 * 361 - (mu_val : ℝ) * 4565757) * x)
        ((-(mu_val : ℝ) * 331847 * 361 - (mu_val : ℝ) * 4565757) * 1) 19 :=
      hx.const_mul (-(mu_val : ℝ) * 331847 * 361 - (mu_val : ℝ) * 4565757)
    have hsum := (hsq.fun_add hlin).add_const ((mu_val : ℝ) * 11443 * 361 ^ 2 + (mu_val : ℝ) * 2127792 * 361)
    convert hsum using 1
    ring
  rw [← hcomp_eq] at hderiv_val
  have hf := differentiable_evalF (P_family 19) |>.hasFDerivAt
  rw [← hγ19] at hf
  have hchain := hf.comp_hasDerivAt 19 hγ_deriv
  have heq_d := hchain.unique hderiv_val
  intro hf0
  rw [hγ19, hf0] at heq_d
  change (0 : ℝ) = _ at heq_d
  norm_num [mu_val] at heq_d

theorem hasDerivAt_t_rat_19 : HasDerivAt t_rat (1361515 / 629163) 19 := by
  have hnum : HasDerivAt (fun m : ℝ => 4565757 - 2127792 * m) (-2127792) 19 := by
    have h1 := ((hasDerivAt_id' (19 : ℝ)).const_mul (2127792 : ℝ)).const_sub 4565757
    convert h1 using 1; ring
  have hden : HasDerivAt denom_m (22886 * 19 - 331847) 19 := by
    have h1 : HasDerivAt (fun m : ℝ => 11443 * m ^ 2 - 331847 * m + 286681)
        (11443 * (2 * (19 : ℝ) ^ (2 - 1)) - 331847 * 1) 19 :=
      (((hasDerivAt_pow 2 (19 : ℝ)).const_mul 11443).fun_sub
        ((hasDerivAt_id' (19 : ℝ)).const_mul 331847)).add_const 286681
    have hden_eq : denom_m = fun m : ℝ => 11443 * m ^ 2 - 331847 * m + 286681 := rfl
    rw [hden_eq]
    convert h1 using 1; ring
  have hdiv := hnum.fun_div hden denom_19_ne_zero
  have ht_eq : t_rat = fun m : ℝ => (4565757 - 2127792 * m) / denom_m m := rfl
  rw [ht_eq]
  convert hdiv using 1
  norm_num [denom_m]

theorem hasDerivAt_y_rat_19 : HasDerivAt (fun m => m * t_rat m) (37822882 / 629163) 19 := by
  have hm := (hasDerivAt_id' (19 : ℝ)).fun_mul hasDerivAt_t_rat_19
  convert hm using 1
  rw [t_rat_19]
  norm_num

def r19_deriv : Fin 17 → ℚ :=
  ![0, -3454061 / 8808282, 24178427 / 50333040, -5919197 / 20133216,
    5919197 / 55366344, 1125877 / 6291630, -1125877 / 13841586, -1147643 / 40266432,
    4241111 / 644262912, 5919197 / 31458150, -3454061 / 35233128, -1125877 / 10695771,
    -36043 / 279628, 11039 / 279628, 8113 / 11871, -9044 / 11871, 133 / 1319]

private def Rp19_Q (e : E) (c : Fin 20) : ℚ :=
  let (i, j) := edgeFn e
  let v : V := ⟨c.1 / 2, by omega⟩
  let coord : Fin 2 := ⟨c.1 % 2, by omega⟩
  let d : ℚ := if coord == 0 then 1361515 / 629163 else 37822882 / 629163
  if i == 0 then
    if v == 0 then d else if v == j then -d else 0
  else if j == 0 then
    if v == 0 then d else if v == i then -d else 0
  else 0

private def r19_Q (e : E) : ℚ := (s19_vec.getD e.1 0 : ℚ) / (-2094400 : ℚ)

private def r19_deriv_lcm : ℤ := 21083503795200

private def r19_deriv_num : Array ℤ :=
  #[0, -8267640409600, 10127859501760, -6198583098400, 2254030217600,
    3772858862080, -1714935846400, -600905874800, 138790357475, 3967093182976,
    -2066910102400, -2219328742400, -2717584531200, 832322937600,
    14409103385600, -16062607052800, 2125933286400]

private def Rp19_Z (e : E) (c : Fin 20) : ℤ :=
  let (i, j) := edgeFn e
  let v : V := ⟨c.1 / 2, by omega⟩
  let coord : Fin 2 := ⟨c.1 % 2, by omega⟩
  let d : ℤ := if coord == 0 then 1361515 else 37822882
  if i == 0 then
    if v == 0 then d else if v == j then -d else 0
  else if j == 0 then
    if v == 0 then d else if v == i then -d else 0
  else 0

private theorem r19_deriv_eq_all (c : Fin 20) :
    ∑ e : E, (((rigidityEntry P19_pts e c : ℤ) : ℚ) * r19_deriv e + Rp19_Q e c * r19_Q e) = 0 := by
  have hchkZ : (List.finRange 20).all (fun c' =>
      dotF 17 (fun e => rigidityEntry P19_pts e c') (fun e => r19_deriv_num.getD e.1 0) +
      dotF 17 (fun e => Rp19_Z e c') (fun e => -16 * s19_vec.getD e.1 0) == 0) = true := by
    decide
  have hcZ := List.all_eq_true.1 hchkZ c (List.mem_finRange c)
  rw [beq_iff_eq, dotF_eq_sum, dotF_eq_sum, ← Finset.sum_add_distrib] at hcZ
  have hderiv_sc : ∀ e : E, (r19_deriv_num.getD e.1 0 : ℚ) = (r19_deriv_lcm : ℚ) * r19_deriv e := fun e => by
    fin_cases e <;> norm_num [r19_deriv_num, r19_deriv_lcm, r19_deriv]
  have hRp_sc : ∀ e : E, (Rp19_Z e c : ℚ) * (-16 * (s19_vec.getD e.1 0 : ℚ)) =
      (r19_deriv_lcm : ℚ) * (Rp19_Q e c * r19_Q e) := fun e => by
    have h1 : (Rp19_Z e c : ℚ) = 629163 * Rp19_Q e c := by
      dsimp only [Rp19_Z, Rp19_Q]
      split_ifs <;> norm_num
    rw [h1, r19_Q, r19_deriv_lcm]
    ring
  have hQ : (r19_deriv_lcm : ℚ) *
      ∑ e : E, (((rigidityEntry P19_pts e c : ℤ) : ℚ) * r19_deriv e + Rp19_Q e c * r19_Q e) = 0 := by
    have hcast := congr_arg (Int.cast : ℤ → ℚ) hcZ
    push_cast at hcast
    rw [Finset.mul_sum]
    rw [← hcast]
    refine Finset.sum_congr rfl fun e _ => ?_
    calc (r19_deriv_lcm : ℚ) * (((rigidityEntry P19_pts e c : ℤ) : ℚ) * r19_deriv e + Rp19_Q e c * r19_Q e)
        = ((rigidityEntry P19_pts e c : ℤ) : ℚ) * ((r19_deriv_lcm : ℚ) * r19_deriv e) +
            (r19_deriv_lcm : ℚ) * (Rp19_Q e c * r19_Q e) := by ring
      _ = ((rigidityEntry P19_pts e c : ℤ) : ℚ) * (r19_deriv_num.getD e.1 0 : ℚ) +
            (Rp19_Z e c : ℚ) * (-16 * (s19_vec.getD e.1 0 : ℚ)) := by rw [← hderiv_sc e, ← hRp_sc e]
  exact (mul_eq_zero.1 hQ).resolve_left (by norm_num [r19_deriv_lcm])

private theorem differentiableAt_P_family_19 (v : V) :
    DifferentiableAt ℝ (fun m => P_family m v) 19 := by
  by_cases hv : v = 0
  · subst hv
    have heq : (fun m => P_family m 0) = fun m => (t_rat m, m * t_rat m) := by
      ext m <;> simp [P_family, P_with0_R]
    rw [heq]
    exact hasDerivAt_t_rat_19.differentiableAt.prodMk hasDerivAt_y_rat_19.differentiableAt
  · have hvb : (v == 0) = false := beq_false_of_ne hv
    have heq : (fun m => P_family m v) = fun _ => (((P_with0 0 0 v).1 : ℝ), ((P_with0 0 0 v).2 : ℝ)) := by
      ext m <;> simp [P_family, P_with0_R, hvb]
    rw [heq]; exact differentiableAt_const _

private theorem hasDerivAt_rigidityEntry_19 (e : E) (c : Fin 20) :
    HasDerivAt (fun m => rigidityEntry (P_family m) e c) (Rp19_Q e c : ℝ) 19 := by
  have hx0 : HasDerivAt (fun m => (P_family m 0).1) (1361515 / 629163) 19 := by
    simpa [P_family, P_with0_R] using hasDerivAt_t_rat_19
  have hy0 : HasDerivAt (fun m => (P_family m 0).2) (37822882 / 629163) 19 := by
    simpa [P_family, P_with0_R] using hasDerivAt_y_rat_19
  have hconst : ∀ (v : V), v ≠ 0 →
      HasDerivAt (fun m => (P_family m v).1) 0 19 ∧ HasDerivAt (fun m => (P_family m v).2) 0 19 := by
    intro v hne
    have hvb : (v == 0) = false := beq_false_of_ne hne
    have h1 : (fun m => (P_family m v).1) = fun _ => ((P_with0 0 0 v).1 : ℝ) := by
      ext m; simp [P_family, P_with0_R, hvb]
    have h2 : (fun m => (P_family m v).2) = fun _ => ((P_with0 0 0 v).2 : ℝ) := by
      ext m; simp [P_family, P_with0_R, hvb]
    rw [h1, h2]; exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  have hpt : ∀ (v : V) (coord : Fin 2),
      HasDerivAt (fun m => if coord == 0 then (P_family m v).1 else (P_family m v).2)
        (if v = 0 then (if coord == 0 then 1361515 / 629163 else 37822882 / 629163) else 0) 19 := by
    intro v coord
    fin_cases coord
    · by_cases hv : v = 0
      · subst hv; simpa using hx0
      · simpa [hv] using (hconst v hv).1
    · by_cases hv : v = 0
      · subst hv; simpa using hy0
      · simpa [hv] using (hconst v hv).2
  have hdiff : ∀ (a b : V) (coord : Fin 2),
      HasDerivAt (fun m => if coord == 0 then (P_family m a).1 - (P_family m b).1
                           else (P_family m a).2 - (P_family m b).2)
        ((if a = 0 then (if coord == 0 then 1361515 / 629163 else 37822882 / 629163) else 0) -
         (if b = 0 then (if coord == 0 then 1361515 / 629163 else 37822882 / 629163) else 0)) 19 := by
    intro a b coord
    have heq : (fun m => if coord == 0 then (P_family m a).1 - (P_family m b).1
                         else (P_family m a).2 - (P_family m b).2) =
        fun m => (if coord == 0 then (P_family m a).1 else (P_family m a).2) -
                 (if coord == 0 then (P_family m b).1 else (P_family m b).2) := by
      ext m; split_ifs <;> rfl
    rw [heq]
    exact (hpt a coord).fun_sub (hpt b coord)
  have hene : (edgeFn e).1 ≠ (edgeFn e).2 := edge_ne e
  let v : V := ⟨c.1 / 2, by omega⟩
  let coord : Fin 2 := ⟨c.1 % 2, by omega⟩
  change HasDerivAt (fun m =>
      if v == (edgeFn e).1 then
        (if coord == 0 then (P_family m (edgeFn e).1).1 - (P_family m (edgeFn e).2).1
         else (P_family m (edgeFn e).1).2 - (P_family m (edgeFn e).2).2)
      else if v == (edgeFn e).2 then
        (if coord == 0 then (P_family m (edgeFn e).2).1 - (P_family m (edgeFn e).1).1
         else (P_family m (edgeFn e).2).2 - (P_family m (edgeFn e).1).2)
      else 0) (Rp19_Q e c : ℝ) 19
  have hRp : (Rp19_Q e c : ℝ) =
      if v = (edgeFn e).1 then
        (if (edgeFn e).1 = 0 then (if coord == 0 then 1361515 / 629163 else 37822882 / 629163) else 0) -
        (if (edgeFn e).2 = 0 then (if coord == 0 then 1361515 / 629163 else 37822882 / 629163) else 0)
      else if v = (edgeFn e).2 then
        (if (edgeFn e).2 = 0 then (if coord == 0 then 1361515 / 629163 else 37822882 / 629163) else 0) -
        (if (edgeFn e).1 = 0 then (if coord == 0 then 1361515 / 629163 else 37822882 / 629163) else 0)
      else 0 := by
    dsimp only [Rp19_Q]
    change ((if (edgeFn e).1 == 0 then
        if v == 0 then (if coord == 0 then 1361515 / 629163 else 37822882 / 629163 : ℚ)
        else if v == (edgeFn e).2 then -(if coord == 0 then 1361515 / 629163 else 37822882 / 629163 : ℚ) else 0
      else if (edgeFn e).2 == 0 then
        if v == 0 then (if coord == 0 then 1361515 / 629163 else 37822882 / 629163 : ℚ)
        else if v == (edgeFn e).1 then -(if coord == 0 then 1361515 / 629163 else 37822882 / 629163 : ℚ) else 0
      else 0 : ℚ) : ℝ) = _
    by_cases h1 : (edgeFn e).1 = 0
    · have h2 : (edgeFn e).2 ≠ 0 := h1 ▸ hene.symm
      by_cases hv1 : v = (edgeFn e).1
      · simp [h1, h2, hv1]; split_ifs <;> norm_num
      · by_cases hv2 : v = (edgeFn e).2
        · simp [h1, h2, hv2]; split_ifs <;> norm_num
        · have hv0 : v ≠ 0 := h1 ▸ hv1
          simp [h1, hv2, hv0]
    · by_cases h2 : (edgeFn e).2 = 0
      · by_cases hv1 : v = (edgeFn e).1
        · simp [h1, h2, hv1]; split_ifs <;> norm_num
        · by_cases hv2 : v = (edgeFn e).2
          · simp [h1, h2, hv2]; split_ifs with _ h1' h2'
            · exact absurd h1'.symm h1
            · norm_num
            · exact absurd h2'.symm h1
            · norm_num
          · have hv0 : v ≠ 0 := h2 ▸ hv2
            simp [h1, h2, hv1, hv0]
      · simp [h1, h2]
  rw [hRp]
  by_cases hv1 : v = (edgeFn e).1
  · have hb1 : (v == (edgeFn e).1) = true := beq_iff_eq.2 hv1
    simp only [hb1, ↓reduceIte]
    simp only [hv1, ↓reduceIte]
    exact hdiff (edgeFn e).1 (edgeFn e).2 coord
  · have hb1 : (v == (edgeFn e).1) = false := beq_false_of_ne hv1
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    simp only [hv1, ↓reduceIte]
    by_cases hv2 : v = (edgeFn e).2
    · have hb2 : (v == (edgeFn e).2) = true := beq_iff_eq.2 hv2
      simp only [hb2, ↓reduceIte]
      simp only [hv2, ↓reduceIte]
      exact hdiff (edgeFn e).2 (edgeFn e).1 coord
    · have hb2 : (v == (edgeFn e).2) = false := beq_false_of_ne hv2
      simp only [hb2, Bool.false_eq_true, ↓reduceIte]
      simp only [hv2, ↓reduceIte]
      exact hasDerivAt_const 19 0

private theorem differentiable_eval_poly (p : Polynomial ℝ) :
    Differentiable ℝ (fun m : ℝ => p.eval m) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.eval_add]
    exact hf.fun_add hg
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    fun_prop

private theorem differentiableAt_cofactorStress_19 (e : E) :
    DifferentiableAt ℝ (fun m => cofactorStress (P_family m) e) 19 := by
  have hden_ev : ∀ᶠ m in nhds (19 : ℝ), denom_m m ≠ 0 := by
    have hcont : ContinuousAt denom_m 19 := by unfold denom_m; fun_prop
    exact hcont.eventually_ne denom_19_ne_zero
  have hev_eq : (fun m => cofactorStress (P_family m) e) =ᶠ[nhds (19 : ℝ)]
      fun m => (polyCofactorUnif e).eval m / (denom_m m) ^ 3 := by
    refine hden_ev.mono fun m hm => ?_
    have h1 := eval_polyCofactorUnif e m hm
    have hm3 : (denom_m m) ^ 3 ≠ 0 := pow_ne_zero 3 hm
    field_simp [hm3]
    linarith
  have hpoly : DifferentiableAt ℝ (fun m : ℝ => (polyCofactorUnif e).eval m / (denom_m m) ^ 3) 19 := by
    have h1 : DifferentiableAt ℝ (fun m : ℝ => (polyCofactorUnif e).eval m) 19 :=
      (differentiable_eval_poly (polyCofactorUnif e)).differentiableAt
    have h2 : DifferentiableAt ℝ (fun m : ℝ => (denom_m m) ^ 3) 19 := by
      unfold denom_m; fun_prop
    exact h1.div h2 (pow_ne_zero 3 denom_19_ne_zero)
  exact hpoly.congr_of_eventuallyEq hev_eq

/-- Normalized cofactor ratio `r_e(m) = s_e(P(m)) / s_0(P(m))`. -/
noncomputable def normalizedCofStress (m : ℝ) (e : E) : ℝ :=
  cofactorStress (P_family m) e / cofactorStress (P_family m) 0

/-- **Remark 3.2**:
    1. At `m = 19`, `d/dm (y₀ - x₀²) = -13914688 / 629163`.
    2. For `e ∈ {12, 13, 14, 15, 16}` (`58, 78, 19, 39, 89`), `r_e(19) = 0` and
       `r'_e(19) = (-36043/279628, 11039/279628, 8113/11871, -9044/11871, 133/1319)`. -/
theorem remark_3_2 :
    HasDerivAt (fun m => (P_family m 0).2 - (P_family m 0).1 ^ 2) (-13914688 / 629163) 19 ∧
    (∀ e : E, 12 ≤ e.1 → normalizedCofStress 19 e = 0) ∧
    (∀ e : E, HasDerivAt (fun m => normalizedCofStress m e) (r19_deriv e : ℝ) 19) ∧
    deriv (fun m => normalizedCofStress m 12) 19 = -36043 / 279628 ∧
    deriv (fun m => normalizedCofStress m 13) 19 = 11039 / 279628 ∧
    deriv (fun m => normalizedCofStress m 14) 19 = 8113 / 11871 ∧
    deriv (fun m => normalizedCofStress m 15) 19 = -9044 / 11871 ∧
    deriv (fun m => normalizedCofStress m 16) 19 = 133 / 1319 := by
  have hpar : HasDerivAt (fun m => (P_family m 0).2 - (P_family m 0).1 ^ 2)
      (-13914688 / 629163) 19 := by
    have heq : (fun m => (P_family m 0).2 - (P_family m 0).1 ^ 2) =
        fun m => m * t_rat m - (t_rat m) ^ 2 := by
      ext m; simp [P_family, P_with0_R]
    rw [heq]
    have hsq := hasDerivAt_t_rat_19.pow 2
    have hsub := hasDerivAt_y_rat_19.fun_sub hsq
    convert hsub using 1
    rw [t_rat_19]
    norm_num
  have hr_vanish : ∀ e : E, 12 ≤ e.1 → normalizedCofStress 19 e = 0 := fun e he => by
    have hmem : cofactorStress (P_family 19) ∈ StressSpace (P_family 19) :=
      cofactorStress_mem_stressSpace (evalF_P_family denom_19_ne_zero)
    have h0 := P19_stress_vanishes_last5 hmem he
    simp [normalizedCofStress, h0]
  have hr_diff : ∀ e : E, DifferentiableAt ℝ (fun m => normalizedCofStress m e) 19 := fun e =>
    (differentiableAt_cofactorStress_19 e).div (differentiableAt_cofactorStress_19 0) P19_cof0_ne_zero
  have hr19_val : ∀ e : E, normalizedCofStress 19 e = (r19_Q e : ℝ) := by
    have hmem := cofactorStress_mem_stressSpace (evalF_P_family denom_19_ne_zero)
    have htr : (rigidityMatrix (P_family 19))ᵀ.rank = 16 := by rw [Matrix.rank_transpose, P19_rank16]
    have hdim := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (rigidityMatrix (P_family 19))ᵀ)
    have htr' : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (rigidityMatrix (P_family 19))ᵀ)) = 16 := htr
    have hfin : Module.finrank ℝ (E → ℝ) = 17 := Module.finrank_fin_fun ℝ
    have hker1 : Module.finrank ℝ (StressSpace (P_family 19)) = 1 := by
      change Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (rigidityMatrix (P_family 19))ᵀ)) = 1; omega
    have hs19_ne : s19_R ≠ 0 := fun h => by
      have : s19_R 0 = 0 := congrFun h 0; norm_num [s19_R, s19_vec] at this
    have hsp : Submodule.span ℝ {s19_R} = StressSpace (P_family 19) := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.2 (Set.singleton_subset_iff.2 s19_mem_stressSpace)) ?_
      rw [finrank_span_singleton hs19_ne, hker1]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hsp ▸ hmem)
    intro e
    have hce : cofactorStress (P_family 19) e = c * s19_R e := by rw [← hc]; simp [smul_eq_mul]
    have hc0 : cofactorStress (P_family 19) 0 = c * s19_R 0 := by rw [← hc]; simp [smul_eq_mul]
    have hcnz : c ≠ 0 := fun h => P19_cof0_ne_zero (by rw [hc0, h, zero_mul])
    simp only [normalizedCofStress, hce, hc0, r19_Q, s19_R]
    rw [mul_div_mul_left _ _ hcnz]
    push_cast
    norm_num [s19_vec]
  have hden_ev : ∀ᶠ m in nhds (19 : ℝ), denom_m m ≠ 0 := by
    have hcont : ContinuousAt denom_m 19 := by unfold denom_m; fun_prop
    exact hcont.eventually_ne denom_19_ne_zero
  have hcof0_ev : ∀ᶠ m in nhds (19 : ℝ), cofactorStress (P_family m) 0 ≠ 0 :=
    (differentiableAt_cofactorStress_19 0).continuousAt.eventually_ne P19_cof0_ne_zero
  have heq_0_prod : ∀ c : Fin 20,
      (fun m => ∑ e : E, rigidityEntry (P_family m) e c * normalizedCofStress m e) =ᶠ[nhds (19 : ℝ)]
      fun _ => (0 : ℝ) := by
    intro c
    refine (hden_ev.and hcof0_ev).mono fun m ⟨hdm, hc0m⟩ => ?_
    have hmem := cofactorStress_mem_stressSpace (evalF_P_family hdm)
    have hcol : ((rigidityMatrix (P_family m))ᵀ *ᵥ cofactorStress (P_family m)) c = 0 :=
      congrFun hmem c
    rw [Matrix.mulVec, dotProduct] at hcol
    calc ∑ e : E, rigidityEntry (P_family m) e c * normalizedCofStress m e =
          ∑ e : E, (rigidityEntry (P_family m) e c * cofactorStress (P_family m) e) *
            (cofactorStress (P_family m) 0)⁻¹ :=
          Finset.sum_congr rfl fun e _ => by
            simp only [normalizedCofStress, div_eq_mul_inv, mul_assoc]
      _ = (∑ e : E, rigidityEntry (P_family m) e c * cofactorStress (P_family m) e) /
            cofactorStress (P_family m) 0 := by
          rw [← Finset.sum_mul, ← div_eq_mul_inv]
      _ = 0 := by
          have hs : ∑ e : E, (rigidityMatrix (P_family m))ᵀ c e * cofactorStress (P_family m) e = 0 := hcol
          have hseq : ∑ e : E, rigidityEntry (P_family m) e c * cofactorStress (P_family m) e = 0 := by
            simpa [rigidityMatrix] using hs
          rw [hseq, zero_div]
  have hderiv_sys : ∀ c : Fin 20,
      ∑ e : E, (((rigidityEntry P19_pts e c : ℤ) : ℝ) * deriv (fun m => normalizedCofStress m e) 19 +
        (Rp19_Q e c : ℝ) * (r19_Q e : ℝ)) = 0 := by
    intro c
    have hsum_deriv : HasDerivAt
        (fun m => ∑ e : E, rigidityEntry (P_family m) e c * normalizedCofStress m e)
        (∑ e : E, ((Rp19_Q e c : ℝ) * normalizedCofStress 19 e +
          rigidityEntry (P_family 19) e c * deriv (fun m => normalizedCofStress m e) 19)) 19 := by
      refine HasDerivAt.fun_sum fun e _ => ?_
      have hR := hasDerivAt_rigidityEntry_19 e c
      have hr := (hr_diff e).hasDerivAt
      simpa [add_comm] using hR.fun_mul hr
    have hzero_deriv : HasDerivAt
        (fun m => ∑ e : E, rigidityEntry (P_family m) e c * normalizedCofStress m e) 0 19 :=
      (hasDerivAt_const (19 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (heq_0_prod c)
    have huniq := hsum_deriv.unique hzero_deriv
    rw [← huniq]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hRE : rigidityEntry (P_family 19) e c = ((rigidityEntry P19_pts e c : ℤ) : ℝ) := by
      rw [P_family_19]; simp [rigidityEntry]
    rw [hr19_val e, hRE]
    ring
  have h0_eq : deriv (fun m => normalizedCofStress m 0) 19 = (r19_deriv 0 : ℝ) := by
    have heq1 : (fun m => normalizedCofStress m 0) =ᶠ[nhds (19 : ℝ)] fun _ => (1 : ℝ) :=
      hcof0_ev.mono fun m hm => div_self hm
    have hd1 : HasDerivAt (fun m => normalizedCofStress m 0) 0 19 :=
      (hasDerivAt_const (19 : ℝ) (1 : ℝ)).congr_of_eventuallyEq heq1
    rw [hd1.deriv]
    norm_num [r19_deriv]
  have hdelta_eq : ∀ e : E, deriv (fun m => normalizedCofStress m e) 19 = (r19_deriv e : ℝ) := by
    let δ : Fin 16 → ℝ := fun r =>
      deriv (fun m => normalizedCofStress m r.succ) 19 - (r19_deriv r.succ : ℝ)
    let M0 : Matrix (Fin 16) (Fin 16) ℝ := Matrix.of (cofactorSub (P_family 19) 0)
    have hM0_unit : IsUnit M0.det := isUnit_iff_ne_zero.2 (by
      have hc := P19_cof0_ne_zero; simpa [cofactorStress, M0] using hc)
    have hM0_mul : M0ᵀ *ᵥ δ = 0 := by
      ext col
      have hcol_R : ∑ e : E, (((rigidityEntry P19_pts e (jColFn col) : ℤ) : ℝ) *
          (deriv (fun m => normalizedCofStress m e) 19 - (r19_deriv e : ℝ))) = 0 := by
        have hs1 := hderiv_sys (jColFn col)
        have hs2Q := congr_arg (Rat.cast : ℚ → ℝ) (r19_deriv_eq_all (jColFn col))
        push_cast at hs2Q
        have hdiff_sum : ∑ e : E, (((rigidityEntry P19_pts e (jColFn col) : ℤ) : ℝ) *
            (deriv (fun m => normalizedCofStress m e) 19 - (r19_deriv e : ℝ))) =
          (∑ e : E, (((rigidityEntry P19_pts e (jColFn col) : ℤ) : ℝ) *
              deriv (fun m => normalizedCofStress m e) 19 +
            (Rp19_Q e (jColFn col) : ℝ) * (r19_Q e : ℝ))) -
          (∑ e : E, (((rigidityEntry P19_pts e (jColFn col) : ℤ) : ℝ) * (r19_deriv e : ℝ) +
            (Rp19_Q e (jColFn col) : ℝ) * (r19_Q e : ℝ))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun e _ => by ring
        linarith
      rw [Fin.sum_univ_succ] at hcol_R
      have h0_term : ((rigidityEntry P19_pts 0 (jColFn col) : ℤ) : ℝ) *
          (deriv (fun m => normalizedCofStress m 0) 19 - (r19_deriv 0 : ℝ)) = 0 := by
        rw [h0_eq, sub_self, mul_zero]
      rw [h0_term, zero_add] at hcol_R
      rw [Matrix.mulVec, dotProduct]
      convert hcol_R using 1
      refine Finset.sum_congr rfl fun r _ => ?_
      have hRE : M0 r col = ((rigidityEntry P19_pts r.succ (jColFn col) : ℤ) : ℝ) := by
        dsimp [M0, cofactorSub]
        rw [P_family_19]
        simp [rigidityEntry]
      rw [Matrix.transpose_apply, hRE]
    have hδ0 : δ = 0 := by
      have hunitT : M0ᵀ.det ≠ 0 := by simpa using hM0_unit.ne_zero
      exact Matrix.eq_zero_of_mulVec_eq_zero hunitT hM0_mul
    intro e
    rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨r, rfl⟩
    · exact h0_eq
    · exact sub_eq_zero.1 (congrFun hδ0 r)
  have hhas : ∀ e : E, HasDerivAt (fun m => normalizedCofStress m e) (r19_deriv e : ℝ) 19 := fun e => by
    rw [← hdelta_eq e]; exact (hr_diff e).hasDerivAt
  refine ⟨hpar, hr_vanish, hhas, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [(hhas _).deriv]; norm_num [r19_deriv]

end Karpenkov.Counterexample


