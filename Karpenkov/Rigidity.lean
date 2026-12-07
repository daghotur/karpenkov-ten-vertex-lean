import Karpenkov.Graph
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Rigidity Matrix, Tie-Down Identity, Pure Condition `F`, and Projective Covariance

Formalizes Section 2 of Preprint 1:
- Rigidity matrix `R(P)` (`17 × 20`), one-row deletions `R_{-e}(P)`, stress space `W(P) = ker R(P)ᵀ`.
- Rank preservation when deleting pinned columns `(x_a, y_a, y_b)` for `x_b ≠ x_a` (or `x_b` for `y_b ≠ y_a`).
- $20 \times 20$ block tie-down identity `D_{a,b} = ± (x_b - x_a) * F`.
- Exact polynomial factorization `D_poly = (X (3,0) - X (1,0)) * F_poly` in `MvPolynomial (Fin 10 × Fin 2) ℤ`.
- Global equivalence `F(P) = 0 ↔ ∃ s ≠ 0, s ∈ W(P)` for ALL placements in `(ℝ²)^10` (including coincident).
- Multidegree bound `deg_{p_v} F_poly ≤ deg(v) - 1` proved via `adjugate_mul` without external citations.
- Multihomogenization `Fh_poly : MvPolynomial (Fin 10 × Fin 3) ℤ`, projective isomorphism of stress spaces,
  and $GL_3$-covariance `Fh(T · p̂) = (det T)^8 * Fh(p̂)`.
-/

namespace Karpenkov.Rigidity

open Karpenkov.Graph Karpenkov.MatrixCert
open Matrix MvPolynomial

abbrev Placement (R : Type*) := Fin 10 → R × R

/-- Rigidity matrix `R(P) : Matrix (Fin 17) (Fin 20) R`. -/
def rigidityMatrix {R : Type*} [CommRing R] (P : Placement R) : Matrix E (Fin 20) R :=
  Matrix.of (fun e c => rigidityEntry P e c)

/-- Rigidity matrix with row `e` deleted. -/
def rigidityMatrixDel {R : Type*} [CommRing R] (P : Placement R) (e : E) :
    Matrix (Fin 16) (Fin 20) R :=
  fun r c => rigidityMatrix P (e.succAbove r) c

/-- Column index of `(v, coord)` in `Fin 20`. -/
def colOf (v : V) (c : Fin 2) : Fin 20 := ⟨2 * v.1 + c.1, by omega⟩

/-- Stress space `W(P) = ker R(P)ᵀ` over any field `K`. -/
def StressSpaceK {K : Type*} [Field K] (P : Placement K) : Submodule K (E → K) :=
  LinearMap.ker (Matrix.mulVecLin (rigidityMatrix P)ᵀ)

noncomputable abbrev StressSpace (P : Placement ℝ) : Submodule ℝ (E → ℝ) :=
  StressSpaceK P

/-- Equivalence with Eq. (2.1): `∑_{j : ij ∈ E(G)} s_{ij} (p_j - p_i) = 0` at every vertex `i`. -/
theorem mem_stressSpaceK_iff {K : Type*} [Field K] (P : Placement K) (s : E → K) :
    s ∈ StressSpaceK P ↔
      ∀ v : V,
        (∑ e : E,
          if (edgeOf e).1 = v then s e * ((P (edgeOf e).2).1 - (P v).1)
          else if (edgeOf e).2 = v then s e * ((P (edgeOf e).1).1 - (P v).1)
          else 0) = 0 ∧
        (∑ e : E,
          if (edgeOf e).1 = v then s e * ((P (edgeOf e).2).2 - (P v).2)
          else if (edgeOf e).2 = v then s e * ((P (edgeOf e).1).2 - (P v).2)
          else 0) = 0 := by
  have hcol0 : ∀ v : V, ((rigidityMatrix P)ᵀ *ᵥ s) (colOf v 0) =
      - ∑ e : E,
          if (edgeOf e).1 = v then s e * ((P (edgeOf e).2).1 - (P v).1)
          else if (edgeOf e).2 = v then s e * ((P (edgeOf e).1).1 - (P v).1)
          else 0 := by
    intro v
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rigidityMatrix, Matrix.of_apply,
      rigidityEntry, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hv : (⟨(colOf v 0).1 / 2, by omega⟩ : V) = v := by ext; simp [colOf]
    have hc : (⟨(colOf v 0).1 % 2, by omega⟩ : Fin 2) = 0 := by ext; simp [colOf]
    simp only [hv, hc, beq_self_eq_true, ↓reduceIte, edgeOf]
    rcases eq_or_ne (edgeFn e).1 v with h1 | h1 <;> rcases eq_or_ne (edgeFn e).2 v with h2 | h2
    · exact absurd (h1.trans h2.symm) (edge_ne e)
    · simp [h1]; ring
    · have hne : v ≠ (edgeFn e).1 := h1.symm
      simp [h1, hne, h2]; ring
    · simp [h1, h2, h1.symm, h2.symm]
  have hcol1 : ∀ v : V, ((rigidityMatrix P)ᵀ *ᵥ s) (colOf v 1) =
      - ∑ e : E,
          if (edgeOf e).1 = v then s e * ((P (edgeOf e).2).2 - (P v).2)
          else if (edgeOf e).2 = v then s e * ((P (edgeOf e).1).2 - (P v).2)
          else 0 := by
    intro v
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rigidityMatrix, Matrix.of_apply,
      rigidityEntry, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hv : (⟨(colOf v 1).1 / 2, by omega⟩ : V) = v := by ext; simp [colOf]; omega
    have hc : (⟨(colOf v 1).1 % 2, by omega⟩ : Fin 2) = 1 := by ext; simp [colOf]
    simp only [hv, hc, edgeOf]
    have h10 : ((1 : Fin 2) == 0) = false := by decide
    simp only [h10, Bool.false_eq_true, ↓reduceIte]
    rcases eq_or_ne (edgeFn e).1 v with h1 | h1 <;> rcases eq_or_ne (edgeFn e).2 v with h2 | h2
    · exact absurd (h1.trans h2.symm) (edge_ne e)
    · simp [h1]; ring
    · have hne : v ≠ (edgeFn e).1 := h1.symm
      simp [h1, hne, h2]; ring
    · simp [h1, h2, h1.symm, h2.symm]
  simp only [StressSpaceK, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h v
    have h0 := congr_fun h (colOf v 0)
    have h1 := congr_fun h (colOf v 1)
    simp only [Pi.zero_apply, hcol0, neg_eq_zero] at h0
    simp only [Pi.zero_apply, hcol1, neg_eq_zero] at h1
    exact ⟨h0, h1⟩
  · intro h
    ext col
    let v : V := ⟨col.1 / 2, by omega⟩
    let coord : Fin 2 := ⟨col.1 % 2, by omega⟩
    have hcol : col = colOf v coord := by
      ext; simp [colOf, v, coord]; omega
    rw [hcol]
    rcases (by omega : coord.1 = 0 ∨ coord.1 = 1) with hcval | hcval
    · have hc : coord = 0 := Fin.ext hcval
      simp only [Pi.zero_apply, hc, hcol0, neg_eq_zero]
      exact (h v).1
    · have hc : coord = 1 := Fin.ext hcval
      simp only [Pi.zero_apply, hc, hcol1, neg_eq_zero]
      exact (h v).2

theorem mem_stressSpace_iff (P : Placement ℝ) (s : E → ℝ) :
    s ∈ StressSpace P ↔
      ∀ v : V,
        (∑ e : E,
          if (edgeOf e).1 = v then s e * ((P (edgeOf e).2).1 - (P v).1)
          else if (edgeOf e).2 = v then s e * ((P (edgeOf e).1).1 - (P v).1)
          else 0) = 0 ∧
        (∑ e : E,
          if (edgeOf e).1 = v then s e * ((P (edgeOf e).2).2 - (P v).2)
          else if (edgeOf e).2 = v then s e * ((P (edgeOf e).1).2 - (P v).2)
          else 0) = 0 :=
  mem_stressSpaceK_iff P s

section PinningAndRigidMotions

theorem colOf_inj : Function.Injective (fun p : V × Fin 2 => colOf p.1 p.2) := by
  intro ⟨v1, c1⟩ ⟨v2, c2⟩ h
  simp only [colOf, Fin.mk.injEq] at h
  have hc1 := c1.isLt
  have hc2 := c2.isLt
  ext <;> simp <;> omega

/-- The 3 pinned column indices `(x_a, y_a, y_b)` (if `useY = false`) or `(x_a, y_a, x_b)` (if `useY = true`). -/
def pinCol (a b : V) (useY : Bool) (t : Fin 3) : Fin 20 :=
  match t with
  | 0 => colOf a 0
  | 1 => colOf a 1
  | 2 => colOf b (if useY then 0 else 1)

theorem pinCol_inj {a b : V} (hab : a ≠ b) (useY : Bool) :
    Function.Injective (pinCol a b useY) := by
  intro t1 t2 h
  fin_cases t1 <;> fin_cases t2 <;> simp_all [pinCol, colOf] <;>
    exact hab (Fin.ext (by simp only [Fin.ext_iff] at *; omega))

/-- List of the 17 unpinned columns in increasing order. -/
def unpinColsList (a b : V) (useY : Bool) : List (Fin 20) :=
  (List.finRange 20).filter fun c =>
    c != pinCol a b useY 0 && c != pinCol a b useY 1 && c != pinCol a b useY 2

theorem unpinColsList_length {a b : V} (hab : a ≠ b) (useY : Bool) :
    (unpinColsList a b useY).length = 17 := by
  revert a b hab useY
  decide

def unpinCol (a b : V) (hab : a ≠ b) (useY : Bool) (c : Fin 17) : Fin 20 :=
  (unpinColsList a b useY).get ⟨c.1, by rw [unpinColsList_length hab useY]; exact c.2⟩

theorem unpinCol_1_3_false : unpinCol 1 3 (by decide) false = pinnedColFn := by
  ext c
  fin_cases c <;> decide

/-- `Fin 17 ⊕ Fin 3 ≃ Fin 20` splitting columns into 17 unpinned + 3 pinned. -/
noncomputable def pinnedSplit {a b : V} (hab : a ≠ b) (useY : Bool) : Fin 17 ⊕ Fin 3 ≃ Fin 20 := by
  let f : Fin 17 ⊕ Fin 3 → Fin 20 := fun x => match x with
    | Sum.inl c => unpinCol a b hab useY c
    | Sum.inr t => pinCol a b useY t
  have hinj : Function.Injective f := by
    intro x1 x2 h
    have hunpin_nodup : (unpinColsList a b useY).Nodup :=
      List.Nodup.filter _ (List.nodup_finRange 20)
    have hdisj : ∀ c t, unpinCol a b hab useY c ≠ pinCol a b useY t := by
      intro c t hEq
      have hmem := List.get_mem (unpinColsList a b useY) ⟨c.1, by rw [unpinColsList_length hab useY]; exact c.2⟩
      dsimp only [unpinCol] at hEq
      rw [hEq] at hmem
      simp only [unpinColsList, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, bne_iff_ne] at hmem
      fin_cases t <;> simp_all
    rcases x1 with c1 | t1 <;> rcases x2 with c2 | t2
    · congr 1
      have := hunpin_nodup.get_inj_iff.1 h
      exact Fin.ext (Fin.mk.inj this)
    · exact absurd h (hdisj c1 t2)
    · exact absurd h.symm (hdisj c2 t1)
    · congr 1; exact pinCol_inj hab useY h
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp⟩)

theorem pinnedSplit_inl {a b : V} (hab : a ≠ b) (useY : Bool) (c : Fin 17) :
    pinnedSplit hab useY (Sum.inl c) = unpinCol a b hab useY c := rfl

theorem pinnedSplit_inr {a b : V} (hab : a ≠ b) (useY : Bool) (t : Fin 3) :
    pinnedSplit hab useY (Sum.inr t) = pinCol a b useY t := rfl

/-- Pinned `17 × 17` matrix for `(a, b, useY)`. -/
def pinnedMatrixAt {R : Type*} [CommRing R] (a b : V) (hab : a ≠ b) (useY : Bool)
    (P : Placement R) : Matrix E (Fin 17) R :=
  fun e c => rigidityMatrix P e (unpinCol a b hab useY c)

theorem pinnedMatrixAt_1_3_eq_pinnedMat {R : Type*} [CommRing R] (P : Placement R) :
    pinnedMatrixAt 1 3 (by decide) false P = Matrix.of (pinnedMat P) := by
  ext e c
  simp [pinnedMatrixAt, rigidityMatrix, pinnedMat, unpinCol_1_3_false]

/-- Infinitesimal rigid motion matrix `M(P) : Matrix (Fin 20) (Fin 3) R`
    with columns `transX`, `transY`, `rot`. -/
def rigidMotionMatrix {R : Type*} [CommRing R] (P : Placement R) : Matrix (Fin 20) (Fin 3) R :=
  fun col k =>
    let v : V := ⟨col.1 / 2, by omega⟩
    let coord : Fin 2 := ⟨col.1 % 2, by omega⟩
    match k with
    | 0 => if coord == 0 then 1 else 0
    | 1 => if coord == 1 then 1 else 0
    | 2 => if coord == 0 then -(P v).2 else (P v).1

/-- Every infinitesimal rigid motion is in the right kernel of `R(P)`: `R(P) * M(P) = 0`. -/
theorem rigidityMatrix_mul_rigidMotion {R : Type*} [CommRing R] (P : Placement R) :
    rigidityMatrix P * rigidMotionMatrix P = 0 := by
  ext e k
  simp only [Matrix.mul_apply, Matrix.zero_apply, rigidityMatrix, Matrix.of_apply,
    rigidMotionMatrix, rigidityEntry]
  -- Only the 4 columns of `i = (edgeFn e).1` and `j = (edgeFn e).2` contribute
  let i := (edgeFn e).1
  let j := (edgeFn e).2
  have hij : i ≠ j := edge_ne e
  have hsum : ∀ col : Fin 20,
      col ∉ ({colOf i 0, colOf i 1, colOf j 0, colOf j 1} : Finset (Fin 20)) →
      rigidityEntry P e col * rigidMotionMatrix P col k = 0 := by
    intro col hnot
    simp only [rigidityEntry]
    have hne_i : (⟨col.1 / 2, by omega⟩ : V) ≠ i := by
      intro heq
      apply hnot
      have hc : col = colOf i ⟨col.1 % 2, by omega⟩ := by
        ext; simp [colOf, ← heq]; omega
      rw [hc]
      rcases (by omega : col.1 % 2 = 0 ∨ col.1 % 2 = 1) with hc0 | hc1
      · have hmod : (⟨col.1 % 2, by omega⟩ : Fin 2) = 0 := Fin.ext hc0
        simp [hmod]
      · have hmod : (⟨col.1 % 2, by omega⟩ : Fin 2) = 1 := Fin.ext hc1
        simp [hmod]
    have hne_j : (⟨col.1 / 2, by omega⟩ : V) ≠ j := by
      intro heq
      apply hnot
      have hc : col = colOf j ⟨col.1 % 2, by omega⟩ := by
        ext; simp [colOf, ← heq]; omega
      rw [hc]
      rcases (by omega : col.1 % 2 = 0 ∨ col.1 % 2 = 1) with hc0 | hc1
      · have hmod : (⟨col.1 % 2, by omega⟩ : Fin 2) = 0 := Fin.ext hc0
        simp [hmod]
      · have hmod : (⟨col.1 % 2, by omega⟩ : Fin 2) = 1 := Fin.ext hc1
        simp [hmod]
    simp [i, j] at hne_i hne_j
    simp [hne_i, hne_j]
  change (∑ col : Fin 20, rigidityEntry P e col * rigidMotionMatrix P col k) = 0
  have hsub : (∑ col : Fin 20, rigidityEntry P e col * rigidMotionMatrix P col k) =
      ∑ col ∈ ({colOf i 0, colOf i 1, colOf j 0, colOf j 1} : Finset (Fin 20)),
        rigidityEntry P e col * rigidMotionMatrix P col k :=
    (Finset.sum_subset (Finset.subset_univ _) (fun col _ hnot => hsum col hnot)).symm
  rw [hsub]
  have hdistinct : (colOf i 0 ≠ colOf i 1) ∧ (colOf i 0 ≠ colOf j 0) ∧ (colOf i 0 ≠ colOf j 1) ∧
      (colOf i 1 ≠ colOf j 0) ∧ (colOf i 1 ≠ colOf j 1) ∧ (colOf j 0 ≠ colOf j 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp [colOf, Fin.ext_iff] at h <;>
      exact hij (Fin.ext (by omega))
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hdistinct.1, hdistinct.2.1,
    hdistinct.2.2.1, hdistinct.2.2.2.1, hdistinct.2.2.2.2.1, hdistinct.2.2.2.2.2, or_self,
    not_false_eq_true, Finset.sum_singleton]
  have hi0 : (⟨(colOf i 0).1 / 2, by omega⟩ : V) = i := by ext; simp [colOf]
  have hi1 : (⟨(colOf i 1).1 / 2, by omega⟩ : V) = i := by ext; simp [colOf]; omega
  have hj0 : (⟨(colOf j 0).1 / 2, by omega⟩ : V) = j := by ext; simp [colOf]
  have hj1 : (⟨(colOf j 1).1 / 2, by omega⟩ : V) = j := by ext; simp [colOf]; omega
  have hc00 : (⟨(colOf i 0).1 % 2, by omega⟩ : Fin 2) = 0 := by ext; simp [colOf]
  have hc01 : (⟨(colOf i 1).1 % 2, by omega⟩ : Fin 2) = 1 := by ext; simp [colOf]
  have hc10 : (⟨(colOf j 0).1 % 2, by omega⟩ : Fin 2) = 0 := by ext; simp [colOf]
  have hc11 : (⟨(colOf j 1).1 % 2, by omega⟩ : Fin 2) = 1 := by ext; simp [colOf]
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  fin_cases k <;>
    simp only [rigidityEntry, rigidMotionMatrix, hi0, hi1, hj0, hj1, hc00, hc01, hc10, hc11,
      i, j, hij.symm, beq_self_eq_true, beq_iff_eq, h10, ↓reduceIte, Fin.isValue] <;> ring

/-- Determinant of the `3 × 3` pinned block of `rigidMotionMatrix P`:
    equals `(P b).1 - (P a).1` if `useY = false`, and `(P a).2 - (P b).2` if `useY = true`. -/
def rigidMotionPinnedBlock {R : Type*} [CommRing R] (a b : V) (useY : Bool) (P : Placement R) :
    Matrix (Fin 3) (Fin 3) R :=
  fun t k => rigidMotionMatrix P (pinCol a b useY t) k

theorem det_rigidMotionPinnedBlock {R : Type*} [CommRing R] (a b : V) (useY : Bool) (P : Placement R) :
    (rigidMotionPinnedBlock a b useY P).det =
      if useY then (P a).2 - (P b).2 else (P b).1 - (P a).1 := by
  rw [Matrix.det_fin_three]
  have ha0 : (⟨(colOf a 0).1 / 2, by omega⟩ : V) = a := by ext; simp [colOf]
  have ha1 : (⟨(colOf a 1).1 / 2, by omega⟩ : V) = a := by ext; simp [colOf]; omega
  have hb0 : (⟨(colOf b 0).1 / 2, by omega⟩ : V) = b := by ext; simp [colOf]
  have hb1 : (⟨(colOf b 1).1 / 2, by omega⟩ : V) = b := by ext; simp [colOf]; omega
  have hc0 : (⟨(colOf a 0).1 % 2, by omega⟩ : Fin 2) = 0 := by ext; simp [colOf]
  have hc1 : (⟨(colOf a 1).1 % 2, by omega⟩ : Fin 2) = 1 := by ext; simp [colOf]
  have hbc0 : (⟨(colOf b 0).1 % 2, by omega⟩ : Fin 2) = 0 := by ext; simp [colOf]
  have hbc1 : (⟨(colOf b 1).1 % 2, by omega⟩ : Fin 2) = 1 := by ext; simp [colOf]
  cases useY <;>
    (simp [rigidMotionPinnedBlock, rigidMotionMatrix, pinCol, ha0, ha1, hb0, hb1, hc0, hc1, hbc0, hbc1];
     try ring)

/-- Rank preservation under deleting `(x_a, y_a, y_b)` (if `x_b ≠ x_a`) or `(x_a, y_a, x_b)` (if `y_b ≠ y_a`)
    for ANY row selection `rows : Fin k → E`. -/
theorem rank_submatrix_pinned {F : Type*} [Field F] {k : ℕ} (rows : Fin k → E)
    (a b : V) (hab : a ≠ b) (useY : Bool) (P : Placement F)
    (hsep : (if useY then (P a).2 - (P b).2 else (P b).1 - (P a).1) ≠ 0) :
    ((rigidityMatrix P).submatrix rows (unpinCol a b hab useY)).rank =
    ((rigidityMatrix P).submatrix rows id).rank := by
  let A : Matrix (Fin k) (Fin 20) F := (rigidityMatrix P).submatrix rows id
  let A_unpin : Matrix (Fin k) (Fin 17) F := (rigidityMatrix P).submatrix rows (unpinCol a b hab useY)
  change A_unpin.rank = A.rank
  have hA_unpin_eq : A_unpin = A.submatrix id (unpinCol a b hab useY) := rfl
  rw [hA_unpin_eq, Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  have hspan : Submodule.span F (Set.range (A.submatrix id (unpinCol a b hab useY)).col) =
      Submodule.span F (Set.range A.col) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro v ⟨c, rfl⟩
      exact Submodule.subset_span ⟨unpinCol a b hab useY c, rfl⟩
    · rw [Submodule.span_le]
      rintro v ⟨col, rfl⟩
      obtain ⟨x, rfl⟩ := (pinnedSplit hab useY).surjective col
      rcases x with c | t
      · exact Submodule.subset_span ⟨c, rfl⟩
      · let Mpin := rigidMotionPinnedBlock a b useY P
        have hdet : Mpin.det ≠ 0 := by rw [det_rigidMotionPinnedBlock]; exact hsep
        have hinv : Mpin * Mpin⁻¹ = 1 := Matrix.mul_nonsing_inv Mpin (isUnit_iff_ne_zero.2 hdet)
        let N : Matrix (Fin 20) (Fin 3) F := rigidMotionMatrix P * Mpin⁻¹
        have hAN : A * N = 0 := by
          have hAM : A * rigidMotionMatrix P = 0 := by
            ext r s
            simp only [A, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.zero_apply]
            have := congr_fun (congr_fun (rigidityMatrix_mul_rigidMotion P) (rows r)) s
            simpa [Matrix.mul_apply] using this
          dsimp [N]
          rw [← Matrix.mul_assoc, hAM, Matrix.zero_mul]
        have hNpin : ∀ s : Fin 3, N (pinCol a b useY s) t = if s = t then 1 else 0 := by
          intro s
          have := congr_fun (congr_fun hinv s) t
          simpa [N, Mpin, rigidMotionPinnedBlock, Matrix.mul_apply, Matrix.one_apply] using this
        have hcol_eq : A.col (pinCol a b useY t) =
            - ∑ c : Fin 17, N (unpinCol a b hab useY c) t • (A.submatrix id (unpinCol a b hab useY)).col c := by
          ext r
          have hrt := congr_fun (congr_fun hAN r) t
          simp only [Matrix.mul_apply, Matrix.zero_apply] at hrt
          rw [← Equiv.sum_comp (pinnedSplit hab useY), Fintype.sum_sum_type] at hrt
          have hpin_sum : (∑ s : Fin 3, A r (pinnedSplit hab useY (Sum.inr s)) *
              N (pinnedSplit hab useY (Sum.inr s)) t) = A r (pinCol a b useY t) := by
            simp only [pinnedSplit_inr, hNpin, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
          rw [hpin_sum] at hrt
          have heq := eq_neg_of_add_eq_zero_right hrt
          simpa [Matrix.col_apply, pinnedSplit_inl, mul_comm] using heq
        rw [pinnedSplit_inr, hcol_eq]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun c _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩))
  rw [hspan]

end PinningAndRigidMotions

section TieDownAndPureCondition

/-- Standard affine placement over `MvPolynomial (Fin 10 × Fin 2) ℤ`. -/
noncomputable def polyPlacement : Placement (MvPolynomial (Fin 10 × Fin 2) ℤ) :=
  fun i => (X (i, 0), X (i, 1))

def coordVec {R : Type*} (P : Placement R) : Fin 10 × Fin 2 → R
  | (i, 0) => (P i).1
  | (i, 1) => (P i).2

theorem aeval_polyPlacement {R : Type*} [CommRing R] (P : Placement R) :
    (fun i => (aeval (coordVec P) (polyPlacement i).1, aeval (coordVec P) (polyPlacement i).2)) = P := by
  ext i <;> simp [polyPlacement, coordVec]

/-- Pinned polynomial determinant `D_poly = det(pinnedMatrixAt 1 3 false polyPlacement)`. -/
noncomputable def D_poly : MvPolynomial (Fin 10 × Fin 2) ℤ :=
  (pinnedMatrixAt 1 3 (by decide) false polyPlacement).det

/-- Evaluate `D_poly` at any placement `P`. -/
theorem eval_D_poly {R : Type*} [CommRing R] (P : Placement R) :
    aeval (coordVec P) D_poly = (pinnedMatrixAt 1 3 (by decide) false P).det := by
  dsimp [D_poly]
  rw [AlgHom.map_det]
  congr 1
  ext e c
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, pinnedMatrixAt, rigidityMatrix, Matrix.of_apply,
    rigidityEntry, polyPlacement]
  split_ifs <;> simp only [map_sub, aeval_X, map_zero] <;> rfl

/-- `20 × 20` tie-down block matrix pairing `R(P)` (top 17 rows) with unit selectors at `pinCol a b useY` (bottom 3 rows),
    with columns ordered by `pinnedSplit hab useY`. -/
def tieDownBlock {R : Type*} [CommRing R] (a b : V) (hab : a ≠ b) (useY : Bool) (P : Placement R) :
    Matrix (E ⊕ Fin 3) (Fin 17 ⊕ Fin 3) R :=
  Matrix.fromBlocks
    (pinnedMatrixAt a b hab useY P)
    (Matrix.of fun e t => rigidityMatrix P e (pinCol a b useY t))
    (0 : Matrix (Fin 3) (Fin 17) R)
    (1 : Matrix (Fin 3) (Fin 3) R)

/-- Reindex the columns of `tieDownBlock` to `Fin 20`. -/
noncomputable def tieDownFull {R : Type*} [CommRing R] (a b : V) (hab : a ≠ b) (useY : Bool)
    (P : Placement R) : Matrix (E ⊕ Fin 3) (Fin 20) R :=
  (tieDownBlock a b hab useY P).submatrix id (pinnedSplit hab useY).symm

theorem tieDownFull_apply_inl {R : Type*} [CommRing R] (a b : V) (hab : a ≠ b) (useY : Bool)
    (P : Placement R) (e : E) (col : Fin 20) :
    tieDownFull a b hab useY P (Sum.inl e) col = rigidityMatrix P e col := by
  dsimp [tieDownFull]
  have hcol := (pinnedSplit hab useY).apply_symm_apply col
  cases h : (pinnedSplit hab useY).symm col with
  | inl c =>
    have hc : col = unpinCol a b hab useY c := by rw [← hcol, h]; rfl
    rw [hc]; rfl
  | inr t =>
    have ht : col = pinCol a b useY t := by rw [← hcol, h]; rfl
    rw [ht]; rfl

theorem tieDownFull_apply_inr {R : Type*} [CommRing R] (a b : V) (hab : a ≠ b) (useY : Bool)
    (P : Placement R) (s : Fin 3) (col : Fin 20) :
    tieDownFull a b hab useY P (Sum.inr s) col = if col = pinCol a b useY s then 1 else 0 := by
  dsimp [tieDownFull]
  have hcol := (pinnedSplit hab useY).apply_symm_apply col
  cases h : (pinnedSplit hab useY).symm col with
  | inl c =>
    have hne : col ≠ pinCol a b useY s := by
      intro heq
      have : (pinnedSplit hab useY).symm col = Sum.inr s :=
        (pinnedSplit hab useY).symm_apply_eq.2 heq
      rw [h] at this; cases this
    simp only [tieDownBlock, hne, ↓reduceIte]
    rfl
  | inr t =>
    have ht : col = pinCol a b useY t := by rw [← hcol, h]; rfl
    rw [ht]
    by_cases hst : s = t
    · subst hst
      change (1 : Matrix (Fin 3) (Fin 3) R) s s = if pinCol a b useY s = pinCol a b useY s then 1 else 0
      simp
    · have hne : pinCol a b useY t ≠ pinCol a b useY s :=
        fun heq => hst ((pinCol_inj hab useY heq).symm)
      change (1 : Matrix (Fin 3) (Fin 3) R) s t = if pinCol a b useY t = pinCol a b useY s then 1 else 0
      simp [hst, hne]

/-- Fundamental `20 × 20` tie-down determinant identity (up to permutation sign of column splits):
    `(pinnedMatrixAt a b hab useY P).det * det(M_{1,3}) = ± D(P) * det(M_{a,b})`. -/
theorem tieDown_det_identity {R : Type*} [CommRing R] (a b : V) (hab : a ≠ b) (useY : Bool)
    (P : Placement R) :
    ∃ sgn : ℤˣ,
      (pinnedMatrixAt a b hab useY P).det * ((P 3).1 - (P 1).1) =
        (sgn : R) * (pinnedMatrixAt 1 3 (by decide) false P).det *
          (if useY then (P a).2 - (P b).2 else (P b).1 - (P a).1) := by
  let σ : Equiv.Perm (Fin 17 ⊕ Fin 3) :=
    (pinnedSplit (by decide : (1 : V) ≠ 3) false).trans (pinnedSplit hab useY).symm
  let B : Matrix (E ⊕ Fin 3) (Fin 17 ⊕ Fin 3) R :=
    (tieDownFull a b hab useY P).submatrix id (pinnedSplit (by decide : (1 : V) ≠ 3) false)
  let N : Matrix (Fin 17 ⊕ Fin 3) (Fin 17 ⊕ Fin 3) R :=
    Matrix.fromBlocks (1 : Matrix (Fin 17) (Fin 17) R)
      (Matrix.of fun c k => rigidMotionMatrix P (unpinCol 1 3 (by decide) false c) k)
      (0 : Matrix (Fin 3) (Fin 17) R)
      (rigidMotionPinnedBlock 1 3 false P)
  have hB_det : B.det = ((Equiv.Perm.sign σ : ℤ) : R) * (pinnedMatrixAt a b hab useY P).det := by
    have hB_eq : B = (tieDownBlock a b hab useY P).submatrix id σ := by
      ext r c
      simp [B, tieDownFull, σ]
    rw [hB_eq, Matrix.det_permute' σ]
    have htb : (tieDownBlock a b hab useY P).det = (pinnedMatrixAt a b hab useY P).det := by
      dsimp [tieDownBlock]
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    simp [htb]
  have hN_det : N.det = (P 3).1 - (P 1).1 := by
    dsimp [N]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, det_rigidMotionPinnedBlock]
    rfl
  have hBN_upperRight : ∀ e k, (B * N) (Sum.inl e) (Sum.inr k) = 0 := by
    intro e k
    simp only [Matrix.mul_apply, B, N, Matrix.submatrix_apply, id_eq, tieDownFull_apply_inl]
    rw [Fintype.sum_sum_type]
    have h1 : ∀ c, Matrix.fromBlocks (1 : Matrix (Fin 17) (Fin 17) R)
        (Matrix.of fun c k => rigidMotionMatrix P (unpinCol 1 3 (by decide) false c) k)
        (0 : Matrix (Fin 3) (Fin 17) R)
        (rigidMotionPinnedBlock 1 3 false P) (Sum.inl c) (Sum.inr k) =
        rigidMotionMatrix P (unpinCol 1 3 (by decide) false c) k := fun _ => rfl
    have h2 : ∀ t, Matrix.fromBlocks (1 : Matrix (Fin 17) (Fin 17) R)
        (Matrix.of fun c k => rigidMotionMatrix P (unpinCol 1 3 (by decide) false c) k)
        (0 : Matrix (Fin 3) (Fin 17) R)
        (rigidMotionPinnedBlock 1 3 false P) (Sum.inr t) (Sum.inr k) =
        rigidMotionMatrix P (pinCol 1 3 false t) k := fun _ => rfl
    simp_rw [h1, h2]
    have := congr_fun (congr_fun (rigidityMatrix_mul_rigidMotion P) e) k
    rw [Matrix.mul_apply, ← Equiv.sum_comp (pinnedSplit (by decide : (1 : V) ≠ 3) false),
      Fintype.sum_sum_type] at this
    simpa [pinnedSplit_inl, pinnedSplit_inr] using this
  have hBN_topLeft : ∀ e c, (B * N) (Sum.inl e) (Sum.inl c) = pinnedMatrixAt 1 3 (by decide) false P e c := by
    intro e c
    simp only [Matrix.mul_apply, B, N, Matrix.submatrix_apply, id_eq, tieDownFull_apply_inl]
    rw [Fintype.sum_sum_type]
    have h1 : ∀ c', Matrix.fromBlocks (1 : Matrix (Fin 17) (Fin 17) R)
        (Matrix.of fun c k => rigidMotionMatrix P (unpinCol 1 3 (by decide) false c) k)
        (0 : Matrix (Fin 3) (Fin 17) R)
        (rigidMotionPinnedBlock 1 3 false P) (Sum.inl c') (Sum.inl c) =
        if c' = c then 1 else 0 := fun c' => by simp [Matrix.one_apply]
    have h2 : ∀ t, Matrix.fromBlocks (1 : Matrix (Fin 17) (Fin 17) R)
        (Matrix.of fun c k => rigidMotionMatrix P (unpinCol 1 3 (by decide) false c) k)
        (0 : Matrix (Fin 3) (Fin 17) R)
        (rigidMotionPinnedBlock 1 3 false P) (Sum.inr t) (Sum.inl c) = 0 := fun _ => rfl
    simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hBN_botRight : ∀ s k, (B * N) (Sum.inr s) (Sum.inr k) = rigidMotionPinnedBlock a b useY P s k := by
    intro s k
    simp only [Matrix.mul_apply, B, N, Matrix.submatrix_apply, id_eq, tieDownFull_apply_inr]
    rw [Fintype.sum_sum_type]
    have h1 : ∀ c, Matrix.fromBlocks (1 : Matrix (Fin 17) (Fin 17) R)
        (Matrix.of fun c k => rigidMotionMatrix P (unpinCol 1 3 (by decide) false c) k)
        (0 : Matrix (Fin 3) (Fin 17) R)
        (rigidMotionPinnedBlock 1 3 false P) (Sum.inl c) (Sum.inr k) =
        rigidMotionMatrix P (unpinCol 1 3 (by decide) false c) k := fun _ => rfl
    have h2 : ∀ t, Matrix.fromBlocks (1 : Matrix (Fin 17) (Fin 17) R)
        (Matrix.of fun c k => rigidMotionMatrix P (unpinCol 1 3 (by decide) false c) k)
        (0 : Matrix (Fin 3) (Fin 17) R)
        (rigidMotionPinnedBlock 1 3 false P) (Sum.inr t) (Sum.inr k) =
        rigidMotionMatrix P (pinCol 1 3 false t) k := fun _ => rfl
    simp_rw [h1, h2]
    have : (∑ c : Fin 17, (if pinnedSplit (by decide : (1 : V) ≠ 3) false (Sum.inl c) = pinCol a b useY s then (1 : R) else 0) *
          rigidMotionMatrix P (unpinCol 1 3 (by decide) false c) k) +
        (∑ t : Fin 3, (if pinnedSplit (by decide : (1 : V) ≠ 3) false (Sum.inr t) = pinCol a b useY s then (1 : R) else 0) *
          rigidMotionMatrix P (pinCol 1 3 false t) k) =
        ∑ col : Fin 20, (if col = pinCol a b useY s then (1 : R) else 0) * rigidMotionMatrix P col k := by
      rw [← Equiv.sum_comp (pinnedSplit (by decide : (1 : V) ≠ 3) false), Fintype.sum_sum_type]
      rfl
    rw [this]
    simp [rigidMotionPinnedBlock]
  have hBN_det : (B * N).det =
      (pinnedMatrixAt 1 3 (by decide) false P).det * (if useY then (P a).2 - (P b).2 else (P b).1 - (P a).1) := by
    have hBN_blocks : B * N = Matrix.fromBlocks
        (pinnedMatrixAt 1 3 (by decide) false P)
        (0 : Matrix E (Fin 3) R)
        (Matrix.of fun s c => (B * N) (Sum.inr s) (Sum.inl c))
        (rigidMotionPinnedBlock a b useY P) := by
      ext (e | s) (c | k)
      · exact hBN_topLeft e c
      · exact hBN_upperRight e k
      · rfl
      · exact hBN_botRight s k
    rw [hBN_blocks, Matrix.det_fromBlocks_zero₁₂, det_rigidMotionPinnedBlock]
  have hmul := Matrix.det_mul B N
  rw [hBN_det, hB_det, hN_det] at hmul
  refine ⟨Equiv.Perm.sign σ, ?_⟩
  have hinv : ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc
    (pinnedMatrixAt a b hab useY P).det * ((P 3).1 - (P 1).1)
        = 1 * ((pinnedMatrixAt a b hab useY P).det * ((P 3).1 - (P 1).1)) := (one_mul _).symm
    _ = ((Equiv.Perm.sign σ : ℤ) : R) *
          (((Equiv.Perm.sign σ : ℤ) : R) * (pinnedMatrixAt a b hab useY P).det * ((P 3).1 - (P 1).1)) := by
          calc
            1 * ((pinnedMatrixAt a b hab useY P).det * ((P 3).1 - (P 1).1))
                = (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R)) *
                    ((pinnedMatrixAt a b hab useY P).det * ((P 3).1 - (P 1).1)) := by rw [hinv]
            _ = _ := by ring
    _ = ((Equiv.Perm.sign σ : ℤ) : R) *
          ((pinnedMatrixAt 1 3 (by decide) false P).det *
            (if useY then (P a).2 - (P b).2 else (P b).1 - (P a).1)) := by rw [← hmul]
    _ = ((Equiv.Perm.sign σ : ℤ) : R) * (pinnedMatrixAt 1 3 (by decide) false P).det *
          (if useY then (P a).2 - (P b).2 else (P b).1 - (P a).1) := by ring

/-- Exact divisibility `(X (3, 0) - X (1, 0)) ∣ D_poly` in `MvPolynomial (Fin 10 × Fin 2) ℤ`. -/
theorem X30_sub_X10_dvd_D_poly : (X (3, 0) - X (1, 0)) ∣ D_poly := by
  -- Use `optionEquivLeft` splitting off `(3, 0)` from `Fin 10 × Fin 2`.
  let σRest := { x : Fin 10 × Fin 2 // x ≠ (3, 0) }
  let e : Option σRest ≃ Fin 10 × Fin 2 :=
    { toFun := fun o => match o with | none => (3, 0) | some x => x.1
      invFun := fun x => if hx : x = (3, 0) then none else some ⟨x, hx⟩
      left_inv := fun o => by cases o with | none => rfl | some x => simp [x.2]
      right_inv := fun x => by by_cases hx : x = (3, 0) <;> simp [hx] }
  let φ : MvPolynomial (Fin 10 × Fin 2) ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial σRest ℤ) :=
    (MvPolynomial.renameEquiv ℤ e.symm).trans (MvPolynomial.optionEquivLeft ℤ σRest)
  have h30 : φ (X (3, 0)) = Polynomial.X := by
    have hnone : e.symm (3, 0) = none := by simp [e]
    simp [φ, hnone, MvPolynomial.optionEquivLeft_X_none]
  have h10 : φ (X (1, 0)) = Polynomial.C (X ⟨(1, 0), by decide⟩) := by
    have hsome : e.symm (1, 0) = some ⟨(1, 0), by decide⟩ := by simp [e]
    simp [φ, hsome, MvPolynomial.optionEquivLeft_X_some]
  suffices hdvd : (Polynomial.X - Polynomial.C (X ⟨(1, 0), by decide⟩)) ∣ φ D_poly by
    rw [← h30, ← h10, ← map_sub] at hdvd
    rcases hdvd with ⟨q, hq⟩
    refine ⟨φ.symm q, ?_⟩
    apply φ.injective
    simp [hq]
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
  -- Evaluate `φ D_poly` at `X ⟨(1, 0), _⟩`: equals evaluating `D_poly` at `x_3 ↦ x_1`!
  let sub13 : Fin 10 × Fin 2 → MvPolynomial σRest ℤ := fun x =>
    if hx : x = (3, 0) then X ⟨(1, 0), by decide⟩ else X ⟨x, hx⟩
  have heval_eq : Polynomial.eval (X ⟨(1, 0), by decide⟩) (φ D_poly) = aeval sub13 D_poly := by
    have : ((Polynomial.aeval (X ⟨(1, 0), by decide⟩ : MvPolynomial σRest ℤ)).restrictScalars ℤ).comp φ.toAlgHom =
        MvPolynomial.aeval sub13 := by
      apply MvPolynomial.algHom_ext
      intro x
      by_cases hx : x = (3, 0)
      · subst hx; simp [φ, e, sub13, MvPolynomial.optionEquivLeft_X_none]
      · simp [φ, e, hx, sub13, MvPolynomial.optionEquivLeft_X_some]
    simpa [Polynomial.aeval_def] using AlgHom.congr_fun this D_poly
  rw [heval_eq]
  -- Now construct a nonzero right-kernel vector for `pinnedMatrixAt 1 3 false P_sub13`!
  let P_sub : Placement (MvPolynomial σRest ℤ) := fun i => (sub13 (i, 0), sub13 (i, 1))
  have hD_eval : aeval sub13 D_poly = (pinnedMatrixAt 1 3 (by decide) false P_sub).det := by
    dsimp [D_poly]
    rw [AlgHom.map_det]
    congr 1
    ext e' c'
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, pinnedMatrixAt, rigidityMatrix, Matrix.of_apply,
      rigidityEntry, polyPlacement, P_sub]
    split_ifs <;> simp only [map_sub, aeval_X, map_zero]
  rw [hD_eval]
  -- Take `v : Fin 17 → MvPolynomial σRest ℤ` to be the restriction of `rot - x_1 * transY + y_1 * transX`!
  let uFull : Fin 20 → MvPolynomial σRest ℤ := fun col =>
    rigidMotionMatrix P_sub col 2 -
    sub13 (1, 0) * rigidMotionMatrix P_sub col 1 +
    sub13 (1, 1) * rigidMotionMatrix P_sub col 0
  have hu_pin : ∀ t : Fin 3, uFull (pinCol 1 3 false t) = 0 := by
    intro t
    have h2 : (⟨2 / 2, by omega⟩ : V) = 1 := by decide
    have h7 : (⟨7 / 2, by omega⟩ : V) = 3 := by decide
    fin_cases t <;>
      simp [uFull, pinCol, colOf, rigidMotionMatrix, P_sub, sub13, h2, h7]
  let v : Fin 17 → MvPolynomial σRest ℤ := fun c => uFull (unpinCol 1 3 (by decide) false c)
  have hv_ne : v ≠ 0 := by
    -- At column `colOf 3 0`, which is in `unpinCol 1 3 false` (say index 4), `v = y_1 - y_3 ≠ 0`!
    intro hv0
    have hc4 : unpinCol 1 3 (by decide) false 4 = colOf 3 0 := by decide
    have h4 := congr_fun hv0 4
    simp only [v, hc4, uFull, colOf, rigidMotionMatrix, P_sub, sub13, Pi.zero_apply] at h4
    have h4' : (-X ⟨(3, 1), by decide⟩ + X ⟨(1, 1), by decide⟩ : MvPolynomial σRest ℤ) = 0 := by
      simpa using h4
    have hev := congr_arg (eval fun p : σRest => if p.1 = (3, 1) then (1 : ℤ) else 0) h4'
    simp at hev
  refine det_eq_zero_of_mulVec_eq_zero _ v hv_ne ?_
  funext e'
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, pinnedMatrixAt, v]
  -- Sum over `Fin 17` equals sum over `Fin 20` because `uFull` vanishes on `pinCol`
  have hsum : (∑ c : Fin 17, rigidityMatrix P_sub e' (unpinCol 1 3 (by decide) false c) *
      uFull (unpinCol 1 3 (by decide) false c)) =
      ∑ col : Fin 20, rigidityMatrix P_sub e' col * uFull col := by
    rw [← Equiv.sum_comp (pinnedSplit (by decide : (1 : V) ≠ 3) false), Fintype.sum_sum_type]
    have hzero : (∑ t : Fin 3, rigidityMatrix P_sub e' (pinCol 1 3 false t) * uFull (pinCol 1 3 false t)) = 0 := by
      simp [hu_pin]
    simp [pinnedSplit_inl, pinnedSplit_inr, hzero]
  rw [hsum]
  have hRM := rigidityMatrix_mul_rigidMotion P_sub
  have h0 := congr_fun (congr_fun hRM e') 0
  have h1 := congr_fun (congr_fun hRM e') 1
  have h2 := congr_fun (congr_fun hRM e') 2
  simp only [Matrix.mul_apply, Matrix.zero_apply] at h0 h1 h2
  have hcol : ∀ col : Fin 20, rigidityMatrix P_sub e' col * uFull col =
      rigidityMatrix P_sub e' col * rigidMotionMatrix P_sub col 2 -
      sub13 (1, 0) * (rigidityMatrix P_sub e' col * rigidMotionMatrix P_sub col 1) +
      sub13 (1, 1) * (rigidityMatrix P_sub e' col * rigidMotionMatrix P_sub col 0) :=
    fun col => by dsimp [uFull]; ring
  calc
    ∑ col : Fin 20, rigidityMatrix P_sub e' col * uFull col
        = ∑ col : Fin 20, (rigidityMatrix P_sub e' col * rigidMotionMatrix P_sub col 2 -
            sub13 (1, 0) * (rigidityMatrix P_sub e' col * rigidMotionMatrix P_sub col 1) +
            sub13 (1, 1) * (rigidityMatrix P_sub e' col * rigidMotionMatrix P_sub col 0)) :=
          Finset.sum_congr rfl fun col _ => hcol col
    _ = (∑ col : Fin 20, rigidityMatrix P_sub e' col * rigidMotionMatrix P_sub col 2) -
          sub13 (1, 0) * (∑ col : Fin 20, rigidityMatrix P_sub e' col * rigidMotionMatrix P_sub col 1) +
          sub13 (1, 1) * (∑ col : Fin 20, rigidityMatrix P_sub e' col * rigidMotionMatrix P_sub col 0) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = 0 := by rw [h2, h1, h0]; ring

/-- The White–Whiteley pure condition `F_poly : MvPolynomial (Fin 10 × Fin 2) ℤ`. -/
noncomputable def F_poly : MvPolynomial (Fin 10 × Fin 2) ℤ :=
  Classical.choose X30_sub_X10_dvd_D_poly

theorem D_poly_eq : D_poly = (X (3, 0) - X (1, 0)) * F_poly :=
  Classical.choose_spec X30_sub_X10_dvd_D_poly

theorem X30_sub_X10_ne_zero : (X (3, 0) - X (1, 0) : MvPolynomial (Fin 10 × Fin 2) ℤ) ≠ 0 := by
  intro h
  have := congr_arg (eval fun p : Fin 10 × Fin 2 => if p = (3, 0) then (1 : ℤ) else 0) h
  simp at this

/-- Generalized tie-down identity in `MvPolynomial (Fin 10 × Fin 2) ℤ` for any `a ≠ b`. -/
theorem pinnedDet_eq_tieDown_F (a b : V) (hab : a ≠ b) (useY : Bool) :
    ∃ sgn : ℤˣ,
      (pinnedMatrixAt a b hab useY polyPlacement).det =
        (sgn : MvPolynomial (Fin 10 × Fin 2) ℤ) *
          (if useY then X (a, 1) - X (b, 1) else X (b, 0) - X (a, 0)) * F_poly := by
  obtain ⟨sgn, h⟩ := tieDown_det_identity a b hab useY polyPlacement
  rw [← D_poly, D_poly_eq] at h
  have h1 : (pinnedMatrixAt a b hab useY polyPlacement).det * (X (3, 0) - X (1, 0)) =
      ((sgn : MvPolynomial (Fin 10 × Fin 2) ℤ) *
        (if useY then X (a, 1) - X (b, 1) else X (b, 0) - X (a, 0)) * F_poly) *
        (X (3, 0) - X (1, 0)) := by
    simpa [polyPlacement, mul_assoc, mul_left_comm, mul_comm] using h
  exact ⟨sgn, mul_right_cancel₀ X30_sub_X10_ne_zero h1⟩

/-- Evaluate `F_poly` at a placement `P : Placement R`. -/
noncomputable def evalF {R : Type*} [CommRing R] (P : Placement R) : R :=
  aeval (coordVec P) F_poly

theorem eval_D_eq_mul_evalF {R : Type*} [CommRing R] (P : Placement R) :
    (pinnedMatrixAt 1 3 (by decide) false P).det = ((P 3).1 - (P 1).1) * evalF P := by
  rw [← eval_D_poly, D_poly_eq, map_mul, map_sub, aeval_X, aeval_X]
  rfl

theorem eval_pinned_eq_mul_evalF {R : Type*} [CommRing R] (a b : V) (hab : a ≠ b) (useY : Bool)
    (P : Placement R) :
    ∃ sgn : ℤˣ,
      (pinnedMatrixAt a b hab useY P).det =
        (sgn : R) * (if useY then (P a).2 - (P b).2 else (P b).1 - (P a).1) * evalF P := by
  obtain ⟨sgn, hs⟩ := pinnedDet_eq_tieDown_F a b hab useY
  refine ⟨sgn, ?_⟩
  have h1 := congr_arg (aeval (coordVec P)) hs
  have hmat : aeval (coordVec P) (pinnedMatrixAt a b hab useY polyPlacement).det =
      (pinnedMatrixAt a b hab useY P).det := by
    rw [AlgHom.map_det]
    congr 1
    ext e c
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, pinnedMatrixAt, rigidityMatrix, Matrix.of_apply,
      rigidityEntry, polyPlacement]
    split_ifs <;> simp only [map_sub, aeval_X, map_zero] <;> rfl
  rw [hmat] at h1
  rw [h1]
  cases useY <;> simp [evalF, coordVec, mul_assoc]

/-- Homogeneity of `D_poly` (degree 17) and `F_poly` (degree 16). -/
theorem F_poly_isHomogeneous : F_poly.IsHomogeneous 16 := by
  have hD_hom : D_poly.IsHomogeneous 17 := by
    dsimp [D_poly]
    rw [Matrix.det_apply]
    apply MvPolynomial.IsHomogeneous.sum
    intro σ _
    have hterm : ∀ i : E, (pinnedMatrixAt 1 3 (by decide) false polyPlacement (σ i) i).IsHomogeneous 1 := by
      intro i
      simp only [pinnedMatrixAt, rigidityMatrix, Matrix.of_apply, rigidityEntry, polyPlacement]
      split_ifs
      · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
      · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
      · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
      · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
      · exact isHomogeneous_zero _ _ _
    have hprod : (∏ i : E, pinnedMatrixAt 1 3 (by decide) false polyPlacement (σ i) i).IsHomogeneous 17 := by
      simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun i => pinnedMatrixAt 1 3 (by decide) false polyPlacement (σ i) i) (fun _ => 1)
        (fun i _ => hterm i)
    rw [Units.smul_def, smul_eq_C_mul]
    exact hprod.C_mul _
  have hlin : (X (3, 0) - X (1, 0) : MvPolynomial (Fin 10 × Fin 2) ℤ).IsHomogeneous 1 :=
    (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  let S : MvPolynomial (Fin 10 × Fin 2) ℤ →ₐ[ℤ] Polynomial (MvPolynomial (Fin 10 × Fin 2) ℤ) :=
    MvPolynomial.aeval (fun x : Fin 10 × Fin 2 =>
      Polynomial.X * Polynomial.C (X x : MvPolynomial (Fin 10 × Fin 2) ℤ))
  have hS_mon : ∀ (m : Fin 10 × Fin 2 →₀ ℕ) (r : ℤ),
      S (monomial m r) = Polynomial.monomial (m.sum fun _ k => k) (monomial m r) := by
    intro m r
    simp only [S, aeval_monomial, eq_intCast]
    rw [Finsupp.prod]
    have hprod : (∏ i ∈ m.support, (Polynomial.X * Polynomial.C (X i : MvPolynomial (Fin 10 × Fin 2) ℤ)) ^ m i) =
        Polynomial.X ^ (∑ i ∈ m.support, m i) *
          Polynomial.C (∏ i ∈ m.support, (X i : MvPolynomial (Fin 10 × Fin 2) ℤ) ^ m i) := by
      induction m.support using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, mul_pow, pow_add,
          ← Polynomial.C_pow, Finset.prod_insert ha, Polynomial.C_mul]
        ring
    rw [hprod, Finsupp.sum]
    have hx : (monomial m r : MvPolynomial (Fin 10 × Fin 2) ℤ) =
        C r * ∏ i ∈ m.support, (X i) ^ m i := by
      rw [monomial_eq]
      rfl
    rw [← Polynomial.C_mul_X_pow_eq_monomial, hx, map_mul, eq_intCast, Polynomial.C_eq_intCast]
    ring
  have hS_hom : ∀ (p : MvPolynomial (Fin 10 × Fin 2) ℤ) (n : ℕ),
      p.IsHomogeneous n → S p = Polynomial.monomial n p := by
    intro p n hp
    conv_lhs => rw [← p.support_sum_monomial_coeff]
    rw [map_sum]
    have hsum : (∑ m ∈ p.support, S (monomial m (p.coeff m))) =
        ∑ m ∈ p.support, Polynomial.monomial n (monomial m (p.coeff m)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hdeg : (m.sum fun _ k => k) = n := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.1 hm)
      rw [hS_mon, hdeg]
    rw [hsum, ← map_sum (Polynomial.monomial n), p.support_sum_monomial_coeff]
  have hS_coeff : ∀ (p : MvPolynomial (Fin 10 × Fin 2) ℤ) (d : ℕ) (m : Fin 10 × Fin 2 →₀ ℕ),
      (Polynomial.coeff (S p) d).coeff m = if (m.sum fun _ k => k) = d then p.coeff m else 0 := by
    intro p d m
    conv_lhs => rw [← p.support_sum_monomial_coeff]
    rw [map_sum, Polynomial.finsetSum_coeff]
    simp_rw [hS_mon]
    rw [MvPolynomial.coeff_sum]
    simp_rw [Polynomial.coeff_monomial]
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single m]
      · split_ifs <;> simp
      · intro b _ hb
        split_ifs <;> simp [coeff_monomial, hb]
      · intro hnot; exact absurd hm hnot
    · have h0 : p.coeff m = 0 := notMem_support_iff.1 hm
      rw [Finset.sum_eq_zero]
      · simp [h0]
      · intro b hb
        have hne : b ≠ m := fun heq => hm (heq ▸ hb)
        split_ifs <;> simp [coeff_monomial, hne]
  have hmul := congr_arg S D_poly_eq
  rw [map_mul, hS_hom D_poly 17 hD_hom, hS_hom _ 1 hlin] at hmul
  intro m hm
  have hm0 : F_poly.coeff m ≠ 0 := hm
  set d := m.sum fun _ k => k
  change (Finsupp.weight 1 m) = 16
  have hwd : Finsupp.weight 1 m = d := by simp [d, Finsupp.weight_apply, Finsupp.sum]
  rw [hwd]
  by_contra hd
  have hcd : Polynomial.coeff (S F_poly) d ≠ 0 := by
    intro hzero
    have := congr_arg (fun q : MvPolynomial (Fin 10 × Fin 2) ℤ => q.coeff m) hzero
    rw [hS_coeff] at this
    simp at this
    exact hm0 (this rfl)
  have hzero : (X (3, 0) - X (1, 0) : MvPolynomial (Fin 10 × Fin 2) ℤ) * Polynomial.coeff (S F_poly) d = 0 := by
    have hc := congr_arg (fun q => Polynomial.coeff q (d + 1)) hmul
    rw [Polynomial.coeff_monomial_mul, Polynomial.coeff_monomial] at hc
    simpa [hd] using hc.symm
  rcases mul_eq_zero.1 hzero with hL | hC
  · exact X30_sub_X10_ne_zero hL
  · exact hcd hC

/-- At an all-coincident placement, `R(P) = 0` and `evalF P = 0`. -/
theorem evalF_all_coincident {R : Type*} [CommRing R] (q0 : R × R) :
    evalF (fun _ => q0) = 0 := by
  let subTrans : Fin 10 × Fin 2 → MvPolynomial (Fin 10 × Fin 2) ℤ
    | (i, 0) => X (i, 0) - X (0, 0)
    | (i, 1) => X (i, 1) - X (0, 1)
  have hD_trans : aeval subTrans D_poly = D_poly := by
    dsimp [D_poly]
    rw [AlgHom.map_det]
    congr 1
    ext e c
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, pinnedMatrixAt, rigidityMatrix, Matrix.of_apply,
      rigidityEntry, polyPlacement]
    split_ifs <;> simp [subTrans]
  have hF_trans : aeval subTrans F_poly = F_poly := by
    have h1 := congr_arg (aeval subTrans) D_poly_eq
    rw [hD_trans, map_mul, map_sub, aeval_X, aeval_X] at h1
    have hdiff : subTrans (3, 0) - subTrans (1, 0) = X (3, 0) - X (1, 0) := by
      simp [subTrans]
    rw [hdiff, D_poly_eq] at h1
    exact mul_left_cancel₀ X30_sub_X10_ne_zero h1.symm
  have heval0 : aeval (coordVec (fun _ : V => q0)) (aeval subTrans F_poly) =
      aeval (fun _ => (0 : R)) F_poly := by
    have : (aeval (coordVec (fun _ : V => q0))).comp (aeval subTrans) =
        aeval (fun _ => (0 : R)) := by
      apply MvPolynomial.algHom_ext
      intro ⟨i, c⟩
      fin_cases c <;> simp [subTrans, coordVec]
    exact AlgHom.congr_fun this F_poly
  calc
    evalF (fun _ => q0) = aeval (coordVec (fun _ => q0)) F_poly := rfl
    _ = aeval (coordVec (fun _ => q0)) (aeval subTrans F_poly) := by rw [hF_trans]
    _ = aeval (fun _ => (0 : R)) F_poly := heval0
    _ = 0 := by
      conv_lhs => rw [← F_poly.support_sum_monomial_coeff]
      rw [map_sum]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmdeg : Finsupp.weight 1 m = 16 := F_poly_isHomogeneous (mem_support_iff.1 hm)
      have hne : m ≠ 0 := by
        intro h0
        rw [h0] at hmdeg
        simp at hmdeg
      obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 hne
      have hx0 : 0 < m x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hx)
      simp only [aeval_monomial, algebraMap_int_eq, eq_intCast]
      have hz : (Finsupp.prod m fun i k => (0 : R) ^ k) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero hx (zero_pow (by omega))
      rw [hz, mul_zero]

/-- Global equivalence (Section 2, p. 3): for EVERY field `K` and EVERY placement `P : Placement K`,
    `evalF P = 0 ↔ ∃ s ≠ 0, s ∈ StressSpaceK P`. -/
theorem evalF_eq_zero_iff_exists_stressK {K : Type*} [Field K] (P : Placement K) :
    evalF P = 0 ↔ ∃ s : E → K, s ≠ 0 ∧ s ∈ StressSpaceK P := by
  by_cases hall : ∀ i j : V, P i = P j
  · -- All-coincident placement: `evalF P = 0` and `R(P) = 0`
    have hP : P = fun _ => P 0 := funext fun i => hall i 0
    have hF0 : evalF P = 0 := by rw [hP]; exact evalF_all_coincident (P 0)
    have hR0 : rigidityMatrix P = 0 := by
      ext e c
      simp [rigidityMatrix, rigidityEntry, hall (edgeFn e).1 (edgeFn e).2]
    refine ⟨fun _ => ⟨fun _ => 1, ?_, ?_⟩, fun _ => hF0⟩
    · intro h
      have := congr_fun h 0
      simp at this
    · simp [StressSpaceK, hR0]
  · -- At least two distinct points `a ≠ b`
    push Not at hall
    obtain ⟨a, b, hab_pt⟩ := hall
    have hab : a ≠ b := fun h => hab_pt (congrArg P h)
    have hcoord : (∃ useY : Bool, (if useY then (P a).2 - (P b).2 else (P b).1 - (P a).1) ≠ 0) := by
      by_cases hx : (P b).1 - (P a).1 ≠ 0
      · exact ⟨false, hx⟩
      · refine ⟨true, ?_⟩
        intro hy
        apply hab_pt
        have hx0 : (P b).1 = (P a).1 := sub_eq_zero.mp (not_not.mp hx)
        have hy0 : (P a).2 = (P b).2 := sub_eq_zero.mp hy
        ext <;> simp [hx0, hy0]
    obtain ⟨useY, hsep⟩ := hcoord
    obtain ⟨sgn, hdet⟩ := eval_pinned_eq_mul_evalF a b hab useY P
    have hsgn : (sgn : K) ≠ 0 := by rcases Int.units_eq_one_or sgn with h | h <;> simp [h]
    have hrank : (pinnedMatrixAt a b hab useY P).rank = (rigidityMatrix P).rank := by
      change ((rigidityMatrix P).submatrix id (unpinCol a b hab useY)).rank = (rigidityMatrix P).rank
      simpa [Matrix.submatrix_id_id] using rank_submatrix_pinned id a b hab useY P hsep
    have h_det_iff_stress : (pinnedMatrixAt a b hab useY P).det = 0 ↔
        ∃ s : E → K, s ≠ 0 ∧ s ∈ StressSpaceK P := by
      let M := pinnedMatrixAt a b hab useY P
      have hM_fin : M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = 17 := by
        have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
        rw [← Matrix.rank, Module.finrank_pi, Fintype.card_fin] at h
        exact h
      have hR_fin : (rigidityMatrix P).rank + Module.finrank K (StressSpaceK P) = 17 := by
        have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (rigidityMatrix P)ᵀ)
        rw [← Matrix.rank, Matrix.rank_transpose, Module.finrank_pi, Fintype.card_fin] at h
        exact h
      have h1 : M.det = 0 ↔ M.rank < 17 := by
        rw [← not_iff_not]
        push Not
        constructor
        · intro h
          have : M.rank = 17 := by simpa using Matrix.rank_of_det_ne_zero (h := h)
          omega
        · intro h
          by_contra hd0
          obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd0
          have hv_mem : v ∈ LinearMap.ker M.mulVecLin := by simpa [LinearMap.mem_ker] using hv0
          have hpos : 0 < Module.finrank K (LinearMap.ker M.mulVecLin) :=
            Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, hv_mem⟩, by simp [hv]⟩
          omega
      have hM_lt : M.rank < 17 ↔ (rigidityMatrix P).rank < 17 := by rw [hrank]
      have h2 : (rigidityMatrix P).rank < 17 ↔ 0 < Module.finrank K (StressSpaceK P) := by
        omega
      rw [h1, hM_lt, h2, Module.finrank_pos_iff_exists_ne_zero]
      exact ⟨fun ⟨⟨s, hs_mem⟩, hs_ne⟩ => ⟨s, fun h => hs_ne (Subtype.ext h), hs_mem⟩,
        fun ⟨s, hs_ne, hs_mem⟩ => ⟨⟨s, hs_mem⟩, fun h => hs_ne (congrArg Subtype.val h)⟩⟩
    rw [← h_det_iff_stress, hdet]
    constructor
    · intro hF; simp [hF]
    · intro h0
      rcases mul_eq_zero.1 h0 with h1 | hF
      · rcases mul_eq_zero.1 h1 with h2 | h3
        · exact absurd h2 hsgn
        · exact absurd h3 hsep
      · exact hF

theorem evalF_eq_zero_iff_exists_stress (P : Placement ℝ) :
    evalF P = 0 ↔ ∃ s : E → ℝ, s ≠ 0 ∧ s ∈ StressSpace P :=
  evalF_eq_zero_iff_exists_stressK P

end TieDownAndPureCondition

section MultidegreeAndHomogenization

private abbrev R0Poly := MvPolynomial (Fin 10 × Fin 2) ℤ

private noncomputable def svAlg (v : V) : R0Poly →ₐ[ℤ] Polynomial R0Poly :=
  MvPolynomial.aeval (fun x : Fin 10 × Fin 2 =>
    if x.1 = v then Polynomial.X * Polynomial.C (X x : R0Poly) else Polynomial.C (X x : R0Poly))

private theorem svAlg_monomial (v : V) (m : Fin 10 × Fin 2 →₀ ℕ) (r : ℤ) :
    svAlg v (monomial m r) = Polynomial.monomial (m (v, 0) + m (v, 1)) (monomial m r) := by
  simp only [svAlg, aeval_monomial, eq_intCast]
  rw [Finsupp.prod]
  have hprod_aux : ∀ s : Finset (Fin 10 × Fin 2),
      (∏ i ∈ s, (if i.1 = v then Polynomial.X * Polynomial.C (X i : R0Poly) else Polynomial.C (X i : R0Poly)) ^ m i) =
        Polynomial.X ^ (∑ i ∈ s, if i.1 = v then m i else 0) *
          Polynomial.C (∏ i ∈ s, (X i : R0Poly) ^ m i) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert x t hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, Finset.prod_insert hx]
      by_cases hxv : x.1 = v
      · simp only [hxv, ↓reduceIte, mul_pow, ← Polynomial.C_pow, Polynomial.C_mul, pow_add]
        ring
      · simp only [hxv, ↓reduceIte, ← Polynomial.C_pow, Polynomial.C_mul]
        ring
  rw [hprod_aux m.support]
  have hsum_deg : (∑ i ∈ m.support, if i.1 = v then m i else 0) = m (v, 0) + m (v, 1) := by
    have hsub : (∑ i ∈ m.support, if i.1 = v then m i else 0) =
        ∑ i : Fin 10 × Fin 2, if i.1 = v then m i else 0 := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro x _ hnot
      have hx0 : m x = 0 := Finsupp.notMem_support_iff.1 hnot
      simp [hx0]
    rw [hsub, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  rw [hsum_deg]
  have hx : (monomial m r : R0Poly) = C r * ∏ i ∈ m.support, (X i) ^ m i := by
    rw [monomial_eq]; rfl
  rw [← Polynomial.C_mul_X_pow_eq_monomial, hx, map_mul, eq_intCast, Polynomial.C_eq_intCast]
  ring

private theorem svAlg_coeff (v : V) (p : R0Poly) (d : ℕ) (m : Fin 10 × Fin 2 →₀ ℕ) :
    (Polynomial.coeff (svAlg v p) d).coeff m = if m (v, 0) + m (v, 1) = d then p.coeff m else 0 := by
  conv_lhs => rw [← p.support_sum_monomial_coeff]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp_rw [svAlg_monomial]
  rw [MvPolynomial.coeff_sum]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · split_ifs <;> simp
    · intro b _ hb
      split_ifs <;> simp [coeff_monomial, hb]
    · intro hnot; exact absurd hm hnot
  · have h0 : p.coeff m = 0 := notMem_support_iff.1 hm
    rw [Finset.sum_eq_zero]
    · simp [h0]
    · intro b hb
      have hne : b ≠ m := fun heq => hm (heq ▸ hb)
      split_ifs <;> simp [coeff_monomial, hne]

private theorem prod_linear_poly_coeff {ι R : Type*} [DecidableEq ι] [CommRing R] (s : Finset ι)
    (f : ι → Polynomial R) (p : ι → Prop) [DecidablePred p]
    (h0 : ∀ i ∈ s, ¬ p i → ∃ r, f i = Polynomial.C r)
    (h1 : ∀ i ∈ s, p i → ∃ a b, f i = Polynomial.C a + Polynomial.X * Polynomial.C b) :
    (∀ d, (s.filter p).card < d → (∏ i ∈ s, f i).coeff d = 0) ∧
    (∏ i ∈ s, f i).coeff (s.filter p).card =
      ∏ i ∈ s, if p i then (f i).coeff 1 else (f i).coeff 0 := by
  induction s using Finset.induction with
  | empty =>
    constructor
    · intro d hd
      simp only [Finset.filter_empty, Finset.card_empty] at hd
      simp only [Finset.prod_empty, Polynomial.coeff_one, show d ≠ 0 by omega, ↓reduceIte]
    · simp
  | insert a t ha ih =>
    have ht0 : ∀ i ∈ t, ¬ p i → ∃ r, f i = Polynomial.C r := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, p i → ∃ c d, f i = Polynomial.C c + Polynomial.X * Polynomial.C d :=
      fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    obtain ⟨ih_gt, ih_top⟩ := ih ht0 ht1
    by_cases hpa : p a
    · obtain ⟨ca, cb, hfa⟩ := h1 a (Finset.mem_insert_self _ _) hpa
      have hcard : ((insert a t).filter p).card = (t.filter p).card + 1 := by
        rw [Finset.filter_insert]
        simp only [hpa, ↓reduceIte]
        exact Finset.card_insert_of_notMem (by simp [ha])
      have hfa1 : (f a).coeff 1 = cb := by simp [hfa]
      constructor
      · intro d hd
        rw [hcard] at hd
        rw [Finset.prod_insert ha, hfa, add_mul, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, ih_gt d (by omega), mul_zero, zero_add,
          show Polynomial.X * Polynomial.C cb * ∏ x ∈ t, f x =
            Polynomial.C cb * (Polynomial.X * ∏ x ∈ t, f x) by ring,
          Polynomial.coeff_C_mul]
        cases d with
        | zero => simp
        | succ d' =>
          rw [Polynomial.coeff_X_mul, ih_gt d' (by omega), mul_zero]
      · rw [hcard, Finset.prod_insert ha, Finset.prod_insert ha]
        simp only [hpa, ↓reduceIte, hfa1]
        rw [hfa, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          ih_gt _ (Nat.lt_succ_self _), mul_zero, zero_add,
          show Polynomial.X * Polynomial.C cb * ∏ x ∈ t, f x =
            Polynomial.C cb * (Polynomial.X * ∏ x ∈ t, f x) by ring,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih_top]
    · obtain ⟨r, hfr⟩ := h0 a (Finset.mem_insert_self _ _) hpa
      have hcard : ((insert a t).filter p).card = (t.filter p).card := by
        rw [Finset.filter_insert]
        simp only [hpa, ↓reduceIte]
      constructor
      · intro d hd
        rw [hcard] at hd
        rw [Finset.prod_insert ha, hfr, Polynomial.coeff_C_mul, ih_gt d hd, mul_zero]
      · rw [hcard, Finset.prod_insert ha, Finset.prod_insert ha]
        simp only [hpa, ↓reduceIte, hfr, Polynomial.coeff_C_mul, Polynomial.coeff_C_zero, ih_top]

private noncomputable def ev0Alg (v : V) : R0Poly →ₐ[ℤ] R0Poly :=
  MvPolynomial.aeval fun x => if x.1 = v then 0 else X x

private noncomputable def ev1Alg (v : V) : R0Poly →ₐ[ℤ] R0Poly :=
  MvPolynomial.aeval fun x => if x.1 = v then X x else 0

private noncomputable def pinnedM (a b : V) (hab : a ≠ b) : Matrix E (Fin 17) R0Poly :=
  pinnedMatrixAt a b hab false polyPlacement

private noncomputable def amatM (v a b : V) (hab : a ≠ b) : Matrix E (Fin 17) R0Poly :=
  (pinnedM a b hab).map (ev0Alg v)

private noncomputable def bmatM (v a b : V) (hab : a ≠ b) : Matrix E (Fin 17) R0Poly :=
  (pinnedM a b hab).map (ev1Alg v)

private noncomputable def mtopM (v a b : V) (hab : a ≠ b) : Matrix E (Fin 17) R0Poly :=
  fun e c => if e ∈ incEdges v then bmatM v a b hab e c else amatM v a b hab e c

private theorem bmatM_zero (v a b : V) (hab : a ≠ b) :
    ∀ e ∉ incEdges v, ∀ c, bmatM v a b hab e c = 0 := by
  intro e he c
  have hv1 : (edgeFn e).1 ≠ v := by intro h1; apply he; simp [incEdges, edgeOf, h1]
  have hv2 : (edgeFn e).2 ≠ v := by intro h2; apply he; simp [incEdges, edgeOf, h2]
  dsimp [bmatM, pinnedM, pinnedMatrixAt, rigidityMatrix, Matrix.of_apply, rigidityEntry, polyPlacement]
  split_ifs <;> simp [ev1Alg, hv1, hv2, map_sub, aeval_X]

private theorem amatM_zero_v (v a b : V) (hab : a ≠ b) :
    ∀ e ∉ incEdges v, ∀ c,
      unpinCol a b hab false c = colOf v 0 ∨ unpinCol a b hab false c = colOf v 1 →
      amatM v a b hab e c = 0 := by
  intro e he c hc
  have hv1 : (edgeFn e).1 ≠ v := by intro h1; apply he; simp [incEdges, edgeOf, h1]
  have hv2 : (edgeFn e).2 ≠ v := by intro h2; apply he; simp [incEdges, edgeOf, h2]
  have hnode : (⟨(unpinCol a b hab false c).1 / 2, by omega⟩ : V) = v := by
    ext; change (unpinCol a b hab false c).1 / 2 = v.1
    rcases hc with h0 | h1
    · have hval := congrArg Fin.val h0; simp only [colOf] at hval; rw [hval]; omega
    · have hval := congrArg Fin.val h1; simp only [colOf] at hval; rw [hval]; omega
  dsimp [amatM, pinnedM, pinnedMatrixAt, rigidityMatrix, Matrix.of_apply, rigidityEntry, polyPlacement]
  simp [hnode, hv1.symm, hv2.symm]

private theorem mtopM_det_eq_zero (v a b : V) (hab : a ≠ b) (hav : a ≠ v) (hbv : b ≠ v) :
    (mtopM v a b hab).det = 0 := by
  let w : Fin 17 → R0Poly := fun c =>
    if unpinCol a b hab false c = colOf v 0 then X (v, 1)
    else if unpinCol a b hab false c = colOf v 1 then -X (v, 0)
    else 0
  have hunpin_inj : Function.Injective (unpinCol a b hab false) := fun c1 c2 h =>
    Sum.inl.inj ((pinnedSplit hab false).injective (by simpa [pinnedSplit_inl] using h))
  have hv_mem : ∀ coord : Fin 2, ∃ c : Fin 17, unpinCol a b hab false c = colOf v coord := by
    intro coord
    obtain ⟨x, hx⟩ := (pinnedSplit hab false).surjective (colOf v coord)
    rcases x with c | t
    · exact ⟨c, by simpa [pinnedSplit_inl] using hx⟩
    · exfalso
      fin_cases t <;> simp [pinnedSplit_inr, pinCol] at hx
      · have h2 := congrArg (fun z : Fin 20 => z.1 / 2) hx; simp only [colOf] at h2
        exact hav (Fin.ext (by omega))
      · have h2 := congrArg (fun z : Fin 20 => z.1 / 2) hx; simp only [colOf] at h2
        exact hav (Fin.ext (by omega))
      · have h2 := congrArg (fun z : Fin 20 => z.1 / 2) hx; simp only [colOf] at h2
        exact hbv (Fin.ext (by omega))
  obtain ⟨c0, hc0⟩ := hv_mem 0
  obtain ⟨c1, hc1⟩ := hv_mem 1
  have hc01 : c0 ≠ c1 := fun h => by
    have := hc0.symm.trans (h ▸ hc1)
    simp [colOf, Fin.ext_iff] at this
  have hw_c0 : w c0 = X (v, 1) := by simp [w, hc0]
  have hw_c1 : w c1 = -X (v, 0) := by
    have hne : colOf v 1 ≠ colOf v 0 := by intro h; simp [colOf, Fin.ext_iff] at h
    simp [w, hc1, hne]
  have hw_other : ∀ c, c ≠ c0 → c ≠ c1 → w c = 0 := by
    intro c h0 h1
    have hn0 : unpinCol a b hab false c ≠ colOf v 0 := fun h => h0 (hunpin_inj (h.trans hc0.symm))
    have hn1 : unpinCol a b hab false c ≠ colOf v 1 := fun h => h1 (hunpin_inj (h.trans hc1.symm))
    simp [w, hn0, hn1]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have h := congr_fun hw0 c0
    rw [hw_c0, Pi.zero_apply] at h
    have hev := congr_arg (eval fun x => if x = (v, 1) then (1 : ℤ) else 0) h
    simp at hev
  refine det_eq_zero_of_mulVec_eq_zero (mtopM v a b hab) w hw_ne ?_
  funext e
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hsub : (∑ c : Fin 17, mtopM v a b hab e c * w c) =
      mtopM v a b hab e c0 * w c0 + mtopM v a b hab e c1 * w c1 := by
    have h01 : ∑ c ∈ ({c0, c1} : Finset (Fin 17)), mtopM v a b hab e c * w c =
        mtopM v a b hab e c0 * w c0 + mtopM v a b hab e c1 * w c1 := by
      rw [Finset.sum_insert (by simp [hc01]), Finset.sum_singleton]
    rw [← h01]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro c _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp [hw_other c hnot.1 hnot.2]
  rw [hsub, hw_c0, hw_c1]
  by_cases he : e ∈ incEdges v
  · simp only [mtopM, he, ↓reduceIte]
    have hnode0 : (⟨(unpinCol a b hab false c0).1 / 2, by omega⟩ : V) = v := by
      ext; change (unpinCol a b hab false c0).1 / 2 = v.1
      have hval := congrArg Fin.val hc0; simp only [colOf] at hval; rw [hval]; omega
    have hmod0 : (⟨(unpinCol a b hab false c0).1 % 2, by omega⟩ : Fin 2) = 0 := by
      ext; change (unpinCol a b hab false c0).1 % 2 = 0
      have hval := congrArg Fin.val hc0; simp only [colOf] at hval; rw [hval]; omega
    have hnode1 : (⟨(unpinCol a b hab false c1).1 / 2, by omega⟩ : V) = v := by
      ext; change (unpinCol a b hab false c1).1 / 2 = v.1
      have hval := congrArg Fin.val hc1; simp only [colOf] at hval; rw [hval]; omega
    have hmod1 : (⟨(unpinCol a b hab false c1).1 % 2, by omega⟩ : Fin 2) = 1 := by
      ext; change (unpinCol a b hab false c1).1 % 2 = 1
      have hval := congrArg Fin.val hc1; simp only [colOf] at hval; rw [hval]; omega
    have h10 : ((1 : Fin 2) == 0) = false := by decide
    rcases eq_or_ne v (edgeFn e).1 with h1 | h1
    · have hne_v : (edgeFn e).2 ≠ v := fun h2 => edge_ne e (Eq.trans h1.symm h2.symm)
      simp only [bmatM, pinnedM, pinnedMatrixAt, rigidityMatrix, Matrix.of_apply, Matrix.map_apply,
        rigidityEntry, polyPlacement, hnode0, hmod0, hnode1, hmod1, ↓reduceIte, ev1Alg, beq_iff_eq]
      simp [h1.symm, hne_v]
      ring
    · have h2 : v = (edgeFn e).2 := by
        simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, edgeOf, Bool.or_eq_true,
          beq_iff_eq] at he
        rcases he with h | h
        · exact absurd h.symm h1
        · exact h.symm
      simp only [bmatM, pinnedM, pinnedMatrixAt, rigidityMatrix, Matrix.of_apply, Matrix.map_apply,
        rigidityEntry, polyPlacement, hnode0, hmod0, hnode1, hmod1, ↓reduceIte, ev1Alg, beq_iff_eq]
      simp [h1, h1.symm, h2.symm]
      ring
  · simp only [mtopM, he, ↓reduceIte]
    rw [amatM_zero_v v a b hab e he c0 (Or.inl hc0), amatM_zero_v v a b hab e he c1 (Or.inr hc1)]
    ring

private theorem svAlg_pinnedM_split (v a b : V) (hab : a ≠ b) (e : E) (c : Fin 17) :
    svAlg v (pinnedM a b hab e c) =
      Polynomial.C (amatM v a b hab e c) + Polynomial.X * Polynomial.C (bmatM v a b hab e c) := by
  have hsplit : ∀ i j : Fin 10 × Fin 2, svAlg v (X i - X j : R0Poly) =
      Polynomial.C (ev0Alg v (X i - X j)) + Polynomial.X * Polynomial.C (ev1Alg v (X i - X j)) := by
    intro i j
    by_cases hi : i.1 = v <;> by_cases hj : j.1 = v <;>
      (simp only [svAlg, ev0Alg, ev1Alg, map_sub, aeval_X, hi, hj, ↓reduceIte, map_zero]; ring)
  dsimp [amatM, bmatM, pinnedM, pinnedMatrixAt, rigidityMatrix, Matrix.of_apply, rigidityEntry, polyPlacement]
  split_ifs
  · exact hsplit _ _
  · exact hsplit _ _
  · exact hsplit _ _
  · exact hsplit _ _
  · simp

private theorem det_svAlg_coeff_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (sv : R →+* Polynomial R) (S : Finset ι)
    (M A B Mtop : Matrix ι ι R)
    (hsplit : ∀ i j, sv (M i j) = Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j))
    (hb0 : ∀ i ∉ S, ∀ j, B i j = 0)
    (hmtop : ∀ i j, Mtop i j = if i ∈ S then B i j else A i j)
    (d : ℕ) (hd : S.card ≤ d) :
    (sv M.det).coeff d = if d = S.card then Mtop.det else 0 := by
  have hdetS : sv M.det = (M.map sv).det := RingHom.map_det sv M
  rw [hdetS, Matrix.det_apply, Polynomial.finsetSum_coeff]
  have hcoeff_smul : (∑ σ : Equiv.Perm ι,
      (Equiv.Perm.sign σ • ∏ i : ι, M.map sv (σ i) i).coeff d) =
      ∑ σ : Equiv.Perm ι,
        (Equiv.Perm.sign σ : ℤ) • (∏ i : ι, sv (M (σ i) i)).coeff d := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
    rfl
  rw [hcoeff_smul]
  have hperm : ∀ σ : Equiv.Perm ι,
      (∏ i : ι, sv (M (σ i) i)).coeff d =
        if d = S.card then ∏ i : ι, Mtop (σ i) i else 0 := by
    intro σ
    have hp := prod_linear_poly_coeff Finset.univ (fun i => sv (M (σ i) i))
      (fun i => σ i ∈ S)
      (fun i _ hi => ⟨A (σ i) i, by rw [hsplit, hb0 (σ i) hi i]; simp⟩)
      (fun i _ _ => ⟨A (σ i) i, B (σ i) i, hsplit _ _⟩)
    have hcard_eq : (Finset.univ.filter fun i : ι => σ i ∈ S).card = S.card :=
      Finset.card_bij (fun i _ => σ i)
        (fun i hi => by simpa using hi)
        (fun i1 i2 _ _ h => σ.injective h)
        (fun e he => ⟨σ⁻¹ e, by simp [he], by simp⟩)
    by_cases hds : d = S.card
    · subst hds
      simp only [↓reduceIte]
      rw [← hcard_eq, hp.2]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : σ i ∈ S
      · simp [hmtop (σ i) i, hi, hsplit]
      · simp [hmtop (σ i) i, hi, hsplit, hb0 (σ i) hi i]
    · simp only [hds, ↓reduceIte]
      exact hp.1 d (by omega)
  by_cases hds : d = S.card
  · subst hds
    simp only [↓reduceIte]
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [hperm σ, ↓reduceIte, Units.smul_def]
  · simp only [hds, ↓reduceIte]
    refine Finset.sum_eq_zero fun σ _ => ?_
    simp only [hperm σ, hds, ↓reduceIte, smul_zero]

private theorem svAlg_pinnedDet_coeff_ge_zero (v a b : V) (hab : a ≠ b) (hav : a ≠ v) (hbv : b ≠ v) :
    ∀ d, deg v ≤ d →
      (svAlg v (pinnedMatrixAt a b hab false polyPlacement).det).coeff d = 0 := by
  intro d hd
  change ((svAlg v).toRingHom (pinnedM a b hab).det).coeff d = 0
  rw [det_svAlg_coeff_eq (svAlg v).toRingHom (incEdges v) (pinnedM a b hab) (amatM v a b hab)
    (bmatM v a b hab) (mtopM v a b hab) (svAlg_pinnedM_split v a b hab) (bmatM_zero v a b hab)
    (fun _ _ => rfl) d hd]
  split_ifs
  · exact mtopM_det_eq_zero v a b hab hav hbv
  · rfl

/-- For any vertex `v : V` and every monomial `m` of `F_poly`, `m (v, 0) + m (v, 1) ≤ deg v - 1`.
    Proved directly via vertex-`v` scaling and the kernel vector `(X (v, 1), -X (v, 0))` at `t^{deg v}`. -/
theorem F_poly_blockDeg_le (v : V) :
    ∀ m ∈ F_poly.support, m (v, 0) + m (v, 1) ≤ deg v - 1 := by
  let a : V := if v = 1 then 0 else 1
  let b : V := if v = 1 then 3 else if v = 3 then 2 else 3
  have hab : a ≠ b := by fin_cases v <;> decide
  have hav : a ≠ v := by fin_cases v <;> decide
  have hbv : b ≠ v := by fin_cases v <;> decide
  have hSM_zero := svAlg_pinnedDet_coeff_ge_zero v a b hab hav hbv
  obtain ⟨sgn, hM_tie⟩ := pinnedDet_eq_tieDown_F a b hab false
  simp only [Bool.false_eq_true, ↓reduceIte] at hM_tie
  have hS_tie : svAlg v (pinnedMatrixAt a b hab false polyPlacement).det =
      Polynomial.C ((sgn : R0Poly) * (X (b, 0) - X (a, 0))) * svAlg v F_poly := by
    have h := congr_arg (svAlg v) hM_tie
    have hL : svAlg v ((sgn : R0Poly) * (X (b, 0) - X (a, 0))) =
        Polynomial.C ((sgn : R0Poly) * (X (b, 0) - X (a, 0))) := by
      have ha : (a, (0 : Fin 2)).1 ≠ v := hav
      have hb : (b, (0 : Fin 2)).1 ≠ v := hbv
      simp [svAlg, map_mul, map_sub, ha, hb]
    rw [h, map_mul, hL]
  have hL_ne : (sgn : R0Poly) * (X (b, 0) - X (a, 0)) ≠ 0 := by
    intro h0
    rcases mul_eq_zero.1 h0 with hs | hba
    · rcases Int.units_eq_one_or sgn with h | h <;> simp [h] at hs
    · have hev := congr_arg (eval fun x => if x = (b, 0) then (1 : ℤ) else 0) hba
      have hne : (a, (0 : Fin 2)) ≠ (b, 0) := fun h => hab (congrArg Prod.fst h)
      rw [map_sub, eval_X, eval_X] at hev
      simp [hne] at hev
  intro m hm
  have hm0 : F_poly.coeff m ≠ 0 := mem_support_iff.1 hm
  by_contra hgt
  have hdeg : deg v ≤ m (v, 0) + m (v, 1) := by omega
  have h0 := hSM_zero (m (v, 0) + m (v, 1)) hdeg
  rw [hS_tie, Polynomial.coeff_C_mul, mul_eq_zero] at h0
  rcases h0 with hL0 | hSF0
  · exact hL_ne hL0
  · have hcm := congr_arg (fun q : R0Poly => q.coeff m) hSF0
    rw [svAlg_coeff] at hcm
    simp only [↓reduceIte] at hcm
    exact hm0 hcm

/-- Multidegree of vertex `v` in `Fh_poly`: `deg v - 1` (`3` on `{1,3,5,7}`, `2` on `{0,2,4,6,8,9}`). -/
def blockDeg (v : V) : ℕ := deg v - 1

theorem blockDeg_spec (v : V) : blockDeg v = if v ∈ anchors then 3 else 2 := by
  dsimp [blockDeg]; rw [deg_spec]; split_ifs <;> omega

theorem sum_blockDeg : ∑ v : V, blockDeg v = 24 := by
  simp only [blockDeg_spec]
  decide

/-- Lift exponent `(Fin 10 × Fin 2 →₀ ℕ)` to `(Fin 10 × Fin 3 →₀ ℕ)` with homogenizing exponent on `(v, 2)`. -/
noncomputable def homogExp (m : Fin 10 × Fin 2 →₀ ℕ) : Fin 10 × Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun (v, c) =>
    match c with
    | 0 => m (v, 0)
    | 1 => m (v, 1)
    | 2 => blockDeg v - (m (v, 0) + m (v, 1))

theorem homogExp_apply_0 (m : Fin 10 × Fin 2 →₀ ℕ) (v : V) : homogExp m (v, 0) = m (v, 0) := rfl
theorem homogExp_apply_1 (m : Fin 10 × Fin 2 →₀ ℕ) (v : V) : homogExp m (v, 1) = m (v, 1) := rfl
theorem homogExp_apply_2 (m : Fin 10 × Fin 2 →₀ ℕ) (v : V) :
    homogExp m (v, 2) = blockDeg v - (m (v, 0) + m (v, 1)) := rfl

theorem homogExp_inj : Function.Injective homogExp := by
  intro m1 m2 h
  ext ⟨v, c⟩
  rcases (by omega : c.1 = 0 ∨ c.1 = 1) with hc | hc
  · have hc0 : c = 0 := Fin.ext hc
    rw [hc0]; exact congrArg (fun f => f (v, 0)) h
  · have hc1 : c = 1 := Fin.ext hc
    rw [hc1]; exact congrArg (fun f => f (v, 1)) h

/-- Multihomogeneous pure condition `Fh_poly : MvPolynomial (Fin 10 × Fin 3) ℤ` of degree 24. -/
noncomputable def Fh_poly : MvPolynomial (Fin 10 × Fin 3) ℤ :=
  ∑ m ∈ F_poly.support, monomial (homogExp m) (F_poly.coeff m)

abbrev HomogPlacement (R : Type*) := Fin 10 → Fin 3 → R

noncomputable def evalFh {R : Type*} [CommRing R] (P : HomogPlacement R) : R :=
  aeval (Function.uncurry P) Fh_poly

theorem coeff_Fh_poly (n : Fin 10 × Fin 3 →₀ ℕ) :
    Fh_poly.coeff n = if ∃ m ∈ F_poly.support, homogExp m = n then
      F_poly.coeff (homogExp.invFun n) else 0 := by
  classical
  dsimp [Fh_poly]
  rw [MvPolynomial.coeff_sum]
  by_cases h : ∃ m ∈ F_poly.support, homogExp m = n
  · rcases h with ⟨m, hm, rfl⟩
    have hex : ∃ m' ∈ F_poly.support, homogExp m' = homogExp m := ⟨m, hm, rfl⟩
    simp only [hex, ↓reduceIte]
    rw [Finset.sum_eq_single m]
    · simp only [coeff_monomial, ↓reduceIte]
      rw [Function.leftInverse_invFun homogExp_inj m]
    · intro b _ hb
      have hne : homogExp b ≠ homogExp m := fun heq => hb (homogExp_inj heq)
      simp [coeff_monomial, hne]
    · intro hnot; exact absurd hm hnot
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro b hb
    have hne : homogExp b ≠ n := fun heq => h ⟨b, hb, heq⟩
    simp [coeff_monomial, hne]

theorem Fh_poly_multihomog :
    ∀ n ∈ Fh_poly.support, ∀ v : V, n (v, 0) + n (v, 1) + n (v, 2) = blockDeg v := by
  classical
  intro n hn v
  have hn0 : Fh_poly.coeff n ≠ 0 := mem_support_iff.1 hn
  rw [coeff_Fh_poly] at hn0
  split_ifs at hn0 with h
  · rcases h with ⟨m, hm, rfl⟩
    have hle : m (v, 0) + m (v, 1) ≤ blockDeg v := F_poly_blockDeg_le v m hm
    simp [homogExp_apply_0, homogExp_apply_1, homogExp_apply_2]
    omega
  · exact absurd rfl hn0

theorem Fh_poly_isHomogeneous : Fh_poly.IsHomogeneous 24 := by
  intro n hn
  have hsupp : n ∈ Fh_poly.support := mem_support_iff.2 hn
  change (Finsupp.weight 1 n) = 24
  simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]
  have hsub : (∑ i ∈ n.support, n i) = ∑ i : Fin 10 × Fin 3, n i :=
    Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => Finsupp.notMem_support_iff.1 hx)
  rw [hsub, Fintype.sum_prod_type]
  calc
    ∑ v : V, ∑ c : Fin 3, n (v, c)
        = ∑ v : V, (n (v, 0) + n (v, 1) + n (v, 2)) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          simp [Fin.sum_univ_three, add_assoc]
    _ = ∑ v : V, blockDeg v :=
          Finset.sum_congr rfl fun v _ => Fh_poly_multihomog n hsupp v
    _ = 24 := sum_blockDeg

theorem evalFh_lift_one {R : Type*} [CommRing R] (P : Placement R) :
    evalFh (fun v => ![(P v).1, (P v).2, 1]) = evalF P := by
  dsimp [evalFh, evalF, Fh_poly]
  rw [map_sum]
  conv_rhs => rw [← F_poly.support_sum_monomial_coeff, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [aeval_monomial, eq_intCast]
  congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp [Fin.prod_univ_two, Fin.prod_univ_three, homogExp_apply_0, homogExp_apply_1, homogExp_apply_2,
    coordVec]

theorem evalFh_scale_vertex {R : Type*} [CommRing R] (z : V → R) (P : HomogPlacement R) :
    evalFh (fun v => z v • P v) = (∏ v : V, z v ^ blockDeg v) * evalFh P := by
  dsimp [evalFh]
  conv_lhs => rw [← Fh_poly.support_sum_monomial_coeff, map_sum]
  conv_rhs => rw [← Fh_poly.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [aeval_monomial, eq_intCast]
  have hprod : (Finsupp.prod n fun vc k => (Function.uncurry (fun v => z v • P v) vc) ^ k) =
      (∏ v : V, z v ^ blockDeg v) * Finsupp.prod n fun vc k => (Function.uncurry P vc) ^ k := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hdeg := Fh_poly_multihomog n hn v
    simp only [Fin.prod_univ_three, Function.uncurry_apply_pair, Pi.smul_apply, smul_eq_mul, mul_pow]
    calc
      (z v ^ n (v, 0) * P v 0 ^ n (v, 0)) * (z v ^ n (v, 1) * P v 1 ^ n (v, 1)) *
          (z v ^ n (v, 2) * P v 2 ^ n (v, 2))
          = z v ^ (n (v, 0) + n (v, 1) + n (v, 2)) *
              (P v 0 ^ n (v, 0) * P v 1 ^ n (v, 1) * P v 2 ^ n (v, 2)) := by
            simp only [pow_add]; ring
      _ = z v ^ blockDeg v * (P v 0 ^ n (v, 0) * P v 1 ^ n (v, 1) * P v 2 ^ n (v, 2)) := by
            rw [hdeg]
  rw [hprod]
  ring

theorem evalFh_eq_prod_mul_evalF {K : Type*} [Field K] (P : HomogPlacement K)
    (hz : ∀ v : V, P v 2 ≠ 0) :
    evalFh P = (∏ v : V, P v 2 ^ blockDeg v) *
      evalF (fun v => (P v 0 / P v 2, P v 1 / P v 2)) := by
  have h1 : P = fun v => P v 2 • ![P v 0 / P v 2, P v 1 / P v 2, 1] := by
    funext v i
    fin_cases i <;> simp [mul_div_cancel₀ _ (hz v)]
  conv_lhs => rw [h1, evalFh_scale_vertex]
  rw [evalFh_lift_one (fun v => (P v 0 / P v 2, P v 1 / P v 2))]

end MultidegreeAndHomogenization

section ProjectiveStresses

/-- 3D cross product in `Fin 3 → R`. -/
def cross3 {R : Type*} [CommRing R] (u w : Fin 3 → R) : Fin 3 → R :=
  ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0]

theorem cross3_self {R : Type*} [CommRing R] (u : Fin 3 → R) : cross3 u u = 0 := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

theorem cross3_antisymm {R : Type*} [CommRing R] (u w : Fin 3 → R) : cross3 u w = -cross3 w u := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

theorem cross3_dot_eq_det {R : Type*} [CommRing R] (a b c : Fin 3 → R) :
    a ⬝ᵥ cross3 b c = (Matrix.of ![a, b, c]).det := by
  rw [Matrix.det_fin_three]
  simp [cross3, dotProduct, Fin.sum_univ_three]
  ring

theorem cross3_mulVec_eq {R : Type*} [CommRing R] (T : Matrix (Fin 3) (Fin 3) R)
    (u w : Fin 3 → R) :
    cross3 (T *ᵥ u) (T *ᵥ w) = T.adjugateᵀ *ᵥ cross3 u w := by
  ext i
  fin_cases i <;>
    simp [cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.adjugate_apply, Matrix.updateRow_apply, Matrix.det_fin_three] <;>
    ring

/-- Projective equilibrium stress space in `ℝ³` (or `K³`):
    `∑_{j : ij ∈ E} σ_{ij} (p̂_i × p̂_j) = 0` at every vertex `i`. -/
noncomputable def ProjStressSpace {K : Type*} [Field K] (P : HomogPlacement K) :
    Submodule K (E → K) where
  carrier := {σ | ∀ v : V, (∑ e : E,
    if (edgeFn e).1 = v then σ e • cross3 (P v) (P (edgeFn e).2)
    else if (edgeFn e).2 = v then σ e • cross3 (P v) (P (edgeFn e).1)
    else 0) = 0}
  zero_mem' := fun v => by simp
  add_mem' := by
    intro a b ha hb v
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
    have hsum : (∑ e : E,
        if (edgeFn e).1 = v then (a e + b e) • cross3 (P v) (P (edgeFn e).2)
        else if (edgeFn e).2 = v then (a e + b e) • cross3 (P v) (P (edgeFn e).1)
        else 0) =
        (∑ e : E,
          if (edgeFn e).1 = v then a e • cross3 (P v) (P (edgeFn e).2)
          else if (edgeFn e).2 = v then a e • cross3 (P v) (P (edgeFn e).1)
          else 0) +
        (∑ e : E,
          if (edgeFn e).1 = v then b e • cross3 (P v) (P (edgeFn e).2)
          else if (edgeFn e).2 = v then b e • cross3 (P v) (P (edgeFn e).1)
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> simp [add_smul]
    rw [hsum, ha v, hb v, add_zero]
  smul_mem' := by
    intro c a ha v
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at ha ⊢
    have hsum : (∑ e : E,
        if (edgeFn e).1 = v then (c * a e) • cross3 (P v) (P (edgeFn e).2)
        else if (edgeFn e).2 = v then (c * a e) • cross3 (P v) (P (edgeFn e).1)
        else 0) =
        c • ∑ e : E,
          if (edgeFn e).1 = v then a e • cross3 (P v) (P (edgeFn e).2)
          else if (edgeFn e).2 = v then a e • cross3 (P v) (P (edgeFn e).1)
          else 0 := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> simp [mul_smul]
    rw [hsum, ha v, smul_zero]

theorem mem_projStressSpace_iff {K : Type*} [Field K] (P : HomogPlacement K) (σ : E → K) :
    σ ∈ ProjStressSpace P ↔
      ∀ v : V, (∑ e : E,
        if (edgeFn e).1 = v then σ e • cross3 (P v) (P (edgeFn e).2)
        else if (edgeFn e).2 = v then σ e • cross3 (P v) (P (edgeFn e).1)
        else 0) = 0 := Iff.rfl

theorem projStressSpace_gl3_eq {K : Type*} [Field K] (T : Matrix (Fin 3) (Fin 3) K)
    (hT : T.det ≠ 0) (P : HomogPlacement K) :
    ProjStressSpace (fun v => T *ᵥ P v) = ProjStressSpace P := by
  ext σ
  simp only [mem_projStressSpace_iff]
  refine forall_congr' fun v => ?_
  have hsum : (∑ e : E,
      if (edgeFn e).1 = v then σ e • cross3 (T *ᵥ P v) (T *ᵥ P (edgeFn e).2)
      else if (edgeFn e).2 = v then σ e • cross3 (T *ᵥ P v) (T *ᵥ P (edgeFn e).1)
      else 0) =
      T.adjugateᵀ *ᵥ (∑ e : E,
        if (edgeFn e).1 = v then σ e • cross3 (P v) (P (edgeFn e).2)
        else if (edgeFn e).2 = v then σ e • cross3 (P v) (P (edgeFn e).1)
        else 0) := by
    conv_rhs => rw [← Matrix.mulVecLin_apply, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp [cross3_mulVec_eq, ← Matrix.mulVec_transpose]
  rw [hsum]
  constructor
  · intro h
    have h1 := congrArg (Tᵀ *ᵥ ·) h
    simp only [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.adjugate_mul,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero, smul_eq_zero] at h1
    exact h1.resolve_left hT
  · intro h
    rw [h, Matrix.mulVec_zero]

/-- Linear isomorphism `ProjStressSpace P ≃ₗ[K] StressSpaceK P_aff` sending `σ e ↦ (z_i z_j) * σ e`
    whenever `∀ v, P v 2 ≠ 0`, preserving exact edge support. -/
noncomputable def projective_stress_iso {K : Type*} [Field K] (P : HomogPlacement K)
    (hz : ∀ v : V, P v 2 ≠ 0) :
    ProjStressSpace P ≃ₗ[K] StressSpaceK (fun v => (P v 0 / P v 2, P v 1 / P v 2)) := by
  let P_aff : Placement K := fun v => (P v 0 / P v 2, P v 1 / P v 2)
  have hmem_iff : ∀ σ : E → K, σ ∈ ProjStressSpace P ↔
      (fun e => (P (edgeFn e).1 2 * P (edgeFn e).2 2) * σ e) ∈ StressSpaceK P_aff := by
    intro σ
    rw [mem_projStressSpace_iff, mem_stressSpaceK_iff]
    have hed1 : ∀ v e,
        (if (edgeOf e).1 = v then (P (edgeFn e).1 2 * P (edgeFn e).2 2 * σ e) * ((P_aff (edgeOf e).2).1 - (P_aff v).1)
         else if (edgeOf e).2 = v then (P (edgeFn e).1 2 * P (edgeFn e).2 2 * σ e) * ((P_aff (edgeOf e).1).1 - (P_aff v).1)
         else 0) =
        (if (edgeFn e).1 = v then σ e • cross3 (P v) (P (edgeFn e).2)
         else if (edgeFn e).2 = v then σ e • cross3 (P v) (P (edgeFn e).1)
         else 0) 1 := by
      intro v e
      rcases eq_or_ne (edgeFn e).1 v with h1 | h1 <;> rcases eq_or_ne (edgeFn e).2 v with h2 | h2
      · exact absurd (h1.trans h2.symm) (edge_ne e)
      · have hzv := hz v; have hz2 := hz (edgeFn e).2
        simp [edgeOf, h1, P_aff, cross3]; field_simp [hzv, hz2]
      · have hzv := hz v; have hz1 := hz (edgeFn e).1
        simp [edgeOf, h1, h2, P_aff, cross3]; field_simp [hzv, hz1]
      · simp [edgeOf, h1, h2]
    have hed0 : ∀ v e,
        -(if (edgeOf e).1 = v then (P (edgeFn e).1 2 * P (edgeFn e).2 2 * σ e) * ((P_aff (edgeOf e).2).2 - (P_aff v).2)
          else if (edgeOf e).2 = v then (P (edgeFn e).1 2 * P (edgeFn e).2 2 * σ e) * ((P_aff (edgeOf e).1).2 - (P_aff v).2)
          else 0) =
        (if (edgeFn e).1 = v then σ e • cross3 (P v) (P (edgeFn e).2)
         else if (edgeFn e).2 = v then σ e • cross3 (P v) (P (edgeFn e).1)
         else 0) 0 := by
      intro v e
      rcases eq_or_ne (edgeFn e).1 v with h1 | h1 <;> rcases eq_or_ne (edgeFn e).2 v with h2 | h2
      · exact absurd (h1.trans h2.symm) (edge_ne e)
      · have hzv := hz v; have hz2 := hz (edgeFn e).2
        simp [edgeOf, h1, P_aff, cross3]; field_simp [hzv, hz2]; ring
      · have hzv := hz v; have hz1 := hz (edgeFn e).1
        simp [edgeOf, h1, h2, P_aff, cross3]; field_simp [hzv, hz1]; ring
      · simp [edgeOf, h1, h2]
    constructor
    · intro h v
      have hv0 := congrFun (h v) 0
      have hv1 := congrFun (h v) 1
      simp only [Finset.sum_apply, Pi.zero_apply] at hv0 hv1
      constructor
      · refine Eq.trans (Finset.sum_congr rfl fun e _ => hed1 v e) hv1
      · rw [← neg_eq_zero]
        refine Eq.trans ?_ hv0
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ => hed0 v e
    · intro h v
      obtain ⟨hx, hy⟩ := h v
      ext k
      fin_cases k
      · simp only [Finset.sum_apply, Pi.zero_apply]
        refine Eq.trans (Finset.sum_congr rfl fun e _ => (hed0 v e).symm) ?_
        rw [Finset.sum_neg_distrib, hy, neg_zero]
      · simp only [Finset.sum_apply, Pi.zero_apply]
        refine Eq.trans (Finset.sum_congr rfl fun e _ => (hed1 v e).symm) hx
      · simp only [Finset.sum_apply, Pi.zero_apply]
        have h3eq : (∑ e : E,
            (if (edgeFn e).1 = v then σ e • cross3 (P v) (P (edgeFn e).2)
             else if (edgeFn e).2 = v then σ e • cross3 (P v) (P (edgeFn e).1)
             else 0) 2) =
            (P_aff v).1 * (∑ e : E,
              if (edgeOf e).1 = v then (P (edgeFn e).1 2 * P (edgeFn e).2 2 * σ e) * ((P_aff (edgeOf e).2).2 - (P_aff v).2)
              else if (edgeOf e).2 = v then (P (edgeFn e).1 2 * P (edgeFn e).2 2 * σ e) * ((P_aff (edgeOf e).1).2 - (P_aff v).2)
              else 0) -
            (P_aff v).2 * (∑ e : E,
              if (edgeOf e).1 = v then (P (edgeFn e).1 2 * P (edgeFn e).2 2 * σ e) * ((P_aff (edgeOf e).2).1 - (P_aff v).1)
              else if (edgeOf e).2 = v then (P (edgeFn e).1 2 * P (edgeFn e).2 2 * σ e) * ((P_aff (edgeOf e).1).1 - (P_aff v).1)
              else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          rcases eq_or_ne (edgeFn e).1 v with h1 | h1 <;> rcases eq_or_ne (edgeFn e).2 v with h2 | h2
          · exact absurd (h1.trans h2.symm) (edge_ne e)
          · have hzv := hz v; have hz2 := hz (edgeFn e).2
            simp [edgeOf, h1, P_aff, cross3]; field_simp [hzv, hz2]; ring
          · have hzv := hz v; have hz1 := hz (edgeFn e).1
            simp [edgeOf, h1, h2, P_aff, cross3]; field_simp [hzv, hz1]; ring
          · simp [edgeOf, h1, h2]
        exact (by rw [h3eq, hx, hy, mul_zero, mul_zero, sub_zero] : (∑ e : E,
            (if (edgeFn e).1 = v then σ e • cross3 (P v) (P (edgeFn e).2)
             else if (edgeFn e).2 = v then σ e • cross3 (P v) (P (edgeFn e).1)
             else 0) 2) = 0)
  refine
    { toFun := fun ⟨σ, hσ⟩ => ⟨fun e => (P (edgeFn e).1 2 * P (edgeFn e).2 2) * σ e, (hmem_iff σ).1 hσ⟩
      map_add' := fun a b => by ext e; simp [mul_add]
      map_smul' := fun c a => by ext e; simp; ring
      invFun := fun ⟨s, hs⟩ =>
        ⟨fun e => s e / (P (edgeFn e).1 2 * P (edgeFn e).2 2), (hmem_iff _).2 (by
          have heq : (fun e => (P (edgeFn e).1 2 * P (edgeFn e).2 2) *
              (s e / (P (edgeFn e).1 2 * P (edgeFn e).2 2))) = s := by
            ext e
            exact mul_div_cancel₀ _ (mul_ne_zero (hz _) (hz _))
          rw [heq]
          exact hs)⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        ext e
        have hnz : P (edgeFn e).1 2 * P (edgeFn e).2 2 ≠ 0 := mul_ne_zero (hz _) (hz _)
        simp [mul_div_cancel_left₀ _ hnz]
      right_inv := fun ⟨s, hs⟩ => by
        ext e
        have hnz : P (edgeFn e).1 2 * P (edgeFn e).2 2 ≠ 0 := mul_ne_zero (hz _) (hz _)
        simp [mul_div_cancel₀ _ hnz] }

section GL3Covariance

private def colEquiv : V × Fin 2 ≃ Fin 20 where
  toFun p := colOf p.1 p.2
  invFun x := (⟨x.1 / 2, by omega⟩, ⟨x.1 % 2, by omega⟩)
  left_inv := fun ⟨u, i⟩ => by ext <;> simp [colOf] <;> omega
  right_inv := fun x => by ext; simp [colOf]; omega

private theorem colOf_div (u : V) (i : Fin 2) : (⟨(colOf u i).1 / 2, by omega⟩ : V) = u := by
  ext; simp [colOf]; omega

private theorem colOf_mod (u : V) (i : Fin 2) : (⟨(colOf u i).1 % 2, by omega⟩ : Fin 2) = i := by
  ext; simp [colOf]; omega

private theorem colOf_eq_iff (u : V) (i : Fin 2) (c : Fin 20) :
    colOf u i = c ↔ u = ⟨c.1 / 2, by omega⟩ ∧ i = ⟨c.1 % 2, by omega⟩ := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [colOf] at hv
    exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
  · rintro ⟨hu, hi⟩
    have h1 := congrArg Fin.val hu
    have h2 := congrArg Fin.val hi
    exact Fin.ext (by simp [colOf] at h1 h2 ⊢; omega)

private noncomputable def vertexBlockMatrix {R : Type*} [CommRing R] (v : V)
    (B : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 20) (Fin 20) R :=
  Matrix.of fun r c =>
    let vr : V := ⟨r.1 / 2, by omega⟩
    let cr : Fin 2 := ⟨r.1 % 2, by omega⟩
    let vc : V := ⟨c.1 / 2, by omega⟩
    let cc : Fin 2 := ⟨c.1 % 2, by omega⟩
    if vr = v ∧ vc = v then B cr cc else if r = c then 1 else 0

private theorem det_vertexBlockMatrix {R : Type*} [CommRing R] (v : V)
    (B : Matrix (Fin 2) (Fin 2) R) :
    (vertexBlockMatrix v B).det = B.det := by
  let unpin18 : Fin 18 → Fin 20 := fun i =>
    if i.1 < 2 * v.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 2, by omega⟩
  have hunpin18_inj : Function.Injective unpin18 := by
    intro i j h
    dsimp only [unpin18] at h
    split_ifs at h with hi hj hj
    · exact Fin.ext (by simpa using congrArg Fin.val h)
    · have hv := congrArg Fin.val h; simp at hv; omega
    · have hv := congrArg Fin.val h; simp at hv; omega
    · have hv := congrArg Fin.val h; simp at hv; exact Fin.ext (by omega)
  have hdisj : ∀ (c : Fin 2) (i : Fin 18), colOf v c ≠ unpin18 i := by
    intro c i h
    dsimp only [colOf, unpin18] at h
    split_ifs at h with hi
    · have hv := congrArg Fin.val h; simp at hv; omega
    · have hv := congrArg Fin.val h; simp at hv; omega
  have hunpin_div : ∀ i : Fin 18, (⟨(unpin18 i).1 / 2, by omega⟩ : V) ≠ v := by
    intro i h
    have hv := congrArg Fin.val h
    change (unpin18 i).1 / 2 = v.1 at hv
    dsimp only [unpin18] at hv
    split_ifs at hv <;> simp at hv <;> omega
  let e : Fin 2 ⊕ Fin 18 ≃ Fin 20 := by
    let f : Fin 2 ⊕ Fin 18 → Fin 20 := fun x => match x with
      | Sum.inl c => colOf v c
      | Sum.inr i => unpin18 i
    refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨?_, by simp⟩)
    intro x y h
    rcases x with c1 | i1 <;> rcases y with c2 | i2
    · congr 1
      have hv := congrArg Fin.val h
      simp only [f, colOf] at hv
      exact Fin.ext (by omega)
    · exact absurd h (hdisj c1 i2)
    · exact absurd h.symm (hdisj c2 i1)
    · congr 1; exact hunpin18_inj h
  have he_inl : ∀ c, e (Sum.inl c) = colOf v c := fun _ => rfl
  have he_inr : ∀ i, e (Sum.inr i) = unpin18 i := fun _ => rfl
  have heq : (vertexBlockMatrix v B).submatrix e e =
      Matrix.fromBlocks B 0 0 (1 : Matrix (Fin 18) (Fin 18) R) := by
    ext (c1 | i1) (c2 | i2)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, he_inl, vertexBlockMatrix,
        Matrix.of_apply, colOf_div, colOf_mod, and_self, ↓reduceIte]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, he_inl, he_inr, vertexBlockMatrix,
        Matrix.of_apply, Matrix.zero_apply, colOf_div, hunpin_div i2]
      simp [hdisj c1 i2]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, he_inl, he_inr, vertexBlockMatrix,
        Matrix.of_apply, Matrix.zero_apply, (hdisj c2 i1).symm, hunpin_div i1, false_and, ↓reduceIte]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, he_inr,
        vertexBlockMatrix, Matrix.of_apply, hunpin_div i1, false_and, ↓reduceIte,
        hunpin18_inj.eq_iff]
  rw [← Matrix.det_submatrix_equiv_self e, heq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

private noncomputable def cBlk {K : Type*} [Field K] (T : Matrix (Fin 3) (Fin 3) K)
    (P : HomogPlacement K) (v : V) : Matrix (Fin 2) (Fin 2) K :=
  let Qv := T *ᵥ P v
  !![(T 0 0 * Qv 2 - T 2 0 * Qv 0) / P v 2, (T 1 0 * Qv 2 - T 2 0 * Qv 1) / P v 2;
     (T 0 1 * Qv 2 - T 2 1 * Qv 0) / P v 2, (T 1 1 * Qv 2 - T 2 1 * Qv 1) / P v 2]

private theorem cBlk_det {K : Type*} [Field K] (T : Matrix (Fin 3) (Fin 3) K)
    (P : HomogPlacement K) (v : V) (hzv : P v 2 ≠ 0) :
    (cBlk T P v).det = ((T *ᵥ P v) 2 / P v 2) * T.det := by
  rw [cBlk, Matrix.det_fin_two_of, Matrix.det_fin_three]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  field_simp [hzv]
  ring

private theorem cBlk_inv {K : Type*} [Field K] (T : Matrix (Fin 3) (Fin 3) K)
    (P : HomogPlacement K) (v : V) (_hT : T.det ≠ 0) (hzv : P v 2 ≠ 0)
    (_hz'v : (T *ᵥ P v) 2 ≠ 0) :
    (cBlk T P v)⁻¹ =
      (((T *ᵥ P v) 2 / P v 2 * T.det)⁻¹) •
        !![(T 1 1 * (T *ᵥ P v) 2 - T 2 1 * (T *ᵥ P v) 1) / P v 2,
           -((T 1 0 * (T *ᵥ P v) 2 - T 2 0 * (T *ᵥ P v) 1) / P v 2);
           -((T 0 1 * (T *ᵥ P v) 2 - T 2 1 * (T *ᵥ P v) 0) / P v 2),
           (T 0 0 * (T *ᵥ P v) 2 - T 2 0 * (T *ᵥ P v) 0) / P v 2] := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', cBlk_det T P v hzv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cBlk]

private noncomputable def cFull {K : Type*} [Field K] (B : V → Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 20) (Fin 20) K :=
  Matrix.of fun r c =>
    let vr : V := ⟨r.1 / 2, by omega⟩
    let cr : Fin 2 := ⟨r.1 % 2, by omega⟩
    let vc : V := ⟨c.1 / 2, by omega⟩
    let cc : Fin 2 := ⟨c.1 % 2, by omega⟩
    if vr = vc then B vr cr cc else 0

private theorem cFull_mul_inv {K : Type*} [Field K] (B : V → Matrix (Fin 2) (Fin 2) K)
    (hB : ∀ v, (B v).det ≠ 0) :
    cFull (fun v => (B v)⁻¹) * cFull B = 1 ∧ cFull B * cFull (fun v => (B v)⁻¹) = 1 := by
  have helper : ∀ (F G : V → Matrix (Fin 2) (Fin 2) K),
      (∀ v, F v * G v = 1) → cFull F * cFull G = 1 := by
    intro F G hFG
    ext r c
    let vr : V := ⟨r.1 / 2, by omega⟩
    let cr : Fin 2 := ⟨r.1 % 2, by omega⟩
    let vc : V := ⟨c.1 / 2, by omega⟩
    let cc : Fin 2 := ⟨c.1 % 2, by omega⟩
    simp only [Matrix.mul_apply, cFull, Matrix.of_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp colEquiv, Fintype.sum_prod_type]
    have hsum_v : (∑ u : V, ∑ k : Fin 2,
        (if vr = (⟨(colEquiv (u, k)).1 / 2, by omega⟩ : V) then
          F vr cr ⟨(colEquiv (u, k)).1 % 2, by omega⟩ else 0) *
        (if (⟨(colEquiv (u, k)).1 / 2, by omega⟩ : V) = vc then
          G ⟨(colEquiv (u, k)).1 / 2, by omega⟩ ⟨(colEquiv (u, k)).1 % 2, by omega⟩ cc else 0)) =
        if vr = vc then ∑ k : Fin 2, F vr cr k * G vr k cc else 0 := by
      split_ifs with hvc
      · rw [Finset.sum_eq_single vr]
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp [colEquiv, colOf_div, colOf_mod, hvc]
        · intro u _ huv
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [colEquiv, colOf_div, huv.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun k _ => ?_
        by_cases hu : u = vc
        · simp [colEquiv, colOf_div, hu, hvc]
        · simp [colEquiv, colOf_div, hu]
    rw [hsum_v]
    by_cases hvc : vr = vc
    · have hrc := congr_fun (congr_fun (hFG vr) cr) cc
      have hr_eq : (r = c) ↔ (cr = cc) := by
        constructor
        · intro hr; subst hr; rfl
        · intro hcr
          have hv_eq := congrArg Fin.val hvc
          have hc_eq := congrArg Fin.val hcr
          simp only [vr, vc, cr, cc] at hv_eq hc_eq
          exact Fin.ext (by omega)
      simp only [hvc, ↓reduceIte]
      by_cases hcr : cr = cc
      · have hrc' : r = c := hr_eq.2 hcr
        simp only [hrc', ↓reduceIte]
        rw [← hvc]
        simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hcr] using hrc
      · have hrc' : r ≠ c := fun h => hcr (hr_eq.1 h)
        simp only [hrc', ↓reduceIte]
        rw [← hvc]
        simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hcr] using hrc
    · have hrc : r ≠ c := fun h => hvc (by subst h; rfl)
      simp [hvc, hrc]
  refine ⟨helper _ _ fun v => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hB v)),
          helper _ _ fun v => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hB v))⟩

private theorem cFull_det {K : Type*} [Field K] (B : V → Matrix (Fin 2) (Fin 2) K) :
    (cFull B).det = ∏ v : V, (B v).det := by
  let blockPref : ℕ → Matrix (Fin 20) (Fin 20) K := fun k => Matrix.of fun r c =>
    let vr : V := ⟨r.1 / 2, by omega⟩
    let cr : Fin 2 := ⟨r.1 % 2, by omega⟩
    let vc : V := ⟨c.1 / 2, by omega⟩
    let cc : Fin 2 := ⟨c.1 % 2, by omega⟩
    if vr = vc then (if vr.1 < k then B vr cr cc else if cr = cc then 1 else 0) else 0
  have hbp0 : blockPref 0 = 1 := by
    ext r c
    simp only [blockPref, Matrix.of_apply, Matrix.one_apply, Nat.not_lt_zero, ↓reduceIte]
    by_cases hrc : r = c
    · subst hrc; simp
    · have hne : (⟨r.1 / 2, by omega⟩ : V) = ⟨c.1 / 2, by omega⟩ →
          (⟨r.1 % 2, by omega⟩ : Fin 2) = ⟨c.1 % 2, by omega⟩ → r = c := by
        intro h1 h2
        have hv := congrArg Fin.val h1; have hc := congrArg Fin.val h2
        exact Fin.ext (by simp at hv hc; omega)
      split_ifs with hv hc
      · exact absurd (hne hv hc) hrc
      · rfl
      · rfl
  have hbp10 : blockPref 10 = cFull B := by
    ext r c
    have hlt : (⟨r.1 / 2, by omega⟩ : V).1 < 10 := by omega
    simp [blockPref, cFull, hlt]
  have hbp_step : ∀ (k : ℕ) (hk : k < 10),
      blockPref (k + 1) = blockPref k * vertexBlockMatrix ⟨k, hk⟩ (B ⟨k, hk⟩) := by
    intro k hk
    ext r c
    let vr : V := ⟨r.1 / 2, by omega⟩
    let cr : Fin 2 := ⟨r.1 % 2, by omega⟩
    let vc : V := ⟨c.1 / 2, by omega⟩
    let cc : Fin 2 := ⟨c.1 % 2, by omega⟩
    let vk : V := ⟨k, hk⟩
    simp only [Matrix.mul_apply, blockPref, vertexBlockMatrix, Matrix.of_apply]
    rw [← Equiv.sum_comp colEquiv, Fintype.sum_prod_type]
    have hvr : (∑ u : V, ∑ i : Fin 2,
        (if vr = (⟨(colEquiv (u, i)).1 / 2, by omega⟩ : V) then
          if vr.1 < k then B vr cr ⟨(colEquiv (u, i)).1 % 2, by omega⟩
          else if cr = ⟨(colEquiv (u, i)).1 % 2, by omega⟩ then 1 else 0
         else 0) *
        (if (⟨(colEquiv (u, i)).1 / 2, by omega⟩ : V) = vk ∧ vc = vk then
          B vk ⟨(colEquiv (u, i)).1 % 2, by omega⟩ cc
         else if colEquiv (u, i) = c then 1 else 0)) =
        ∑ i : Fin 2,
          (if vr.1 < k then B vr cr i else if cr = i then 1 else 0) *
          (if vr = vk ∧ vc = vk then B vk i cc else if vr = vc ∧ i = cc then 1 else 0) := by
      rw [Finset.sum_eq_single vr]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [colEquiv, Equiv.coe_fn_mk, colOf_div, colOf_mod, ↓reduceIte,
          colOf_eq_iff, vr, vc, cc]
      · intro u _ huv
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [colEquiv, Equiv.coe_fn_mk, colOf_div, huv.symm, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hvr]
    change (if vr = vc then if vr.1 < k + 1 then B vr cr cc else if cr = cc then 1 else 0 else 0) = _
    by_cases hvc : vr = vc
    · rw [hvc]
      by_cases hvk : vc = vk
      · have hvk_le : (vk : ℕ) ≤ k := by simp [vk]
        have hvk_nlt : ¬ (vk : ℕ) < k := by simp [vk]
        simp only [hvk, hvk_le, hvk_nlt, Nat.lt_succ_iff, ↓reduceIte, and_self, Fin.sum_univ_two]
        rcases (by omega : cr = 0 ∨ cr = 1) with hcr0 | hcr1
        · simp [hcr0]
        · simp [hcr1]
      · have hlt_iff : vc.1 < k + 1 ↔ vc.1 < k := by
          have hne : vc.1 ≠ k := fun h => hvk (Fin.ext h)
          omega
        by_cases hlt : vc.1 < k
        · have hlt1 : vc.1 < k + 1 := hlt_iff.2 hlt
          simp only [hvk, hlt, hlt1, ↓reduceIte, false_and, true_and, Fin.sum_univ_two]
          rcases (by omega : cc = 0 ∨ cc = 1) with hcc0 | hcc1
          · simp [hcc0]
          · simp [hcc1]
        · have hlt1 : ¬ vc.1 < k + 1 := fun h => hlt (hlt_iff.1 h)
          simp only [hvk, hlt, hlt1, ↓reduceIte, false_and, true_and, Fin.sum_univ_two]
          rcases (by omega : cc = 0 ∨ cc = 1) with hcc0 | hcc1 <;>
            rcases (by omega : cr = 0 ∨ cr = 1) with hcr0 | hcr1
          · simp [hcc0, hcr0]
          · simp [hcc0, hcr1]
          · simp [hcc1, hcr0]
          · simp [hcc1, hcr1]
    · have hnot : ¬ (vr = vk ∧ vc = vk) := fun ⟨h1, h2⟩ => hvc (h1.trans h2.symm)
      simp [hvc, hnot]
  have hbp_det : ∀ (k : ℕ) (hk : k ≤ 10),
      (blockPref k).det = ∏ i : Fin k, (B ⟨i.1, by omega⟩).det := by
    intro k hk
    induction k with
    | zero => simp [hbp0]
    | succ k ih =>
      rw [hbp_step k hk, Matrix.det_mul, ih (by omega), det_vertexBlockMatrix, Fin.prod_univ_castSucc]
      rfl
  rw [← hbp10, hbp_det 10 (le_refl _)]

private theorem r_aff_mul_cFull_scalar {K : Type*} [Field K]
    (t00 t01 t02 t10 t11 t12 t20 t21 t22 a1 b1 z1 a2 b2 z2 : K)
    (hz1 : z1 ≠ 0) (hz2 : z2 ≠ 0)
    (hq1 : t20 * a1 + t21 * b1 + t22 * z1 ≠ 0)
    (hq2 : t20 * a2 + t21 * b2 + t22 * z2 ≠ 0)
    (cc : Fin 2) :
    let q10 := t00 * a1 + t01 * b1 + t02 * z1
    let q11 := t10 * a1 + t11 * b1 + t12 * z1
    let q12 := t20 * a1 + t21 * b1 + t22 * z1
    let q20 := t00 * a2 + t01 * b2 + t02 * z2
    let q21 := t10 * a2 + t11 * b2 + t12 * z2
    let q22 := t20 * a2 + t21 * b2 + t22 * z2
    let c0 := if cc = 0 then (t00 * q12 - t20 * q10) / z1 else (t10 * q12 - t20 * q11) / z1
    let c1 := if cc = 0 then (t01 * q12 - t21 * q10) / z1 else (t11 * q12 - t21 * q11) / z1
    (a1 / z1 - a2 / z2) * c0 + (b1 / z1 - b2 / z2) * c1 =
      (q12 * q22 / (z1 * z2)) * (if cc = 0 then q10 / q12 - q20 / q22 else q11 / q12 - q21 / q22) := by
  intro q10 q11 q12 q20 q21 q22 c0 c1
  have hq1' : q12 ≠ 0 := hq1
  have hq2' : q22 ≠ 0 := hq2
  by_cases hcc : cc = 0
  · simp only [c0, c1, hcc, ↓reduceIte]
    field_simp [hz1, hz2, hq1', hq2']
    dsimp only [q10, q11, q12, q20, q21, q22]
    ring
  · simp only [c0, c1, hcc, ↓reduceIte]
    field_simp [hz1, hz2, hq1', hq2']
    dsimp only [q10, q11, q12, q20, q21, q22]
    ring

private theorem r_aff_mul_cFull {K : Type*} [Field K] (T : Matrix (Fin 3) (Fin 3) K)
    (P : HomogPlacement K) (hz : ∀ v, P v 2 ≠ 0) (hz' : ∀ v, (T *ᵥ P v) 2 ≠ 0) :
    let Q := fun v => T *ᵥ P v
    let P_aff : Placement K := fun v => (P v 0 / P v 2, P v 1 / P v 2)
    let Q_aff : Placement K := fun v => (Q v 0 / Q v 2, Q v 1 / Q v 2)
    let d_row : E → K := fun e =>
      (Q (edgeFn e).1 2 * Q (edgeFn e).2 2) / (P (edgeFn e).1 2 * P (edgeFn e).2 2)
    rigidityMatrix P_aff * cFull (cBlk T P) = Matrix.diagonal d_row * rigidityMatrix Q_aff := by
  intro Q P_aff Q_aff d_row
  ext e c
  let vc : V := ⟨c.1 / 2, by omega⟩
  let cc : Fin 2 := ⟨c.1 % 2, by omega⟩
  rw [Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, cFull, Matrix.of_apply]
  rw [← Equiv.sum_comp colEquiv, Fintype.sum_prod_type]
  have hsum_vc : (∑ u : V, ∑ k : Fin 2,
      rigidityMatrix P_aff e (colEquiv (u, k)) *
        if (⟨(colEquiv (u, k)).1 / 2, by omega⟩ : V) = vc then
          cBlk T P ⟨(colEquiv (u, k)).1 / 2, by omega⟩ ⟨(colEquiv (u, k)).1 % 2, by omega⟩ cc
        else 0) =
      ∑ k : Fin 2, rigidityMatrix P_aff e (colOf vc k) * cBlk T P vc k cc := by
    rw [Finset.sum_eq_single vc]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [colEquiv, colOf_div, colOf_mod]
    · intro u _ huv
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [colEquiv, colOf_div, huv]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_vc, Fin.sum_univ_two]
  have h1_ne0 : (1 : Fin 2) ≠ 0 := by decide
  change _ = d_row e * rigidityMatrix Q_aff e c
  rcases eq_or_ne vc (edgeFn e).1 with h1 | h1
  · have hq1' := hz' (edgeFn e).1
    have hq2' := hz' (edgeFn e).2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hq1' hq2'
    have hsc := r_aff_mul_cFull_scalar (T 0 0) (T 0 1) (T 0 2) (T 1 0) (T 1 1) (T 1 2)
      (T 2 0) (T 2 1) (T 2 2) (P (edgeFn e).1 0) (P (edgeFn e).1 1) (P (edgeFn e).1 2)
      (P (edgeFn e).2 0) (P (edgeFn e).2 1) (P (edgeFn e).2 2)
      (hz (edgeFn e).1) (hz (edgeFn e).2) hq1' hq2' cc
    have hcc : cc = 0 ∨ cc = 1 := by omega
    rcases hcc with hcc0 | hcc1
    · have h0 : (⟨c.1 % 2, by omega⟩ : Fin 2) = 0 := hcc0
      simp only [rigidityMatrix, Matrix.of_apply, rigidityEntry, colOf_div, colOf_mod,
        beq_iff_eq, h1, show (⟨c.1 / 2, by omega⟩ : V) = vc from rfl, h0, h1_ne0, ↓reduceIte,
        d_row, P_aff, Q_aff, cBlk, Q, Matrix.cons_val_zero, Matrix.cons_val_one]
      simpa [cc, hcc0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hsc
    · have hcc_ne0 : (⟨c.1 % 2, by omega⟩ : Fin 2) ≠ 0 := by
        change cc ≠ 0; rw [hcc1]; decide
      simp only [rigidityMatrix, Matrix.of_apply, rigidityEntry, colOf_div, colOf_mod,
        beq_iff_eq, h1, show (⟨c.1 / 2, by omega⟩ : V) = vc from rfl, hcc_ne0, h1_ne0, ↓reduceIte,
        d_row, P_aff, Q_aff, cBlk, Q, Matrix.cons_val_zero, Matrix.cons_val_one]
      simpa [cc, hcc1, h1_ne0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hsc
  · rcases eq_or_ne vc (edgeFn e).2 with h2 | h2
    · have hq1' := hz' (edgeFn e).1
      have hq2' := hz' (edgeFn e).2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hq1' hq2'
      have hsc := r_aff_mul_cFull_scalar (T 0 0) (T 0 1) (T 0 2) (T 1 0) (T 1 1) (T 1 2)
        (T 2 0) (T 2 1) (T 2 2) (P (edgeFn e).2 0) (P (edgeFn e).2 1) (P (edgeFn e).2 2)
        (P (edgeFn e).1 0) (P (edgeFn e).1 1) (P (edgeFn e).1 2)
        (hz (edgeFn e).2) (hz (edgeFn e).1) hq2' hq1' cc
      have hcc : cc = 0 ∨ cc = 1 := by omega
      have hne21 : (edgeFn e).2 ≠ (edgeFn e).1 := (edge_ne e).symm
      rcases hcc with hcc0 | hcc1
      · have h0 : (⟨c.1 % 2, by omega⟩ : Fin 2) = 0 := hcc0
        rw [show d_row e = (Q (edgeFn e).2 2 * Q (edgeFn e).1 2) / (P (edgeFn e).2 2 * P (edgeFn e).1 2) by
          dsimp [d_row]; ring]
        simp only [rigidityMatrix, Matrix.of_apply, rigidityEntry, colOf_div, colOf_mod,
          beq_iff_eq, h2, show (⟨c.1 / 2, by omega⟩ : V) = vc from rfl, h0, h1_ne0, ↓reduceIte]
        simp only [hne21, ↓reduceIte, P_aff, Q_aff, cBlk, Q]
        simpa [cc, hcc0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hsc
      · have hcc_ne0 : (⟨c.1 % 2, by omega⟩ : Fin 2) ≠ 0 := by
          change cc ≠ 0; rw [hcc1]; decide
        rw [show d_row e = (Q (edgeFn e).2 2 * Q (edgeFn e).1 2) / (P (edgeFn e).2 2 * P (edgeFn e).1 2) by
          dsimp [d_row]; ring]
        simp only [rigidityMatrix, Matrix.of_apply, rigidityEntry, colOf_div, colOf_mod,
          beq_iff_eq, h2, show (⟨c.1 / 2, by omega⟩ : V) = vc from rfl, hcc_ne0, h1_ne0, ↓reduceIte]
        simp only [hne21, ↓reduceIte, P_aff, Q_aff, cBlk, Q]
        simpa [cc, hcc1, h1_ne0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hsc
    · simp [rigidityMatrix, Matrix.of_apply, rigidityEntry, colOf_div, beq_iff_eq,
        show (⟨c.1 / 2, by omega⟩ : V) = vc from rfl, h1, h2]

private theorem det3_scale_rows {K : Type*} [CommRing K]
    (s0 s1 s2 r00 r01 r02 r10 r11 r12 r20 r21 r22 a00 a01 a02 a10 a11 a12 a20 a21 a22 : K)
    (h00 : s0 * r00 = a00) (h01 : s0 * r01 = a01) (h02 : s0 * r02 = a02)
    (h10 : s1 * r10 = a10) (h11 : s1 * r11 = a11) (h12 : s1 * r12 = a12)
    (h20 : s2 * r20 = a20) (h21 : s2 * r21 = a21) (h22 : s2 * r22 = a22) :
    (r00 * r11 * r22 - r00 * r12 * r21 - r01 * r10 * r22 + r01 * r12 * r20 +
      r02 * r10 * r21 - r02 * r11 * r20) * (s0 * s1 * s2) =
    a00 * a11 * a22 - a00 * a12 * a21 - a01 * a10 * a22 + a01 * a12 * a20 +
      a02 * a10 * a21 - a02 * a11 * a20 := by
  rw [← h00, ← h01, ← h02, ← h10, ← h11, ← h12, ← h20, ← h21, ← h22]; ring

private theorem det3_A_formula {K : Type*} [CommRing K]
    (z1 z3 a1 b1 a3 b3 u10 u11 v10 v11 u30 u31 : K) :
    let a00 := z1 * v11; let a01 := -(z1 * v10); let a02 := -(v11 * b1) - v10 * a1
    let a10 := -(z1 * u11); let a11 := z1 * u10; let a12 := u11 * b1 + u10 * a1
    let a20 := -(z3 * u31); let a21 := z3 * u30; let a22 := u31 * b3 + u30 * a3
    a00 * a11 * a22 - a00 * a12 * a21 - a01 * a10 * a22 + a01 * a12 * a20 +
      a02 * a10 * a21 - a02 * a11 * a20 =
    z1 * (v11 * u10 - v10 * u11) * (u31 * (z1 * b3 - z3 * b1) + u30 * (z1 * a3 - z3 * a1)) := by
  intro a00 a01 a02 a10 a11 a12 a20 a21 a22
  dsimp only [a00, a01, a02, a10, a11, a12, a20, a21, a22]; ring

private theorem m3_det_scalar {K : Type*} [Field K]
    (t00 t01 t02 t10 t11 t12 t20 t21 t22 a1 b1 z1 a3 b3 z3 : K)
    (hdet : t00 * t11 * t22 - t00 * t12 * t21 - t01 * t10 * t22 + t01 * t12 * t20 +
      t02 * t10 * t21 - t02 * t11 * t20 ≠ 0)
    (hz1 : z1 ≠ 0) (hz3 : z3 ≠ 0)
    (hq1 : t20 * a1 + t21 * b1 + t22 * z1 ≠ 0)
    (hq3 : t20 * a3 + t21 * b3 + t22 * z3 ≠ 0) :
    let det3 := t00 * t11 * t22 - t00 * t12 * t21 - t01 * t10 * t22 + t01 * t12 * t20 +
      t02 * t10 * t21 - t02 * t11 * t20
    let q10 := t00 * a1 + t01 * b1 + t02 * z1
    let q11 := t10 * a1 + t11 * b1 + t12 * z1
    let q12 := t20 * a1 + t21 * b1 + t22 * z1
    let q30 := t00 * a3 + t01 * b3 + t02 * z3
    let _q31 := t10 * a3 + t11 * b3 + t12 * z3
    let q32 := t20 * a3 + t21 * b3 + t22 * z3
    let d1 := q12 / z1 * det3
    let d3 := q32 / z3 * det3
    let c1_00 := (t00 * q12 - t20 * q10) / z1
    let c1_01 := (t10 * q12 - t20 * q11) / z1
    let c1_10 := (t01 * q12 - t21 * q10) / z1
    let c1_11 := (t11 * q12 - t21 * q11) / z1
    let c3_10 := (t01 * q32 - t21 * q30) / z3
    let c3_00 := (t00 * q32 - t20 * q30) / z3
    let r00 := d1⁻¹ * c1_11
    let r01 := d1⁻¹ * (-c1_01)
    let r02 := d1⁻¹ * c1_11 * (-(b1 / z1)) + d1⁻¹ * (-c1_01) * (a1 / z1)
    let r10 := d1⁻¹ * (-c1_10)
    let r11 := d1⁻¹ * c1_00
    let r12 := d1⁻¹ * (-c1_10) * (-(b1 / z1)) + d1⁻¹ * c1_00 * (a1 / z1)
    let r20 := d3⁻¹ * (-c3_10)
    let r21 := d3⁻¹ * c3_00
    let r22 := d3⁻¹ * (-c3_10) * (-(b3 / z3)) + d3⁻¹ * c3_00 * (a3 / z3)
    (r00 * r11 * r22 - r00 * r12 * r21 - r01 * r10 * r22 + r01 * r12 * r20 +
      r02 * r10 * r21 - r02 * r11 * r20) = (det3 ^ 2)⁻¹ * (q30 / q32 - q10 / q12) := by
  intro det3 q10 q11 q12 q30 _q31 q32 d1 d3 c1_00 c1_01 c1_10 c1_11 c3_10 c3_00
    r00 r01 r02 r10 r11 r12 r20 r21 r22
  let S : K := (q12 * det3)^2 * (q32 * det3) * (z1^2 * z3)
  have hdet' : det3 ≠ 0 := hdet
  have hq1' : q12 ≠ 0 := hq1
  have hq3' : q32 ≠ 0 := hq3
  have hd1 : d1 ≠ 0 := mul_ne_zero (div_ne_zero hq1' hz1) hdet'
  have hd3 : d3 ≠ 0 := mul_ne_zero (div_ne_zero hq3' hz3) hdet'
  have hS : S ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hq1' hdet'))
    (mul_ne_zero hq3' hdet')) (mul_ne_zero (pow_ne_zero 2 hz1) hz3)
  apply mul_right_cancel₀ hS
  let u10 := t00 * q12 - t20 * q10
  let u11 := t01 * q12 - t21 * q10
  let v10 := t10 * q12 - t20 * q11
  let v11 := t11 * q12 - t21 * q11
  let u30 := t00 * q32 - t20 * q30
  let u31 := t01 * q32 - t21 * q30
  have hc1_00 : c1_00 = u10 / z1 := rfl
  have hc1_01 : c1_01 = v10 / z1 := rfl
  have hc1_10 : c1_10 = u11 / z1 := rfl
  have hc1_11 : c1_11 = v11 / z1 := rfl
  have hc3_00 : c3_00 = u30 / z3 := rfl
  have hc3_10 : c3_10 = u31 / z3 := rfl
  let s0 : K := z1 * (q12 * det3)
  let s2 : K := z3 * (q32 * det3)
  have hS_eq : s0 * s0 * s2 = S := by dsimp only [s0, s2, S]; ring
  have h00 : s0 * r00 = z1 * v11 := by
    dsimp only [s0, r00, d1]; rw [hc1_11]; field_simp [hdet', hz1, hq1']
  have h01 : s0 * r01 = -(z1 * v10) := by
    dsimp only [s0, r01, d1]; rw [hc1_01]; field_simp [hdet', hz1, hq1']
  have h02 : s0 * r02 = -(v11 * b1) - v10 * a1 := by
    dsimp only [s0, r02, d1]; rw [hc1_11, hc1_01]; field_simp [hdet', hz1, hq1']; ring
  have h10 : s0 * r10 = -(z1 * u11) := by
    dsimp only [s0, r10, d1]; rw [hc1_10]; field_simp [hdet', hz1, hq1']
  have h11 : s0 * r11 = z1 * u10 := by
    dsimp only [s0, r11, d1]; rw [hc1_00]; field_simp [hdet', hz1, hq1']
  have h12 : s0 * r12 = u11 * b1 + u10 * a1 := by
    dsimp only [s0, r12, d1]; rw [hc1_10, hc1_00]; field_simp [hdet', hz1, hq1']
  have h20 : s2 * r20 = -(z3 * u31) := by
    dsimp only [s2, r20, d3]; rw [hc3_10]; field_simp [hdet', hz3, hq3']
  have h21 : s2 * r21 = z3 * u30 := by
    dsimp only [s2, r21, d3]; rw [hc3_00]; field_simp [hdet', hz3, hq3']
  have h22_e : s2 * r22 = u31 * b3 + u30 * a3 := by
    dsimp only [s2, r22, d3]; rw [hc3_10, hc3_00]; field_simp [hdet', hz3, hq3']
  have hLHS := det3_scale_rows s0 s0 s2 r00 r01 r02 r10 r11 r12 r20 r21 r22
    (z1 * v11) (-(z1 * v10)) (-(v11 * b1) - v10 * a1)
    (-(z1 * u11)) (z1 * u10) (u11 * b1 + u10 * a1)
    (-(z3 * u31)) (z3 * u30) (u31 * b3 + u30 * a3)
    h00 h01 h02 h10 h11 h12 h20 h21 h22_e
  rw [hS_eq] at hLHS
  have hA := det3_A_formula z1 z3 a1 b1 a3 b3 u10 u11 v10 v11 u30 u31
  dsimp only at hA
  have h22 : v11 * u10 - v10 * u11 = z1 * q12 * det3 := by
    dsimp only [v11, v10, u11, u10, q10, q11, q12, det3]; ring
  have h33 : u31 * (z1 * b3 - z3 * b1) + u30 * (z1 * a3 - z3 * a1) =
      z3 * (q30 * q12 - q10 * q32) := by
    dsimp only [u31, u30, q10, q12, q30, q32]; ring
  have hRHS : ((det3 ^ 2)⁻¹ * (q30 / q32 - q10 / q12)) * S =
      det3 * z1^2 * z3 * q12 * (q30 * q12 - q10 * q32) := by
    dsimp only [S]; field_simp [hdet', hq1', hq3']
  rw [hLHS, hA, h22, h33, hRHS]
  ring

private theorem m3_det_eq {K : Type*} [Field K] (T : Matrix (Fin 3) (Fin 3) K)
    (P : HomogPlacement K) (hT : T.det ≠ 0) (hz : ∀ v, P v 2 ≠ 0) (hz' : ∀ v, (T *ᵥ P v) 2 ≠ 0) :
    let Q := fun v => T *ᵥ P v
    let P_aff : Placement K := fun v => (P v 0 / P v 2, P v 1 / P v 2)
    let Q_aff : Placement K := fun v => (Q v 0 / Q v 2, Q v 1 / Q v 2)
    let M3 : Matrix (Fin 3) (Fin 3) K := Matrix.of fun s k =>
      (cFull (fun v => (cBlk T P v)⁻¹) * rigidMotionMatrix P_aff) (pinCol 1 3 false s) k
    M3.det = (T.det ^ 2)⁻¹ * ((Q_aff 3).1 - (Q_aff 1).1) := by
  intro Q P_aff Q_aff M3
  have hM3_entry : ∀ (s k : Fin 3),
      let vs : V := if s = 2 then 3 else 1
      let cs : Fin 2 := if s = 0 then 0 else 1
      M3 s k = ∑ j : Fin 2, (cBlk T P vs)⁻¹ cs j * rigidMotionMatrix P_aff (colOf vs j) k := by
    intro s k vs cs
    simp only [M3, Matrix.of_apply, Matrix.mul_apply, cFull]
    rw [← Equiv.sum_comp colEquiv, Fintype.sum_prod_type]
    have hpin_d : (⟨(pinCol 1 3 false s).1 / 2, by omega⟩ : V) = vs := by fin_cases s <;> decide
    have hpin_m : (⟨(pinCol 1 3 false s).1 % 2, by omega⟩ : Fin 2) = cs := by fin_cases s <;> decide
    rw [Finset.sum_eq_single vs]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [colEquiv, hpin_d, hpin_m, colOf_div, colOf_mod]
    · intro u _ huv
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [colEquiv, hpin_d, colOf_div, huv.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.det_fin_three]
  have h00 := hM3_entry 0 0; have h01 := hM3_entry 0 1; have h02 := hM3_entry 0 2
  have h10 := hM3_entry 1 0; have h11 := hM3_entry 1 1; have h12 := hM3_entry 1 2
  have h20 := hM3_entry 2 0; have h21 := hM3_entry 2 1; have h22 := hM3_entry 2 2
  simp only [Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  rw [cBlk_inv T P 1 hT (hz 1) (hz' 1)] at h00 h01 h02 h10 h11 h12
  rw [cBlk_inv T P 3 hT (hz 3) (hz' 3)] at h20 h21 h22
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, rigidMotionMatrix, colOf_div, colOf_mod, beq_iff_eq,
    Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  have hdet_eq : T.det = T 0 0 * T 1 1 * T 2 2 - T 0 0 * T 1 2 * T 2 1 -
      T 0 1 * T 1 0 * T 2 2 + T 0 1 * T 1 2 * T 2 0 + T 0 2 * T 1 0 * T 2 1 -
      T 0 2 * T 1 1 * T 2 0 := by rw [Matrix.det_fin_three]
  have hdet' : T 0 0 * T 1 1 * T 2 2 - T 0 0 * T 1 2 * T 2 1 - T 0 1 * T 1 0 * T 2 2 +
      T 0 1 * T 1 2 * T 2 0 + T 0 2 * T 1 0 * T 2 1 - T 0 2 * T 1 1 * T 2 0 ≠ 0 := by
    rw [← hdet_eq]; exact hT
  have hq1' := hz' 1
  have hq3' := hz' 3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hq1' hq3'
  have hsc := m3_det_scalar (T 0 0) (T 0 1) (T 0 2) (T 1 0) (T 1 1) (T 1 2)
    (T 2 0) (T 2 1) (T 2 2) (P 1 0) (P 1 1) (P 1 2) (P 3 0) (P 3 1) (P 3 2)
    hdet' (hz 1) (hz 3) hq1' hq3'
  dsimp only at hsc
  simp only [hdet_eq, P_aff, Q_aff, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact hsc

/-- Field-level $GL_3$ covariance of `Fh_poly` under nondegeneracy hypotheses. -/
theorem evalFh_gl3_covariance_field {K : Type*} [Field K]
    (T : Matrix (Fin 3) (Fin 3) K) (P : HomogPlacement K)
    (hT : T.det ≠ 0) (hz : ∀ v : V, P v 2 ≠ 0) (hz' : ∀ v : V, (T *ᵥ P v) 2 ≠ 0)
    (hp31 : P 3 0 / P 3 2 ≠ P 1 0 / P 1 2)
    (hq31 : (T *ᵥ P 3) 0 / (T *ᵥ P 3) 2 ≠ (T *ᵥ P 1) 0 / (T *ᵥ P 1) 2) :
    evalFh (fun v => T *ᵥ P v) = T.det ^ 8 * evalFh P := by
  let Q : HomogPlacement K := fun v => T *ᵥ P v
  let P_aff : Placement K := fun v => (P v 0 / P v 2, P v 1 / P v 2)
  let Q_aff : Placement K := fun v => (Q v 0 / Q v 2, Q v 1 / Q v 2)
  let C_blk := cBlk T P
  let C_full := cFull C_blk
  let C_inv_full := cFull (fun v => (C_blk v)⁻¹)
  have hCblk_ne : ∀ v : V, (C_blk v).det ≠ 0 := fun v => by
    rw [cBlk_det T P v (hz v)]
    exact mul_ne_zero (div_ne_zero (hz' v) (hz v)) hT
  obtain ⟨hC_inv_mul, _⟩ := cFull_mul_inv C_blk hCblk_ne
  have hC_full_det : C_full.det = T.det ^ 10 * ∏ v : V, (Q v 2 / P v 2) := by
    rw [cFull_det]
    have hfin : (∏ v : V, (C_blk v).det) = ∏ v : V, (Q v 2 / P v 2 * T.det) :=
      Finset.prod_congr rfl fun v _ => cBlk_det T P v (hz v)
    rw [hfin, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  let d_row : E → K := fun e =>
    (Q (edgeFn e).1 2 * Q (edgeFn e).2 2) / (P (edgeFn e).1 2 * P (edgeFn e).2 2)
  have hRP_mul_C := r_aff_mul_cFull T P hz hz'
  let σ_split := pinnedSplit (by decide : (1 : V) ≠ 3) false
  let W_pin : Matrix (Fin 3) (Fin 20) K := Matrix.of fun s col =>
    if col = pinCol 1 3 false s then 1 else 0
  let B_unsplit : Matrix (E ⊕ Fin 3) (Fin 20) K := Matrix.of fun r col =>
    match r with
    | Sum.inl e => rigidityMatrix P_aff e col
    | Sum.inr s => (W_pin * C_inv_full) s col
  let B_gl : Matrix (E ⊕ Fin 3) (Fin 17 ⊕ Fin 3) K := B_unsplit.submatrix id σ_split
  let C_split : Matrix (Fin 17 ⊕ Fin 3) (Fin 17 ⊕ Fin 3) K := C_full.submatrix σ_split σ_split
  let N_aff : Matrix (Fin 17 ⊕ Fin 3) (Fin 17 ⊕ Fin 3) K :=
    Matrix.fromBlocks (1 : Matrix (Fin 17) (Fin 17) K)
      (Matrix.of fun c k => rigidMotionMatrix P_aff (unpinCol 1 3 (by decide) false c) k)
      (0 : Matrix (Fin 3) (Fin 17) K)
      (rigidMotionPinnedBlock 1 3 false P_aff)
  have hB_C : B_gl * C_split =
      Matrix.fromBlocks (Matrix.diagonal d_row) (0 : Matrix E (Fin 3) K)
        (0 : Matrix (Fin 3) E K) (1 : Matrix (Fin 3) (Fin 3) K) *
      tieDownBlock 1 3 (by decide) false Q_aff := by
    have hBC_un : B_unsplit * C_full = Matrix.of fun r col =>
        match r with
        | Sum.inl e => d_row e * rigidityMatrix Q_aff e col
        | Sum.inr s => if col = pinCol 1 3 false s then 1 else 0 := by
      ext (e | s) col
      · have h := congr_fun (congr_fun hRP_mul_C e) col
        dsimp only at h
        rw [Matrix.diagonal_mul] at h
        simpa [B_unsplit, Matrix.mul_apply] using h
      · simp only [Matrix.mul_apply, B_unsplit]
        calc
          ∑ x : Fin 20, (W_pin * C_inv_full) s x * C_full x col
              = ∑ x : Fin 20, C_inv_full (pinCol 1 3 false s) x * C_full x col := by
                refine Finset.sum_congr rfl fun x _ => by simp [W_pin, Matrix.mul_apply]
          _ = (C_inv_full * C_full) (pinCol 1 3 false s) col := rfl
          _ = if pinCol 1 3 false s = col then 1 else 0 := by rw [hC_inv_mul]; simp [Matrix.one_apply]
          _ = if col = pinCol 1 3 false s then 1 else 0 := by simp [eq_comm]
    have hBC_sub : B_gl * C_split = (B_unsplit * C_full).submatrix id σ_split := by
      ext r c
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, B_gl, C_split]
      exact Equiv.sum_comp σ_split (fun x => B_unsplit r x * C_full x (σ_split c))
    rw [hBC_sub, hBC_un]
    dsimp [tieDownBlock]
    rw [Matrix.fromBlocks_multiply]
    ext (e | s) (c | t)
    · simp [σ_split, pinnedSplit_inl, pinnedMatrixAt, Matrix.mul_apply, Matrix.diagonal_apply]
    · simp [σ_split, pinnedSplit_inr, Matrix.mul_apply, Matrix.diagonal_apply]
    · have hne : unpinCol 1 3 (by decide) false c ≠ pinCol 1 3 false s := by
        intro heq
        have := σ_split.injective (show σ_split (Sum.inl c) = σ_split (Sum.inr s) by
          simpa [σ_split, pinnedSplit_inl, pinnedSplit_inr] using heq)
        cases this
      simp [σ_split, pinnedSplit_inl, hne]
    · have hpin_eq : (pinCol 1 3 false t = pinCol 1 3 false s) ↔ (s = t) := by
        constructor
        · intro h; exact (pinCol_inj (by decide) false h).symm
        · intro h; rw [h]
      simp [σ_split, pinnedSplit_inr, Matrix.one_apply, hpin_eq]
  have hB_C_det : B_gl.det * C_full.det =
      (∏ e : E, d_row e) * (pinnedMatrixAt 1 3 (by decide) false Q_aff).det := by
    have hCs : C_split.det = C_full.det := Matrix.det_submatrix_equiv_self σ_split C_full
    rw [← hCs, ← Matrix.det_mul, hB_C, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_diagonal, Matrix.det_one, mul_one]
    congr 1
    dsimp [tieDownBlock]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  let M3 : Matrix (Fin 3) (Fin 3) K := Matrix.of fun s k =>
    (C_inv_full * rigidMotionMatrix P_aff) (pinCol 1 3 false s) k
  have hB_N : B_gl * N_aff = Matrix.fromBlocks (pinnedMatrixAt 1 3 (by decide) false P_aff)
      (0 : Matrix E (Fin 3) K) (Matrix.of fun s c => (B_gl * N_aff) (Sum.inr s) (Sum.inl c)) M3 := by
    ext (e | s) (c | k)
    · simp only [Matrix.mul_apply, B_gl, N_aff, Matrix.submatrix_apply, id_eq, B_unsplit,
        Matrix.fromBlocks_apply₁₁, Fin.isValue]
      rw [Fintype.sum_sum_type]
      have h1 : ∀ c' : Fin 17, Matrix.fromBlocks (1 : Matrix (Fin 17) (Fin 17) K)
          (Matrix.of fun c k => rigidMotionMatrix P_aff (unpinCol 1 3 (by decide) false c) k)
          (0 : Matrix (Fin 3) (Fin 17) K) (rigidMotionPinnedBlock 1 3 false P_aff)
          (Sum.inl c') (Sum.inl c) = if c' = c then 1 else 0 := fun c' => by simp [Matrix.one_apply]
      have h2 : ∀ t : Fin 3, Matrix.fromBlocks (1 : Matrix (Fin 17) (Fin 17) K)
          (Matrix.of fun c k => rigidMotionMatrix P_aff (unpinCol 1 3 (by decide) false c) k)
          (0 : Matrix (Fin 3) (Fin 17) K) (rigidMotionPinnedBlock 1 3 false P_aff)
          (Sum.inr t) (Sum.inl c) = 0 := fun _ => rfl
      simp [h1, h2, σ_split, pinnedSplit_inl, pinnedMatrixAt]
    · simp only [Matrix.mul_apply, B_gl, N_aff, Matrix.submatrix_apply, id_eq, B_unsplit,
        Matrix.fromBlocks_apply₁₂, Fin.isValue]
      rw [Fintype.sum_sum_type]
      have h1 : ∀ c' : Fin 17, Matrix.fromBlocks (1 : Matrix (Fin 17) (Fin 17) K)
          (Matrix.of fun c k => rigidMotionMatrix P_aff (unpinCol 1 3 (by decide) false c) k)
          (0 : Matrix (Fin 3) (Fin 17) K) (rigidMotionPinnedBlock 1 3 false P_aff)
          (Sum.inl c') (Sum.inr k) = rigidMotionMatrix P_aff (unpinCol 1 3 (by decide) false c') k := fun _ => rfl
      have h2 : ∀ t : Fin 3, Matrix.fromBlocks (1 : Matrix (Fin 17) (Fin 17) K)
          (Matrix.of fun c k => rigidMotionMatrix P_aff (unpinCol 1 3 (by decide) false c) k)
          (0 : Matrix (Fin 3) (Fin 17) K) (rigidMotionPinnedBlock 1 3 false P_aff)
          (Sum.inr t) (Sum.inr k) = rigidMotionMatrix P_aff (pinCol 1 3 false t) k := fun _ => rfl
      simp only [h1, h2, σ_split, pinnedSplit_inl, pinnedSplit_inr]
      have := congr_fun (congr_fun (rigidityMatrix_mul_rigidMotion P_aff) e) k
      rw [Matrix.mul_apply, ← Equiv.sum_comp σ_split, Fintype.sum_sum_type] at this
      simpa [σ_split, pinnedSplit_inl, pinnedSplit_inr] using this
    · rfl
    · simp only [Matrix.mul_apply, B_gl, N_aff, Matrix.submatrix_apply, id_eq, B_unsplit,
        Matrix.fromBlocks_apply₂₂, M3, Matrix.of_apply]
      rw [Fintype.sum_sum_type]
      have h1 : ∀ c' : Fin 17, Matrix.fromBlocks (1 : Matrix (Fin 17) (Fin 17) K)
          (Matrix.of fun c k => rigidMotionMatrix P_aff (unpinCol 1 3 (by decide) false c) k)
          (0 : Matrix (Fin 3) (Fin 17) K) (rigidMotionPinnedBlock 1 3 false P_aff)
          (Sum.inl c') (Sum.inr k) = rigidMotionMatrix P_aff (unpinCol 1 3 (by decide) false c') k := fun _ => rfl
      have h2 : ∀ t : Fin 3, Matrix.fromBlocks (1 : Matrix (Fin 17) (Fin 17) K)
          (Matrix.of fun c k => rigidMotionMatrix P_aff (unpinCol 1 3 (by decide) false c) k)
          (0 : Matrix (Fin 3) (Fin 17) K) (rigidMotionPinnedBlock 1 3 false P_aff)
          (Sum.inr t) (Sum.inr k) = rigidMotionMatrix P_aff (pinCol 1 3 false t) k := fun _ => rfl
      simp only [h1, h2]
      have hW_entry : ∀ y, (∑ j : Fin 20, W_pin s j * C_inv_full j y) =
          C_inv_full (pinCol 1 3 false s) y := fun y => by
        dsimp only [W_pin]; simp
      simp only [hW_entry]
      have hcomp := Equiv.sum_comp σ_split
        (fun x => C_inv_full (pinCol 1 3 false s) x * rigidMotionMatrix P_aff x k)
      rw [Fintype.sum_sum_type] at hcomp
      simpa [σ_split, pinnedSplit_inl, pinnedSplit_inr] using hcomp
  have hM3_det := m3_det_eq T P hT hz hz'
  have hd_prod : (∏ e : E, d_row e) = ∏ v : V, (Q v 2 / P v 2) ^ deg v := by
    have hsplit : ∀ e : E, d_row e = (Q (edgeFn e).1 2 / P (edgeFn e).1 2) *
        (Q (edgeFn e).2 2 / P (edgeFn e).2 2) := fun e => by
      dsimp [d_row]; field_simp [hz _, hz _]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    let f : V → K := fun v => Q v 2 / P v 2
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (f := fun e => f (edgeFn e).1)
      (g := fun e : E => (edgeFn e).1) (fun _ _ => Finset.mem_univ _)]
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (f := fun e => f (edgeFn e).2)
      (g := fun e : E => (edgeFn e).2) (fun _ _ => Finset.mem_univ _)]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hp1 : (∏ e ∈ Finset.univ.filter (fun e : E => (edgeFn e).1 = v), f (edgeFn e).1) =
        f v ^ (Finset.univ.filter (fun e : E => (edgeFn e).1 = v)).card := by
      calc
        ∏ e ∈ Finset.univ.filter (fun e : E => (edgeFn e).1 = v), f (edgeFn e).1
            = ∏ _e ∈ Finset.univ.filter (fun e : E => (edgeFn e).1 = v), f v :=
              Finset.prod_congr rfl fun e he => by simp only [Finset.mem_filter] at he; rw [he.2]
        _ = _ := Finset.prod_const _
    have hp2 : (∏ e ∈ Finset.univ.filter (fun e : E => (edgeFn e).2 = v), f (edgeFn e).2) =
        f v ^ (Finset.univ.filter (fun e : E => (edgeFn e).2 = v)).card := by
      calc
        ∏ e ∈ Finset.univ.filter (fun e : E => (edgeFn e).2 = v), f (edgeFn e).2
            = ∏ _e ∈ Finset.univ.filter (fun e : E => (edgeFn e).2 = v), f v :=
              Finset.prod_congr rfl fun e he => by simp only [Finset.mem_filter] at he; rw [he.2]
        _ = _ := Finset.prod_const _
    rw [hp1, hp2, ← pow_add]
    congr 1
    have hdisj : Disjoint (Finset.univ.filter (fun e : E => (edgeFn e).1 = v))
        (Finset.univ.filter (fun e : E => (edgeFn e).2 = v)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_filter] at he1 he2
      exact edge_ne e (he1.2.trans he2.2.symm)
    have hunion : Finset.univ.filter (fun e : E => (edgeFn e).1 = v) ∪
        Finset.univ.filter (fun e : E => (edgeFn e).2 = v) = incEdges v := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, incEdges, edgeOf,
        Bool.or_eq_true, beq_iff_eq]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]; rfl
  have hBN_det : (B_gl * N_aff).det =
      (pinnedMatrixAt 1 3 (by decide) false P_aff).det * M3.det := by
    rw [hB_N, Matrix.det_fromBlocks_zero₁₂]
  have hN_det : N_aff.det = (P_aff 3).1 - (P_aff 1).1 := by
    dsimp [N_aff]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, det_rigidMotionPinnedBlock]
    rfl
  have hcomb : (∏ e : E, d_row e) * (pinnedMatrixAt 1 3 (by decide) false Q_aff).det * N_aff.det =
      (pinnedMatrixAt 1 3 (by decide) false P_aff).det * M3.det * C_full.det := by
    calc
      (∏ e : E, d_row e) * (pinnedMatrixAt 1 3 (by decide) false Q_aff).det * N_aff.det
          = (B_gl.det * C_full.det) * N_aff.det := by rw [hB_C_det]
      _ = (B_gl.det * N_aff.det) * C_full.det := by ring
      _ = (B_gl * N_aff).det * C_full.det := by rw [← Matrix.det_mul]
      _ = (pinnedMatrixAt 1 3 (by decide) false P_aff).det * M3.det * C_full.det := by rw [hBN_det]
  rw [hd_prod, hN_det, hM3_det, hC_full_det,
    eval_D_eq_mul_evalF P_aff, eval_D_eq_mul_evalF Q_aff] at hcomb
  have hP31 : (P_aff 3).1 - (P_aff 1).1 ≠ 0 := sub_ne_zero.2 hp31
  have hQ31 : (Q_aff 3).1 - (Q_aff 1).1 ≠ 0 := sub_ne_zero.2 hq31
  have hcancel : (∏ v : V, (Q v 2 / P v 2) ^ deg v) * evalF Q_aff =
      evalF P_aff * (T.det ^ 8 * ∏ v : V, (Q v 2 / P v 2)) := by
    have h1 : ((P_aff 3).1 - (P_aff 1).1) * ((Q_aff 3).1 - (Q_aff 1).1) *
        ((∏ v : V, (Q v 2 / P v 2) ^ deg v) * evalF Q_aff) =
        ((P_aff 3).1 - (P_aff 1).1) * ((Q_aff 3).1 - (Q_aff 1).1) *
        (evalF P_aff * (T.det ^ 8 * ∏ v : V, (Q v 2 / P v 2))) := by
      calc
        _ = (∏ v : V, (Q v 2 / P v 2) ^ deg v) * (((Q_aff 3).1 - (Q_aff 1).1) * evalF Q_aff) *
              ((P_aff 3).1 - (P_aff 1).1) := by ring
        _ = (((P_aff 3).1 - (P_aff 1).1) * evalF P_aff) * ((T.det ^ 2)⁻¹ * ((Q_aff 3).1 - (Q_aff 1).1)) *
              (T.det ^ 10 * ∏ v : V, (Q v 2 / P v 2)) := hcomb
        _ = _ := by
              have : (T.det ^ 2)⁻¹ * T.det ^ 10 = T.det ^ 8 := by field_simp [hT]
              rw [show (((P_aff 3).1 - (P_aff 1).1) * evalF P_aff) *
                  ((T.det ^ 2)⁻¹ * ((Q_aff 3).1 - (Q_aff 1).1)) * (T.det ^ 10 * ∏ v : V, Q v 2 / P v 2) =
                  ((P_aff 3).1 - (P_aff 1).1) * ((Q_aff 3).1 - (Q_aff 1).1) *
                  (evalF P_aff * (((T.det ^ 2)⁻¹ * T.det ^ 10) * ∏ v : V, Q v 2 / P v 2)) by ring]
              rw [this]
    exact mul_left_cancel₀ (mul_ne_zero hP31 hQ31) h1
  have hQ_eq := evalFh_eq_prod_mul_evalF Q hz'
  have hP_eq := evalFh_eq_prod_mul_evalF P hz
  change evalFh Q = T.det ^ 8 * evalFh P
  rw [hQ_eq, hP_eq]
  change (∏ v : V, Q v 2 ^ blockDeg v) * evalF Q_aff =
    T.det ^ 8 * ((∏ v : V, P v 2 ^ blockDeg v) * evalF P_aff)
  have hratio : (∏ v : V, (Q v 2 / P v 2) ^ deg v) =
      (∏ v : V, (Q v 2 / P v 2)) * ((∏ v : V, Q v 2 ^ blockDeg v) / (∏ v : V, P v 2 ^ blockDeg v)) := by
    rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hdeg : deg v = blockDeg v + 1 := by
      dsimp [blockDeg]; rw [deg_spec]; split_ifs <;> omega
    rw [hdeg, pow_succ', div_pow, div_mul_div_comm]
  rw [hratio] at hcancel
  have hprod_nz : (∏ v : V, Q v 2 / P v 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v _ => div_ne_zero (hz' v) (hz v)
  have hP_prod_nz : (∏ v : V, P v 2 ^ blockDeg v) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hz v)
  have h2 := mul_left_cancel₀ hprod_nz (by
    calc
      (∏ v : V, Q v 2 / P v 2) * (((∏ v : V, Q v 2 ^ blockDeg v) / ∏ v : V, P v 2 ^ blockDeg v) * evalF Q_aff)
          = (∏ v : V, Q v 2 / P v 2) * ((∏ v : V, Q v 2 ^ blockDeg v) / ∏ v : V, P v 2 ^ blockDeg v) * evalF Q_aff := by ring
      _ = evalF P_aff * (T.det ^ 8 * ∏ v : V, Q v 2 / P v 2) := hcancel
      _ = (∏ v : V, Q v 2 / P v 2) * (T.det ^ 8 * evalF P_aff) := by ring)
  calc
    (∏ v : V, Q v 2 ^ blockDeg v) * evalF Q_aff
        = (∏ v : V, P v 2 ^ blockDeg v) * (((∏ v : V, Q v 2 ^ blockDeg v) / ∏ v : V, P v 2 ^ blockDeg v) * evalF Q_aff) := by
          field_simp [hP_prod_nz]
    _ = (∏ v : V, P v 2 ^ blockDeg v) * (T.det ^ 8 * evalF P_aff) := by rw [h2]
    _ = T.det ^ 8 * ((∏ v : V, P v 2 ^ blockDeg v) * evalF P_aff) := by ring

private abbrev RGen := MvPolynomial (Fin 10 × Fin 3 ⊕ Fin 3 × Fin 3) ℤ

private theorem evalFh_gl3_generic :
    let Pgen : HomogPlacement RGen := fun v c => X (Sum.inl (v, c))
    let Tgen : Matrix (Fin 3) (Fin 3) RGen := Matrix.of fun i j => X (Sum.inr (i, j))
    evalFh (fun v => Tgen *ᵥ Pgen v) = Tgen.det ^ 8 * evalFh Pgen := by
  intro Pgen Tgen
  let K := FractionRing RGen
  let ι := algebraMap RGen K
  apply IsFractionRing.injective RGen K
  change ι (evalFh (fun v => Tgen *ᵥ Pgen v)) = ι (Tgen.det ^ 8 * evalFh Pgen)
  have hmap : ∀ (M : HomogPlacement RGen), ι (evalFh M) = evalFh (fun v c => ι (M v c)) := by
    intro M
    dsimp [evalFh]
    change ι (eval₂ (Int.castRingHom RGen) (Function.uncurry M) Fh_poly) =
      eval₂ (Int.castRingHom K) (Function.uncurry fun v c => ι (M v c)) Fh_poly
    change (ι.comp (eval₂Hom (Int.castRingHom RGen) (Function.uncurry M))) Fh_poly =
      eval₂Hom (Int.castRingHom K) (Function.uncurry fun v c => ι (M v c)) Fh_poly
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro ⟨v, c⟩; simp
  have hdet_map : ι (Tgen.det ^ 8) = ((Tgen.map ι).det) ^ 8 := by
    rw [map_pow, RingHom.map_det]
    rfl
  rw [map_mul, hmap, hmap, hdet_map]
  have hTP : (fun v c => ι ((Tgen *ᵥ Pgen v) c)) = fun v => (Tgen.map ι) *ᵥ (fun c => ι (Pgen v c)) := by
    ext v c
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hTP]
  let ev0 : RGen →+* ℤ := eval fun x => match x with
    | Sum.inl (v, c) => if c = 0 then (v.1 : ℤ) else if c = 2 then 1 else 0
    | Sum.inr (i, j) => if i = j then 1 else 0
  have hinj : ∀ p : RGen, ev0 p ≠ 0 → ι p ≠ 0 := fun p hp h0 => by
    have hp0 := ((injective_iff_map_eq_zero' ι).1 (IsFractionRing.injective RGen K) p).1 h0
    rw [hp0, map_zero] at hp
    exact hp rfl
  have hevT : ev0 Tgen.det ≠ 0 := by
    rw [RingHom.map_det]
    have hId : ev0.mapMatrix Tgen = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply, Tgen, ev0]
    rw [hId, Matrix.det_one]
    norm_num
  have hT_ne : (Tgen.map ι).det ≠ 0 := by
    change (ι.mapMatrix Tgen).det ≠ 0
    rw [← RingHom.map_det]
    exact hinj _ hevT
  have hz_ne : ∀ v : V, ι (Pgen v 2) ≠ 0 := fun v =>
    hinj _ (by simp [Pgen, ev0])
  have hz'_ne : ∀ v : V, ((Tgen.map ι) *ᵥ (fun c => ι (Pgen v c))) 2 ≠ 0 := by
    intro v
    rw [← show ι ((Tgen *ᵥ Pgen v) 2) = _ from congrFun (congrFun hTP v) 2]
    refine hinj _ ?_
    simp [Tgen, Pgen, ev0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hp31_ne : ι (Pgen 3 0) / ι (Pgen 3 2) ≠ ι (Pgen 1 0) / ι (Pgen 1 2) := by
    intro h
    have hcross : ι (Pgen 3 0 * Pgen 1 2 - Pgen 1 0 * Pgen 3 2) = 0 := by
      have h' := (div_eq_div_iff (hz_ne 3) (hz_ne 1)).1 h
      simp only [map_sub, map_mul]
      exact sub_eq_zero.2 h'
    refine hinj _ ?_ hcross
    simp [Pgen, ev0]
  have hq31_ne : ((Tgen.map ι) *ᵥ (fun c => ι (Pgen 3 c))) 0 / ((Tgen.map ι) *ᵥ (fun c => ι (Pgen 3 c))) 2 ≠
      ((Tgen.map ι) *ᵥ (fun c => ι (Pgen 1 c))) 0 / ((Tgen.map ι) *ᵥ (fun c => ι (Pgen 1 c))) 2 := by
    intro h
    have hcross : ι ((Tgen *ᵥ Pgen 3) 0 * (Tgen *ᵥ Pgen 1) 2 - (Tgen *ᵥ Pgen 1) 0 * (Tgen *ᵥ Pgen 3) 2) = 0 := by
      have h' := (div_eq_div_iff (hz'_ne 3) (hz'_ne 1)).1 h
      have h03 := congrFun (congrFun hTP 3) 0; have h23 := congrFun (congrFun hTP 3) 2
      have h01 := congrFun (congrFun hTP 1) 0; have h21 := congrFun (congrFun hTP 1) 2
      simp only [map_sub, map_mul, h03, h23, h01, h21]
      exact sub_eq_zero.2 h'
    refine hinj _ ?_ hcross
    simp [Tgen, Pgen, ev0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact evalFh_gl3_covariance_field (Tgen.map ι) (fun v c => ι (Pgen v c)) hT_ne hz_ne hz'_ne hp31_ne hq31_ne

/-- Universal $GL_3$ covariance of `Fh_poly` over ANY commutative ring `R`:
    `Fh(T · p̂) = (det T)^8 * Fh(p̂)`. -/
theorem Fh_gl3_covariance {R : Type*} [CommRing R] (T : Matrix (Fin 3) (Fin 3) R)
    (P : HomogPlacement R) :
    evalFh (fun v => T *ᵥ P v) = T.det ^ 8 * evalFh P := by
  let Pgen : HomogPlacement RGen := fun v c => X (Sum.inl (v, c))
  let Tgen : Matrix (Fin 3) (Fin 3) RGen := Matrix.of fun i j => X (Sum.inr (i, j))
  let evR : RGen →ₐ[ℤ] R := MvPolynomial.aeval (Sum.elim (Function.uncurry P) (Function.uncurry T))
  have hspec := congr_arg evR evalFh_gl3_generic
  have hL : evR (evalFh (fun v => Tgen *ᵥ Pgen v)) = evalFh (fun v => T *ᵥ P v) := by
    dsimp [evalFh]
    change (evR.comp (aeval (Function.uncurry fun v => Tgen *ᵥ Pgen v))) Fh_poly =
      aeval (Function.uncurry fun v => T *ᵥ P v) Fh_poly
    congr 1
    apply MvPolynomial.algHom_ext
    intro ⟨v, c⟩
    simp [evR, Tgen, Pgen, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Function.uncurry_apply_pair]; rfl
  have hR : evR (evalFh Pgen) = evalFh P := by
    dsimp [evalFh]
    change (evR.comp (aeval (Function.uncurry Pgen))) Fh_poly = aeval (Function.uncurry P) Fh_poly
    congr 1
    apply MvPolynomial.algHom_ext
    intro ⟨v, c⟩
    simp [evR, Pgen, Function.uncurry_apply_pair]
  have hDet : evR (Tgen.det ^ 8) = T.det ^ 8 := by
    rw [map_pow, AlgHom.map_det]
    congr 2
    ext i j
    simp [evR, Tgen]; rfl
  rw [hL, map_mul, hR, hDet] at hspec
  exact hspec

/-- Projective invariance of ranks of `(rigidityMatrix P).submatrix rows id` for ANY row subset `rows`. -/
theorem projective_rank_submatrix_eq {K : Type*} [Field K] {k : ℕ} (rows : Fin k → E)
    (T : Matrix (Fin 3) (Fin 3) K) (P : HomogPlacement K)
    (hT : T.det ≠ 0) (hz : ∀ v : V, P v 2 ≠ 0) (hz' : ∀ v : V, (T *ᵥ P v) 2 ≠ 0) :
    ((rigidityMatrix (fun v => ((T *ᵥ P v) 0 / (T *ᵥ P v) 2, (T *ᵥ P v) 1 / (T *ᵥ P v) 2))).submatrix rows id).rank =
    ((rigidityMatrix (fun v => (P v 0 / P v 2, P v 1 / P v 2))).submatrix rows id).rank := by
  let P_aff : Placement K := fun v => (P v 0 / P v 2, P v 1 / P v 2)
  let Q : HomogPlacement K := fun v => T *ᵥ P v
  let Q_aff : Placement K := fun v => (Q v 0 / Q v 2, Q v 1 / Q v 2)
  let A_P := (rigidityMatrix P_aff).submatrix rows id
  let A_Q := (rigidityMatrix Q_aff).submatrix rows id
  change A_Q.rank = A_P.rank
  let extVec : (Fin k → K) → (E → K) := fun u e => ∑ r : Fin k, if rows r = e then u r else 0
  have hext_ker : ∀ (P0 : Placement K) (u : Fin k → K),
      (((rigidityMatrix P0).submatrix rows id)ᵀ) *ᵥ u = 0 ↔ extVec u ∈ StressSpaceK P0 := by
    intro P0 u
    simp only [StressSpaceK, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor <;> intro h
    · ext c
      have hc := congrFun h c
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Pi.zero_apply] at hc ⊢
      rw [← hc]
      simp only [extVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Finset.sum_ite_eq]
    · ext c
      have hc := congrFun h c
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Pi.zero_apply] at hc ⊢
      rw [← hc]
      simp only [extVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Finset.sum_ite_eq]
  have hker_eq : ∀ u : Fin k → K,
      ((rigidityMatrix Q_aff).submatrix rows id)ᵀ *ᵥ u = 0 ↔
      ((rigidityMatrix P_aff).submatrix rows id)ᵀ *ᵥ (fun r =>
        let e := rows r
        ((P (edgeFn e).1 2 * P (edgeFn e).2 2) / (Q (edgeFn e).1 2 * Q (edgeFn e).2 2)) * u r) = 0 := by
    intro u
    rw [hext_ker Q_aff u, hext_ker P_aff]
    let σQ := (projective_stress_iso Q hz').symm
    let σP := projective_stress_iso P hz
    have heq_ext : extVec (fun r =>
        ((P (edgeFn (rows r)).1 2 * P (edgeFn (rows r)).2 2) /
          (Q (edgeFn (rows r)).1 2 * Q (edgeFn (rows r)).2 2)) * u r) =
        fun e => (P (edgeFn e).1 2 * P (edgeFn e).2 2) *
          (extVec u e / (Q (edgeFn e).1 2 * Q (edgeFn e).2 2)) := by
      ext e
      simp only [extVec, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with hr
      · subst hr; ring
      · simp
    constructor
    · intro hu
      have h1 : (fun e => extVec u e / (Q (edgeFn e).1 2 * Q (edgeFn e).2 2)) ∈ ProjStressSpace Q :=
        (σQ ⟨extVec u, hu⟩).2
      have h2 : (fun e => extVec u e / (Q (edgeFn e).1 2 * Q (edgeFn e).2 2)) ∈ ProjStressSpace P := by
        rwa [← projStressSpace_gl3_eq T hT P]
      have h3 := (σP ⟨_, h2⟩).2
      rw [heq_ext]
      exact h3
    · intro hu
      have hscal : (fun e => (P (edgeFn e).1 2 * P (edgeFn e).2 2) *
          (extVec u e / (Q (edgeFn e).1 2 * Q (edgeFn e).2 2))) ∈ StressSpaceK P_aff := by
        rw [← heq_ext]
        exact hu
      have h1 : (fun e => extVec u e / (Q (edgeFn e).1 2 * Q (edgeFn e).2 2)) ∈ ProjStressSpace P := by
        have hback := (σP.symm ⟨_, hscal⟩).2
        have hclean : (fun e => ((P (edgeFn e).1 2 * P (edgeFn e).2 2) *
            (extVec u e / (Q (edgeFn e).1 2 * Q (edgeFn e).2 2))) /
            (P (edgeFn e).1 2 * P (edgeFn e).2 2)) =
            fun e => extVec u e / (Q (edgeFn e).1 2 * Q (edgeFn e).2 2) := by
          ext e
          exact mul_div_cancel_left₀ _ (mul_ne_zero (hz _) (hz _))
        change (fun e => _ / _) ∈ ProjStressSpace P at hback
        rw [hclean] at hback
        exact hback
      have h2 : (fun e => extVec u e / (Q (edgeFn e).1 2 * Q (edgeFn e).2 2)) ∈ ProjStressSpace Q := by
        rwa [projStressSpace_gl3_eq T hT P]
      have h3 := (projective_stress_iso Q hz' ⟨_, h2⟩).2
      have hcleanQ : (fun e => (Q (edgeFn e).1 2 * Q (edgeFn e).2 2) *
          (extVec u e / (Q (edgeFn e).1 2 * Q (edgeFn e).2 2))) = extVec u := by
        ext e
        exact mul_div_cancel₀ _ (mul_ne_zero (hz' _) (hz' _))
      change (fun e => _ * _) ∈ StressSpaceK Q_aff at h3
      rw [hcleanQ] at h3
      exact h3
  let equivKer : LinearMap.ker A_Qᵀ.mulVecLin ≃ₗ[K] LinearMap.ker A_Pᵀ.mulVecLin :=
    { toFun := fun ⟨u, hu⟩ => ⟨fun r =>
        ((P (edgeFn (rows r)).1 2 * P (edgeFn (rows r)).2 2) /
          (Q (edgeFn (rows r)).1 2 * Q (edgeFn (rows r)).2 2)) * u r,
        LinearMap.mem_ker.2 ((hker_eq u).1 (LinearMap.mem_ker.1 hu))⟩
      map_add' := fun a b => by ext r; simp [mul_add]
      map_smul' := fun c a => by ext r; simp; ring
      invFun := fun ⟨v, hv⟩ => ⟨fun r =>
        ((Q (edgeFn (rows r)).1 2 * Q (edgeFn (rows r)).2 2) /
          (P (edgeFn (rows r)).1 2 * P (edgeFn (rows r)).2 2)) * v r, by
        rw [LinearMap.mem_ker] at hv ⊢
        change ((rigidityMatrix Q_aff).submatrix rows id)ᵀ *ᵥ _ = 0
        rw [hker_eq]
        have heq : (fun r => (P (edgeFn (rows r)).1 2 * P (edgeFn (rows r)).2 2) /
            (Q (edgeFn (rows r)).1 2 * Q (edgeFn (rows r)).2 2) *
            ((Q (edgeFn (rows r)).1 2 * Q (edgeFn (rows r)).2 2) /
            (P (edgeFn (rows r)).1 2 * P (edgeFn (rows r)).2 2) * v r)) = v := by
          ext r
          have hp1 := hz (edgeFn (rows r)).1; have hp2 := hz (edgeFn (rows r)).2
          have hq1 : Q (edgeFn (rows r)).1 2 ≠ 0 := hz' _
          have hq2 : Q (edgeFn (rows r)).2 2 ≠ 0 := hz' _
          field_simp [hp1, hp2, hq1, hq2]
        change ((rigidityMatrix P_aff).submatrix rows id)ᵀ *ᵥ (fun r => _) = 0
        rw [heq]
        simpa [A_P, Matrix.mulVecLin_apply] using hv⟩
      left_inv := fun ⟨u, _⟩ => by
        ext r
        have hp1 := hz (edgeFn (rows r)).1; have hp2 := hz (edgeFn (rows r)).2
        have hq1 : Q (edgeFn (rows r)).1 2 ≠ 0 := hz' _
        have hq2 : Q (edgeFn (rows r)).2 2 ≠ 0 := hz' _
        field_simp [hp1, hp2, hq1, hq2]
      right_inv := fun ⟨v, _⟩ => by
        ext r
        have hp1 := hz (edgeFn (rows r)).1; have hp2 := hz (edgeFn (rows r)).2
        have hq1 : Q (edgeFn (rows r)).1 2 ≠ 0 := hz' _
        have hq2 : Q (edgeFn (rows r)).2 2 ≠ 0 := hz' _
        field_simp [hp1, hp2, hq1, hq2] }
  have hfk := equivKer.finrank_eq
  have hQ_fin := LinearMap.finrank_range_add_finrank_ker A_Qᵀ.mulVecLin
  have hP_fin := LinearMap.finrank_range_add_finrank_ker A_Pᵀ.mulVecLin
  rw [← Matrix.rank, Matrix.rank_transpose] at hQ_fin hP_fin
  omega

end GL3Covariance

end ProjectiveStresses

end Karpenkov.Rigidity
