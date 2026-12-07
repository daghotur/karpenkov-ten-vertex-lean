import Karpenkov.Irreducibility
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Smoothness of the Full-Support Locus `U` (Eq. (5.1), Lemma 5.2, Lemma 5.3)

Formalizes Sections 5.2 and 5.3 (part 1) of Preprint 1:
1. `U_locus`: the rank-16 full-support locus `{P | rank R(P) = 16 ∧ ∀ e, rank R_{-e}(P) = 16}`.
   - Equivalence with 1-dimensional full-support stress space (`U_locus_iff_unique_full_support`).
   - Witness `P20_mem_U_locus : P_family 20 ∈ U_locus`.
   - Eq. (5.1): Gram adjugate characterization `U_locus = {P | det(R Rᵀ) = 0 ∧ ∀ e, C_{ee} > 0}`
     and rank-1 factorization `C(P) = c • (s ⊗ s)` with `c > 0` (`U_locus_eq_gramAdj`, `gramAdj_eq_pos_mul_outer`).
   - Relative openness of `U_locus` inside `{P | evalF P = 0}` (`isOpen_U_locus_in_F`).
2. Jacobi determinant derivative formula (`hasDerivAt_det_add_smul`) and rank-`(n-1)` adjugate
   rank-1 factorization (`adjugate_rank_sub_one`), giving `omegaStress_eq_zero_of_fderiv_zero`:
   at a singular point `P ∈ U_locus`, the stress matrix `Ω_s` annihilates every infinitesimal motion.
3. **Lemma 5.2** (`lemma_5_2`): 3-point local velocity rigidity lemma (non-collinear and collinear cases)
   and uniqueness of velocity extensions.
4. **Lemma 5.3** (`lemma_5_3_smooth_on_U`): the hypersurface `F = 0` is smooth (`fderiv ℝ evalF P ≠ 0`)
   at every point `P ∈ U_locus`.
-/

namespace Karpenkov.Smoothness

open Karpenkov.Graph Karpenkov.MatrixCert Karpenkov.Rigidity Karpenkov.Counterexample
open Karpenkov.Irreducibility
open Matrix
open scoped Matrix

/-! ## Section 1: The Full-Support Locus `U_locus` and Eq. (5.1) Gram Adjugate -/

private theorem vecMul_eq_mulVec_transpose {m n : Type*} [Fintype m]
    (M : Matrix m n ℝ) (v : m → ℝ) : v ᵥ* M = Mᵀ *ᵥ v := by
  ext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

private theorem finrank_pos_of_ne_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    [Module.Finite ℝ W] {S : Submodule ℝ W} {x : W} (hx : x ∈ S) (hx0 : x ≠ 0) :
    0 < Module.finrank ℝ S := by
  by_contra h0
  have hbot : S = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  rw [hbot, Submodule.mem_bot] at hx
  exact hx0 hx

/-- The rank-16 full-support locus `U` of Eq. (1.2). -/
def U_locus : Set (Placement ℝ) :=
  {P | (rigidityMatrix P).rank = 16 ∧ ∀ e : E, (rigidityMatrixDel P e).rank = 16}

/-- Gram matrix `G(P) = R(P) R(P)ᵀ` (`17 × 17` symmetric PSD). -/
def gramMatrix (P : Placement ℝ) : Matrix E E ℝ :=
  rigidityMatrix P * (rigidityMatrix P)ᵀ

/-- Gram adjugate `C(P) = adj(R(P) R(P)ᵀ)` from Eq. (5.1). -/
noncomputable def gramAdj (P : Placement ℝ) : Matrix E E ℝ :=
  (gramMatrix P).adjugate

/-- Rank-nullity for the stress space: `dim W(P) + rank R(P) = 17`. -/
theorem finrank_stressSpace_add_rank (P : Placement ℝ) :
    Module.finrank ℝ (StressSpace P) + (rigidityMatrix P).rank = 17 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (rigidityMatrix P)ᵀ)
  have hr : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (rigidityMatrix P)ᵀ)) =
      (rigidityMatrix P).rank := by
    rw [← Matrix.rank_transpose (rigidityMatrix P), Matrix.rank]
  have hcard : Module.finrank ℝ (E → ℝ) = 17 := by simp
  rw [hr, hcard] at h1
  change Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (rigidityMatrix P)ᵀ)) +
      (rigidityMatrix P).rank = 17
  omega

/-- Rank-nullity for one-row deletion `R_{-e}(P)`. -/
theorem finrank_ker_del_add_rank (P : Placement ℝ) (e : E) :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (rigidityMatrixDel P e)ᵀ)) +
      (rigidityMatrixDel P e).rank = 16 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (rigidityMatrixDel P e)ᵀ)
  have hr : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (rigidityMatrixDel P e)ᵀ)) =
      (rigidityMatrixDel P e).rank := by
    rw [← Matrix.rank_transpose (rigidityMatrixDel P e), Matrix.rank]
  have hcard : Module.finrank ℝ (Fin 16 → ℝ) = 16 := by simp
  rw [hr, hcard] at h1
  omega

/-- A vector `s ∈ StressSpace P` with `s e = 0` corresponds to `s ∘ e.succAbove ∈ ker R_{-e}(P)ᵀ`. -/
private theorem mulVec_del_transpose_iff (P : Placement ℝ) (e : E) (s : E → ℝ) (hse : s e = 0) :
    (rigidityMatrixDel P e)ᵀ *ᵥ (fun r : Fin 16 => s (e.succAbove r)) = 0 ↔
      s ∈ StressSpace P := by
  simp only [StressSpace, StressSpaceK, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have heq : (rigidityMatrixDel P e)ᵀ *ᵥ (fun r : Fin 16 => s (e.succAbove r)) =
      (rigidityMatrix P)ᵀ *ᵥ s := by
    ext col
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rigidityMatrixDel]
    have hsum := Fin.sum_univ_succAbove (fun i : E => rigidityMatrix P i col * s i) e
    rw [hse, mul_zero, zero_add] at hsum
    exact hsum.symm
  rw [heq]

/-- Extend `t : Fin 16 → ℝ` by `0` at index `e : E`. -/
def extendZeroAt (e : E) (t : Fin 16 → ℝ) : E → ℝ :=
  e.insertNth 0 t

private theorem extendZeroAt_self (e : E) (t : Fin 16 → ℝ) :
    extendZeroAt e t e = 0 := by
  simp [extendZeroAt]

private theorem extendZeroAt_succAbove (e : E) (t : Fin 16 → ℝ) (r : Fin 16) :
    extendZeroAt e t (e.succAbove r) = t r := by
  simp [extendZeroAt]

private theorem rank_del_le_rank (P : Placement ℝ) (e : E) :
    (rigidityMatrixDel P e).rank ≤ (rigidityMatrix P).rank := by
  rw [← Matrix.rank_transpose (rigidityMatrixDel P e), ← Matrix.rank_transpose (rigidityMatrix P)]
  apply Submodule.finrank_mono
  rintro y ⟨t, rfl⟩
  refine ⟨extendZeroAt e t, ?_⟩
  ext col
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    rigidityMatrixDel]
  have hsum := Fin.sum_univ_succAbove
    (fun i : E => rigidityMatrix P i col * extendZeroAt e t i) e
  rw [extendZeroAt_self, mul_zero, zero_add] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [extendZeroAt_succAbove]

/-- `(rigidityMatrixDel P e).rank = 16` iff every stress vanishing on `e` is identically zero. -/
theorem rank_del_eq_16_iff (P : Placement ℝ) (e : E) :
    (rigidityMatrixDel P e).rank = 16 ↔ ∀ s ∈ StressSpace P, s e = 0 → s = 0 := by
  have hrn := finrank_ker_del_add_rank P e
  constructor
  · intro hr16 s hs hse
    have hker0 : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (rigidityMatrixDel P e)ᵀ)) = 0 := by
      omega
    have hbot : LinearMap.ker (Matrix.mulVecLin (rigidityMatrixDel P e)ᵀ) = ⊥ :=
      Submodule.finrank_eq_zero.1 hker0
    have hmem : (fun r : Fin 16 => s (e.succAbove r)) ∈
        LinearMap.ker (Matrix.mulVecLin (rigidityMatrixDel P e)ᵀ) := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact (mulVec_del_transpose_iff P e s hse).2 hs
    rw [hbot, Submodule.mem_bot] at hmem
    ext i
    by_cases hi : i = e
    · subst hi; exact hse
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
      exact congrFun hmem r
  · intro hno
    have hbot : LinearMap.ker (Matrix.mulVecLin (rigidityMatrixDel P e)ᵀ) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro t ht
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ht
      let s := extendZeroAt e t
      have hse : s e = 0 := extendZeroAt_self e t
      have hsucc : (fun r : Fin 16 => s (e.succAbove r)) = t := funext (extendZeroAt_succAbove e t)
      have hs : s ∈ StressSpace P := by
        rw [← mulVec_del_transpose_iff P e s hse, hsucc]; exact ht
      have hs0 : s = 0 := hno s hs hse
      ext r
      have := congrFun hs0 (e.succAbove r)
      simpa [s, extendZeroAt_succAbove] using this
    have hker0 : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (rigidityMatrixDel P e)ᵀ)) = 0 := by
      rw [hbot]; exact finrank_bot ℝ _
    omega

/-- `U_locus` is precisely the locus of placements with a 1-dimensional full-support stress space. -/
theorem U_locus_iff_unique_full_support (P : Placement ℝ) :
    P ∈ U_locus ↔
      ∃ s ∈ StressSpace P, (∀ e : E, s e ≠ 0) ∧ ∀ t ∈ StressSpace P, ∃ c : ℝ, t = c • s := by
  have hrn := finrank_stressSpace_add_rank P
  constructor
  · rintro ⟨hr16, hdel⟩
    have hdim1 : Module.finrank ℝ (StressSpace P) = 1 := by omega
    obtain ⟨⟨s, hs⟩, hs_ne⟩ : ∃ x : StressSpace P, x ≠ 0 := by
      by_contra hall
      push Not at hall
      have : StressSpace P = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro x hx; exact congrArg Subtype.val (hall ⟨x, hx⟩)
      rw [this, finrank_bot] at hdim1
      omega
    have hs0 : s ≠ 0 := fun h => hs_ne (Subtype.ext h)
    refine ⟨s, hs, ?_, ?_⟩
    · intro e hse
      exact hs0 ((rank_del_eq_16_iff P e).1 (hdel e) s hs hse)
    · intro t ht
      have hspan : Submodule.span ℝ ({⟨s, hs⟩} : Set (StressSpace P)) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_singleton hs_ne, hdim1]
      have hmem : (⟨t, ht⟩ : StressSpace P) ∈ Submodule.span ℝ ({⟨s, hs⟩} : Set (StressSpace P)) := by
        rw [hspan]; trivial
      rcases Submodule.mem_span_singleton.1 hmem with ⟨c, hc⟩
      exact ⟨c, (congrArg Subtype.val hc).symm⟩
  · rintro ⟨s, hs, hfull, huniq⟩
    have hs0 : s ≠ 0 := fun h => hfull 0 (by simp [h])
    have hdim1 : Module.finrank ℝ (StressSpace P) = 1 := by
      have hspan : Submodule.span ℝ ({⟨s, hs⟩} : Set (StressSpace P)) = ⊤ := by
        rw [Submodule.eq_top_iff']
        rintro ⟨t, ht⟩
        obtain ⟨c, rfl⟩ := huniq t ht
        exact Submodule.mem_span_singleton.2 ⟨c, rfl⟩
      rw [← finrank_top (R := ℝ) (M := StressSpace P), ← hspan]
      exact finrank_span_singleton (fun h => hs0 (congrArg Subtype.val h))
    refine ⟨by omega, fun e => (rank_del_eq_16_iff P e).2 fun t ht hte => ?_⟩
    obtain ⟨c, rfl⟩ := huniq t ht
    have hce : c * s e = 0 := by simpa using hte
    rcases mul_eq_zero.1 hce with rfl | hse0
    · simp
    · exact absurd hse0 (hfull e)

/-- Every placement in `U_locus` satisfies `evalF P = 0`. -/
theorem U_locus_subset_zeroF : U_locus ⊆ {P | evalF P = 0} := by
  intro P hP
  obtain ⟨s, hs, hfull, _⟩ := (U_locus_iff_unique_full_support P).1 hP
  exact (evalF_eq_zero_iff_exists_stress P).2 ⟨s, fun h => hfull 0 (by simp [h]), hs⟩

/-- Witness `P(20) ∈ U_locus` (Section 5.3). -/
theorem P20_mem_U_locus : P_family 20 ∈ U_locus := by
  have hF0 : evalF (P_family 20) = 0 := evalF_P_family denom_20_ne_zero
  have hs_mem : cofactorStress (P_family 20) ∈ StressSpace (P_family 20) :=
    cofactorStress_mem_stressSpace hF0
  have hfull : ∀ e : E, cofactorStress (P_family 20) e ≠ 0 := P20_cofactor_ne_zero
  have hdel : ∀ e : E, (rigidityMatrixDel (P_family 20) e).rank = 16 := by
    intro e
    -- `cofactorStress P e` is `± det` of the `16 × 16` column submatrix `jColFn` of `rigidityMatrixDel P e`
    have hsub_det : (Matrix.of fun r (c : Fin 16) =>
        rigidityMatrixDel (P_family 20) e r (jColFn c)).det ≠ 0 := by
      have hcof := hfull e
      intro h0
      apply hcof
      have heq : (Matrix.of fun (r c : Fin 16) =>
          rigidityMatrixDel (P_family 20) e r (jColFn c)) =
          Matrix.of (cofactorSub (P_family 20) e) := by
        ext r c
        rfl
      rw [cofactorStress, ← heq, h0, mul_zero]
    -- A `16 × 16` submatrix of `rigidityMatrixDel` has nonzero det, hence rank 16
    have hker_bot : LinearMap.ker (Matrix.mulVecLin (rigidityMatrixDel (P_family 20) e)ᵀ) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      let M16 : Matrix (Fin 16) (Fin 16) ℝ :=
        Matrix.of fun r c => rigidityMatrixDel (P_family 20) e r (jColFn c)
      have hM16T : M16ᵀ *ᵥ v = 0 := by
        ext c
        have := congrFun hv (jColFn c)
        simpa [M16, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using this
      have hdetT : M16ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
      exact Matrix.eq_zero_of_mulVec_eq_zero hdetT hM16T
    have hrn := finrank_ker_del_add_rank (P_family 20) e
    rw [hker_bot, finrank_bot, zero_add] at hrn
    exact hrn
  have hr_le : (rigidityMatrix (P_family 20)).rank ≤ 16 := by
    have hrn := finrank_stressSpace_add_rank (P_family 20)
    have hpos : 0 < Module.finrank ℝ (StressSpace (P_family 20)) :=
      finrank_pos_of_ne_zero hs_mem (fun h => hfull 0 (by simp [h]))
    omega
  have hr_ge : 16 ≤ (rigidityMatrix (P_family 20)).rank := by
    rw [← hdel 0]
    exact rank_del_le_rank (P_family 20) 0
  exact ⟨le_antisymm hr_le hr_ge, hdel⟩

/-- `s ∈ StressSpace P` iff `G(P) *ᵥ s = 0`. -/
theorem mem_stressSpace_iff_gramMatrix_mulVec_zero (P : Placement ℝ) (s : E → ℝ) :
    s ∈ StressSpace P ↔ gramMatrix P *ᵥ s = 0 := by
  simp only [StressSpace, StressSpaceK, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h
    rw [gramMatrix, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  · intro h
    have hdot : s ⬝ᵥ (gramMatrix P *ᵥ s) = 0 := by rw [h, dotProduct_zero]
    have hsq : ∑ col : Fin 20, ((rigidityMatrix P)ᵀ *ᵥ s) col ^ 2 = 0 := by
      have h1 : s ⬝ᵥ (gramMatrix P *ᵥ s) =
          ((rigidityMatrix P)ᵀ *ᵥ s) ⬝ᵥ ((rigidityMatrix P)ᵀ *ᵥ s) := by
        rw [gramMatrix, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_eq_mulVec_transpose]
      rw [h1, dotProduct] at hdot
      simpa only [sq] using hdot
    ext col
    have hnonneg : ∀ c ∈ (Finset.univ : Finset (Fin 20)), 0 ≤ ((rigidityMatrix P)ᵀ *ᵥ s) c ^ 2 :=
      fun c _ => sq_nonneg _
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsq col (Finset.mem_univ col)
    exact sq_eq_zero_iff.1 hzero

/-- `det (G(P)) = 0 ↔ evalF P = 0`. -/
theorem det_gramMatrix_eq_zero_iff (P : Placement ℝ) :
    (gramMatrix P).det = 0 ↔ evalF P = 0 := by
  rw [evalF_eq_zero_iff_exists_stress]
  constructor
  · intro hdet
    obtain ⟨s, hs0, hGs⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    exact ⟨s, hs0, (mem_stressSpace_iff_gramMatrix_mulVec_zero P s).2 hGs⟩
  · rintro ⟨s, hs0, hs⟩
    exact Matrix.exists_mulVec_eq_zero_iff.1
      ⟨s, hs0, (mem_stressSpace_iff_gramMatrix_mulVec_zero P s).1 hs⟩

/-- Diagonal cofactor `C_{ee}(P)` equals `det (R_{-e}(P) R_{-e}(P)ᵀ)`. -/
theorem gramAdj_diag_eq_det_del (P : Placement ℝ) (e : E) :
    gramAdj P e e = (rigidityMatrixDel P e * (rigidityMatrixDel P e)ᵀ).det := by
  rw [gramAdj, Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hsign : ((-1 : ℝ) ^ (e.1 + e.1)) = 1 := by
    rw [← two_mul, pow_mul]; norm_num
  rw [hsign, one_mul]
  congr 1

/-- `C_{ee}(P) > 0 ↔ rank R_{-e}(P) = 16`. -/
theorem gramAdj_diag_pos_iff (P : Placement ℝ) (e : E) :
    0 < gramAdj P e e ↔ (rigidityMatrixDel P e).rank = 16 := by
  rw [gramAdj_diag_eq_det_del]
  let A := rigidityMatrixDel P e
  have hker_eq : ∀ v : Fin 16 → ℝ, (A * Aᵀ) *ᵥ v = 0 ↔ Aᵀ *ᵥ v = 0 := fun v => by
    constructor
    · intro h
      have hdot : v ⬝ᵥ ((A * Aᵀ) *ᵥ v) = 0 := by rw [h, dotProduct_zero]
      have h1 : v ⬝ᵥ ((A * Aᵀ) *ᵥ v) = (Aᵀ *ᵥ v) ⬝ᵥ (Aᵀ *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_eq_mulVec_transpose]
      rw [h1, dotProduct] at hdot
      ext c
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((Aᵀ *ᵥ v) j))).1
        (by simpa only [sq] using hdot) c (Finset.mem_univ c)
      exact sq_eq_zero_iff.1 this
    · intro h; rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  constructor
  · intro hpos
    have hdet_ne : (A * Aᵀ).det ≠ 0 := ne_of_gt hpos
    have hbot : LinearMap.ker (Matrix.mulVecLin Aᵀ) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      exact Matrix.eq_zero_of_mulVec_eq_zero hdet_ne ((hker_eq v).2 hv)
    have hrn := finrank_ker_del_add_rank P e
    rw [hbot, finrank_bot, zero_add] at hrn
    exact hrn
  · intro hr16
    have hrn := finrank_ker_del_add_rank P e
    have hker0 : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin Aᵀ)) = 0 := by
      dsimp only [A]; omega
    have hbot : LinearMap.ker (Matrix.mulVecLin Aᵀ) = ⊥ := Submodule.finrank_eq_zero.1 hker0
    have hposdef : (A * Aᵀ).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
      · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
      · have hAx_ne : Aᵀ *ᵥ x ≠ 0 := fun h0 => by
          have hm : x ∈ LinearMap.ker (Matrix.mulVecLin Aᵀ) := by
            rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact h0
          rw [hbot, Submodule.mem_bot] at hm
          exact hx hm
        have hdot : star x ⬝ᵥ ((A * Aᵀ) *ᵥ x) = ∑ c : Fin 20, (Aᵀ *ᵥ x) c ^ 2 := by
          rw [star_trivial, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_eq_mulVec_transpose]
          simp only [dotProduct, sq]
        rw [hdot]
        obtain ⟨c0, hc0⟩ : ∃ c0 : Fin 20, (Aᵀ *ᵥ x) c0 ≠ 0 := by
          by_contra hall; push Not at hall; exact hAx_ne (funext hall)
        exact Finset.sum_pos' (fun c _ => sq_nonneg _) ⟨c0, Finset.mem_univ _, sq_pos_of_ne_zero hc0⟩
    exact hposdef.det_pos

/-- **Eq. (5.1)**: `U = {P : det(R Rᵀ) = 0, C_{ee} > 0 for every e}`. -/
theorem U_locus_eq_gramAdj :
    U_locus = {P | (gramMatrix P).det = 0 ∧ ∀ e : E, 0 < gramAdj P e e} := by
  ext P
  simp only [Set.mem_ofPred_eq, U_locus, gramAdj_diag_pos_iff, det_gramMatrix_eq_zero_iff]
  constructor
  · rintro ⟨hr16, hdel⟩
    exact ⟨U_locus_subset_zeroF ⟨hr16, hdel⟩, hdel⟩
  · rintro ⟨hF0, hdel⟩
    refine ⟨?_, hdel⟩
    have hrn := finrank_stressSpace_add_rank P
    obtain ⟨s, hs0, hs⟩ := (evalF_eq_zero_iff_exists_stress P).1 hF0
    have hpos : 0 < Module.finrank ℝ (StressSpace P) := finrank_pos_of_ne_zero hs hs0
    have hr_le : (rigidityMatrix P).rank ≤ 16 := by omega
    have hr_ge : 16 ≤ (rigidityMatrix P).rank := by
      rw [← hdel 0]
      exact rank_del_le_rank P 0
    exact le_antisymm hr_le hr_ge

/-- On `U_locus`, the Gram adjugate `C(P)` is a positive scalar multiple of `s ⊗ s`. -/
theorem gramAdj_eq_pos_mul_outer {P : Placement ℝ} (hP : P ∈ U_locus)
    {s : E → ℝ} (hs : s ∈ StressSpace P) (hs0 : s ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ e₁ e₂ : E, gramAdj P e₁ e₂ = c * s e₁ * s e₂ := by
  obtain ⟨s₀, hs₀, hfull₀, huniq₀⟩ := (U_locus_iff_unique_full_support P).1 hP
  obtain ⟨α, rfl⟩ := huniq₀ s hs
  have hα : α ≠ 0 := fun h => hs0 (by simp [h])
  have hfull : ∀ e : E, (α • s₀) e ≠ 0 := fun e => mul_ne_zero hα (hfull₀ e)
  have huniq : ∀ t ∈ StressSpace P, ∃ c : ℝ, t = c • (α • s₀) := fun t ht => by
    obtain ⟨β, rfl⟩ := huniq₀ t ht
    exact ⟨β * α⁻¹, by ext e; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hα]⟩
  have hdet0 : (gramMatrix P).det = 0 := (det_gramMatrix_eq_zero_iff P).2 (U_locus_subset_zeroF hP)
  have hGmul : gramMatrix P * gramAdj P = 0 := by
    rw [gramAdj, Matrix.mul_adjugate, hdet0, zero_smul]
  have hcol_mem : ∀ j : E, (fun i => gramAdj P i j) ∈ StressSpace P := fun j => by
    rw [mem_stressSpace_iff_gramMatrix_mulVec_zero]
    ext i
    have := congrFun (congrFun hGmul i) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  choose a ha using fun j => huniq _ (hcol_mem j)
  have hsym : (gramAdj P)ᵀ = gramAdj P := by
    rw [gramAdj, Matrix.adjugate_transpose]
    congr 1
    rw [gramMatrix, Matrix.transpose_mul, Matrix.transpose_transpose]
  have ha_entry : ∀ i j : E, gramAdj P i j = a j * (α • s₀) i := fun i j => by
    have := congrFun (ha j) i
    simpa [Pi.smul_apply, smul_eq_mul] using this
  let c : ℝ := a 0 / (α • s₀) 0
  have heq_all : ∀ i j : E, gramAdj P i j = c * (α • s₀) i * (α • s₀) j := fun i j => by
    have h0j : a j * (α • s₀) 0 = a 0 * (α • s₀) j := by
      have h1 := ha_entry 0 j
      have h2 := ha_entry j 0
      have h3 : gramAdj P 0 j = gramAdj P j 0 := by
        have := congrFun (congrFun hsym j) 0
        simpa [Matrix.transpose_apply] using this
      linarith
    have haj : a j = c * (α • s₀) j := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, ← h0j, mul_div_cancel_right₀ _ (hfull 0)]
    rw [ha_entry i j, haj]
    ring
  have hc_pos : 0 < c := by
    have h00 : 0 < gramAdj P 0 0 := (gramAdj_diag_pos_iff P 0).2 (hP.2 0)
    rw [heq_all 0 0, mul_assoc] at h00
    have hsq : 0 < (α • s₀) 0 * (α • s₀) 0 := mul_self_pos.2 (hfull 0)
    nlinarith
  exact ⟨c, hc_pos, heq_all⟩

/-- Every entry of `gramAdj P` is a continuous function of `P : Placement ℝ`. -/
theorem continuous_gramAdj_entry (e₁ e₂ : E) :
    Continuous (fun P : Placement ℝ => gramAdj P e₁ e₂) := by
  have hcont_entry : ∀ (e : E) (c : Fin 20), Continuous (fun P : Placement ℝ => rigidityMatrix P e c) := by
    intro e c
    simp only [rigidityMatrix, Matrix.of_apply, rigidityEntry]
    split_ifs <;> fun_prop
  have hcont_G : ∀ i j : E, Continuous (fun P : Placement ℝ => gramMatrix P i j) := fun i j => by
    simp only [gramMatrix, Matrix.mul_apply, Matrix.transpose_apply]
    exact continuous_finsetSum _ fun c _ => (hcont_entry i c).mul (hcont_entry j c)
  have hcont_det : ∀ {n : ℕ} (M : Placement ℝ → Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, Continuous (fun P => M P i j)) → Continuous (fun P => (M P).det) := by
    intro n M hM
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact continuous_finsetSum _ fun σ _ =>
      continuous_const.mul (continuous_finsetProd _ fun i _ => hM (σ i) i)
  simp only [gramAdj, Matrix.adjugate_apply]
  refine hcont_det (fun P => (gramMatrix P).updateRow e₂ (Pi.single e₁ 1)) fun i j => ?_
  by_cases hi : i = e₂
  · subst hi; simp only [Matrix.updateRow_self]; exact continuous_const
  · simp only [Matrix.updateRow_ne hi]; exact hcont_G i j

/-- `U_locus` is relatively open in `{P | evalF P = 0}`. -/
theorem isOpen_U_locus_in_F :
    ∃ W : Set (Placement ℝ), IsOpen W ∧ U_locus = W ∩ {P | evalF P = 0} := by
  refine ⟨⋂ e : E, {P | 0 < gramAdj P e e},
    isOpen_iInter_of_finite fun e => isOpen_lt continuous_const (continuous_gramAdj_entry e e), ?_⟩
  rw [U_locus_eq_gramAdj]
  ext P
  simp [det_gramMatrix_eq_zero_iff, and_comm]

/-! ## Section 2: Jacobi Determinant Derivative, Rank-`(n-1)` Adjugate, and `Ω_s` -/

/-- Jacobi's formula: `d/dt|_{t=0} det(M + t • H) = ∑ k l, adj(M)_{l,k} * H_{k,l}`. -/
theorem hasDerivAt_det_add_smul {n : ℕ} (M H : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => (M + t • H).det)
      (∑ k : Fin n, ∑ l : Fin n, M.adjugate l k * H k l) 0 := by
  have hdet_eq : (fun t : ℝ => (M + t • H).det) =
      fun t => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, (M (σ i) i + t * H (σ i) i) := by
    funext t
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
  rw [hdet_eq]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      HasDerivAt (fun t : ℝ => (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, (M (σ i) i + t * H (σ i) i))
        ((Equiv.Perm.sign σ : ℝ) *
          ∑ l : Fin n, (∏ i ∈ Finset.univ.erase l, M (σ i) i) * H (σ l) l) 0 := by
    intro σ
    have hlin : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun t : ℝ => M (σ i) i + t * H (σ i) i) (H (σ i) i) 0 := fun i _ => by
      have h1 : HasDerivAt (fun t : ℝ => t * H (σ i) i) (1 * H (σ i) i) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (H (σ i) i)
      simpa using h1.const_add (M (σ i) i)
    have hprod := HasDerivAt.fun_finsetProd hlin
    simp only [zero_mul, add_zero, smul_eq_mul] at hprod
    exact hprod.const_mul (Equiv.Perm.sign σ : ℝ)
  have hsum := HasDerivAt.fun_sum fun σ (_ : σ ∈ Finset.univ) => hterm σ
  convert hsum using 1
  -- Show the algebraic identity between the permutation sum and `∑ k l, adj(M) l k * H k l`
  calc ∑ k : Fin n, ∑ l : Fin n, M.adjugate l k * H k l
      = ∑ l : Fin n, ∑ k : Fin n, (M.updateRow k (Pi.single l 1)).det * H k l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.adjugate_apply]
    _ = ∑ l : Fin n, ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℝ) * (∏ i ∈ Finset.univ.erase l, M (σ i) i) * H (σ l) l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        have hcol : ∀ k : Fin n, (M.updateRow k (Pi.single l 1)).det =
            ∑ σ : Equiv.Perm (Fin n),
              if σ l = k then (Equiv.Perm.sign σ : ℝ) * ∏ i ∈ Finset.univ.erase l, M (σ i) i else 0 := by
          intro k
          rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => ?_
          by_cases hσ : σ l = k
          · simp only [hσ, ↓reduceIte, Units.smul_def, zsmul_eq_mul]
            congr 1
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
            have hll : (M.updateRow k (Pi.single l 1)) (σ l) l = 1 := by
              rw [hσ, Matrix.updateRow_self, Pi.single_eq_same]
            rw [hll, one_mul]
            refine Finset.prod_congr rfl fun i hi => ?_
            have hne : σ i ≠ k := fun h => (Finset.mem_erase.1 hi).1 (σ.injective (h.trans hσ.symm))
            rw [Matrix.updateRow_ne hne]
          · simp only [hσ, ↓reduceIte]
            have hzero : ∏ i : Fin n, (M.updateRow k (Pi.single l 1)) (σ i) i = 0 := by
              refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm k)) ?_
              have hne : σ.symm k ≠ l := fun h => hσ (by rw [← h, σ.apply_symm_apply])
              rw [σ.apply_symm_apply, Matrix.updateRow_self, Pi.single_eq_of_ne hne]
            rw [hzero, smul_zero]
        simp_rw [hcol, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_eq_single (σ l) (fun k _ hk => by simp [Ne.symm hk])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp
    _ = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ∑ l : Fin n, (∏ i ∈ Finset.univ.erase l, M (σ i) i) * H (σ l) l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring

/-- For an `(n+1) × (n+1)` matrix `M` of rank `n` with 1D left/right kernels generated by `u, v`,
    `adj(M) = c • (v ⊗ u)` with `c ≠ 0`. -/
theorem adjugate_rank_sub_one {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (u v : Fin (n + 1) → ℝ)
    (hu : Mᵀ *ᵥ u = 0) (hv : M *ᵥ v = 0)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hker_v : ∀ w, M *ᵥ w = 0 → ∃ c : ℝ, w = c • v)
    (hker_u : ∀ w, Mᵀ *ᵥ w = 0 → ∃ c : ℝ, w = c • u) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ i j : Fin (n + 1), M.adjugate i j = c * v i * u j := by
  have hdet0 : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, hv⟩
  have hM_adj : M * M.adjugate = 0 := by rw [Matrix.mul_adjugate, hdet0, zero_smul]
  have hadj_M : M.adjugate * M = 0 := by rw [Matrix.adjugate_mul, hdet0, zero_smul]
  have hcol : ∀ j, ∃ a : ℝ, ∀ i, M.adjugate i j = a * v i := fun j => by
    have hMv : M *ᵥ (fun i => M.adjugate i j) = 0 := by
      ext r; have := congrFun (congrFun hM_adj r) j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    obtain ⟨a, ha⟩ := hker_v _ hMv
    exact ⟨a, fun i => by simpa [Pi.smul_apply, smul_eq_mul] using congrFun ha i⟩
  have hrow : ∀ i, ∃ b : ℝ, ∀ j, M.adjugate i j = b * u j := fun i => by
    have hMT : Mᵀ *ᵥ (fun j => M.adjugate i j) = 0 := by
      ext c; have := congrFun (congrFun hadj_M i) c
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using this
    obtain ⟨b, hb⟩ := hker_u _ hMT
    exact ⟨b, fun j => by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hb j⟩
  choose a ha using hcol
  choose b hb using hrow
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, u j₀ ≠ 0 := by
    by_contra h; push Not at h; exact hu0 (funext h)
  let c : ℝ := M.adjugate i₀ j₀ / (v i₀ * u j₀)
  have hform : ∀ i j, M.adjugate i j = c * v i * u j := fun i j => by
    have h1 : a j * v i₀ = b i₀ * u j := by rw [← ha j i₀, hb i₀ j]
    have h2 : a j₀ * v i₀ = M.adjugate i₀ j₀ := (ha j₀ i₀).symm
    have h3 : b i₀ * u j₀ = M.adjugate i₀ j₀ := (hb i₀ j₀).symm
    have haj : a j = c * u j := by
      dsimp only [c]
      have hbi : b i₀ = M.adjugate i₀ j₀ / u j₀ := eq_div_of_mul_eq hj₀ h3
      rw [hbi] at h1
      field_simp [hi₀, hj₀] at h1 ⊢
      linarith
    rw [ha j i, haj]; ring
  -- Prove `M.adjugate i₀ j₀ ≠ 0` by showing `(M.submatrix j₀.succAbove i₀.succAbove).det ≠ 0`
  have hadj_ne : M.adjugate i₀ j₀ ≠ 0 := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    refine mul_ne_zero (by rcases Nat.even_or_odd (j₀.1 + i₀.1) with ⟨k, hk⟩ | ⟨k, hk⟩ <;> simp [hk, pow_add, pow_mul]) ?_
    intro hsub0
    obtain ⟨w', hw'0, hMw'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hsub0
    let w : Fin (n + 1) → ℝ := i₀.insertNth 0 w'
    have hw_i0 : w i₀ = 0 := by simp [w]
    have hMw_ne : ∀ r : Fin (n + 1), r ≠ j₀ → (M *ᵥ w) r = 0 := fun r hr => by
      obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hr
      have h1 := congrFun hMw' r'
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at h1 ⊢
      have hsum := Fin.sum_univ_succAbove (fun k => M (j₀.succAbove r') k * w k) i₀
      rw [hsum, hw_i0, mul_zero, zero_add]
      simpa [w] using h1
    have hMw_j0 : (M *ᵥ w) j₀ = 0 := by
      have hdot : u ⬝ᵥ (M *ᵥ w) = 0 := by
        rw [dotProduct_mulVec, vecMul_eq_mulVec_transpose, hu, zero_dotProduct]
      rw [dotProduct, Finset.sum_eq_single j₀ (fun r _ hr => by rw [hMw_ne r hr, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)] at hdot
      exact (mul_eq_zero.1 hdot).resolve_left hj₀
    have hMw : M *ᵥ w = 0 := funext fun r => if hr : r = j₀ then hr ▸ hMw_j0 else hMw_ne r hr
    obtain ⟨α, hα⟩ := hker_v w hMw
    have hα0 : α = 0 := by
      have := congrFun hα i₀
      simp only [hw_i0, Pi.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 this.symm).resolve_right hi₀
    apply hw'0
    ext k
    have := congrFun hα (i₀.succAbove k)
    simpa [w, hα0] using this
  have hc_ne : c ≠ 0 := div_ne_zero hadj_ne (mul_ne_zero hi₀ hj₀)
  exact ⟨c, hc_ne, hform⟩

/-- Convert a velocity field `u : Placement ℝ` into a `Fin 20 → ℝ` column vector. -/
def velVec (u : Placement ℝ) : Fin 20 → ℝ := fun col =>
  let v : V := ⟨col.1 / 2, by omega⟩
  if col.1 % 2 == 0 then (u v).1 else (u v).2

/-- Inverse of `velVec`: recover `Placement ℝ` from `Fin 20 → ℝ`. -/
def ofVelVec (w : Fin 20 → ℝ) : Placement ℝ := fun v =>
  (w (colOf v 0), w (colOf v 1))

theorem velVec_ofVelVec (w : Fin 20 → ℝ) : velVec (ofVelVec w) = w := by
  ext col
  simp only [velVec, ofVelVec, colOf]
  by_cases h : col.1 % 2 = 0
  · have hb : (col.1 % 2 == 0) = true := beq_iff_eq.2 h
    simp only [hb, ↓reduceIte]
    congr 1; ext; dsimp; omega
  · have hb : (col.1 % 2 == 0) = false := beq_false_of_ne h
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    congr 1; ext; dsimp; omega

theorem ofVelVec_velVec (u : Placement ℝ) : ofVelVec (velVec u) = u := by
  ext v
  · simp [ofVelVec, velVec, colOf]
  · have h1 : (2 * v.1 + 1) / 2 = v.1 := by omega
    simp [ofVelVec, velVec, colOf, h1]

theorem velVec_add (u w : Placement ℝ) : velVec (u + w) = velVec u + velVec w := by
  ext col; simp only [velVec, Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> rfl

theorem velVec_smul (c : ℝ) (u : Placement ℝ) : velVec (c • u) = c • velVec u := by
  ext col; simp only [velVec, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; split_ifs <;> rfl

theorem velVec_sub (u w : Placement ℝ) : velVec (u - w) = velVec u - velVec w := by
  ext col; simp only [velVec, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]; split_ifs <;> rfl

/-- Explicit bar-equation expansion of `(R(P) *ᵥ velVec u) e`. -/
theorem rigidityMatrix_mulVec_velVec (P u : Placement ℝ) (e : E) :
    (rigidityMatrix P *ᵥ velVec u) e =
      ((P (edgeOf e).1).1 - (P (edgeOf e).2).1) * ((u (edgeOf e).1).1 - (u (edgeOf e).2).1) +
      ((P (edgeOf e).1).2 - (P (edgeOf e).2).2) * ((u (edgeOf e).1).2 - (u (edgeOf e).2).2) := by
  let i := (edgeOf e).1
  let j := (edgeOf e).2
  have hij : i ≠ j := edge_ne e
  have hS : ∀ col : Fin 20, col ∉ ({colOf i 0, colOf i 1, colOf j 0, colOf j 1} : Finset (Fin 20)) →
      rigidityMatrix P e col * velVec u col = 0 := fun col hnot => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    have hvi : (⟨col.1 / 2, by omega⟩ : V) ≠ i := fun h => by
      have hv : col.1 / 2 = i.1 := congrArg Fin.val h
      rcases (by omega : col.1 % 2 = 0 ∨ col.1 % 2 = 1) with hm | hm
      · exact h1 (Fin.ext (by dsimp [colOf]; omega))
      · exact h2 (Fin.ext (by dsimp [colOf]; omega))
    have hvj : (⟨col.1 / 2, by omega⟩ : V) ≠ j := fun h => by
      have hv : col.1 / 2 = j.1 := congrArg Fin.val h
      rcases (by omega : col.1 % 2 = 0 ∨ col.1 % 2 = 1) with hm | hm
      · exact h3 (Fin.ext (by dsimp [colOf]; omega))
      · exact h4 (Fin.ext (by dsimp [colOf]; omega))
    have he1 : (edgeFn e).1 = i := rfl
    have he2 : (edgeFn e).2 = j := rfl
    simp [rigidityMatrix, rigidityEntry, he1, he2, hvi, hvj]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ ({colOf i 0, colOf i 1, colOf j 0, colOf j 1} : Finset (Fin 20)))
    (fun col _ hnot => hS col hnot)]
  have hd1 : colOf i 0 ∉ ({colOf i 1, colOf j 0, colOf j 1} : Finset (Fin 20)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, colOf, Fin.ext_iff]
    refine ⟨by omega, fun h => hij (Fin.ext (by omega)), by omega⟩
  have hd2 : colOf i 1 ∉ ({colOf j 0, colOf j 1} : Finset (Fin 20)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, colOf, Fin.ext_iff]
    refine ⟨by omega, fun h => hij (Fin.ext (by omega))⟩
  have hd3 : colOf j 0 ∉ ({colOf j 1} : Finset (Fin 20)) := by
    simp only [Finset.mem_singleton, colOf, Fin.ext_iff]
    omega
  rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3, Finset.sum_singleton]
  have hdiv0 : ∀ v : V, (⟨(colOf v 0).1 / 2, by omega⟩ : V) = v := fun v => Fin.ext (by simp [colOf])
  have hdiv1 : ∀ v : V, (⟨(colOf v 1).1 / 2, by omega⟩ : V) = v := fun v => Fin.ext (by simp [colOf]; omega)
  have hmod0 : ∀ v : V, (colOf v 0).1 % 2 = 0 := fun v => by simp [colOf]
  have hmod1 : ∀ v : V, (colOf v 1).1 % 2 = 1 := fun v => by simp [colOf]
  have he1 : (edgeFn e).1 = i := rfl
  have he2 : (edgeFn e).2 = j := rfl
  have hji : (j == i) = false := beq_false_of_ne hij.symm
  have h10 : ((1 : ℕ) == 0) = false := by decide
  have h00f : ((⟨0, by omega⟩ : Fin 2) == 0) = true := rfl
  have h10f : ((⟨1, by omega⟩ : Fin 2) == 0) = false := rfl
  simp only [rigidityMatrix, Matrix.of_apply, rigidityEntry, velVec, hdiv0, hdiv1, hmod0, hmod1,
    he1, he2, hji, h10, h00f, h10f, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Symmetry of the bilinear form `R(P) *ᵥ velVec u = R(u) *ᵥ velVec P`. -/
theorem rigidityMatrix_mulVec_velVec_comm (P u : Placement ℝ) :
    rigidityMatrix P *ᵥ velVec u = rigidityMatrix u *ᵥ velVec P := by
  ext e
  rw [rigidityMatrix_mulVec_velVec, rigidityMatrix_mulVec_velVec]
  ring

/-- Linearity of `rigidityMatrix` in the placement `P`. -/
theorem rigidityMatrix_add_smul (P δ : Placement ℝ) (t : ℝ) :
    rigidityMatrix (P + t • δ) = rigidityMatrix P + t • rigidityMatrix δ := by
  ext e c
  simp only [rigidityMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    rigidityEntry, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  split_ifs <;> ring

/-- Infinitesimal rigid motion `v ↦ (tx - ω y_v, ty + ω x_v)` on a placement `P`. -/
def rigidMotionOf (P : Placement ℝ) (tx ty ω : ℝ) : Placement ℝ := fun v =>
  (tx - ω * (P v).2, ty + ω * (P v).1)

theorem velVec_rigidMotionOf (P : Placement ℝ) (tx ty ω : ℝ) :
    velVec (rigidMotionOf P tx ty ω) = rigidMotionMatrix P *ᵥ ![tx, ty, ω] := by
  ext col
  simp only [velVec, rigidMotionOf, Matrix.mulVec, dotProduct, Fin.sum_univ_three, rigidMotionMatrix]
  rcases (by omega : col.1 % 2 = 0 ∨ col.1 % 2 = 1) with hm | hm
  · have hb : (col.1 % 2 == 0) = true := beq_iff_eq.2 hm
    have hc : (⟨col.1 % 2, by omega⟩ : Fin 2) = 0 := Fin.ext hm
    simp [hb, hc]; ring
  · have hb : (col.1 % 2 == 0) = false := beq_false_of_ne (by omega)
    have hc : (⟨col.1 % 2, by omega⟩ : Fin 2) = 1 := Fin.ext hm
    have h10 : ((1 : Fin 2) == 0) = false := by decide
    simp [hb, hc, h10]; ring

theorem rigidMotionOf_in_ker (P : Placement ℝ) (tx ty ω : ℝ) :
    rigidityMatrix P *ᵥ velVec (rigidMotionOf P tx ty ω) = 0 := by
  rw [velVec_rigidMotionOf, Matrix.mulVec_mulVec, rigidityMatrix_mul_rigidMotion, Matrix.zero_mulVec]

/-- The stress-matrix action `(Ω_s u)_i = ∑_{j : ij ∈ E(G)} s_{ij} (u_i - u_j)` (Section 5.2). -/
def omegaStress (s : E → ℝ) (u : Placement ℝ) : Placement ℝ := fun v =>
  (∑ e : E,
      if (edgeOf e).1 = v then s e * ((u v).1 - (u (edgeOf e).2).1)
      else if (edgeOf e).2 = v then s e * ((u v).1 - (u (edgeOf e).1).1)
      else 0,
   ∑ e : E,
      if (edgeOf e).1 = v then s e * ((u v).2 - (u (edgeOf e).2).2)
      else if (edgeOf e).2 = v then s e * ((u v).2 - (u (edgeOf e).1).2)
      else 0)

/-- Inner product identity `⟨δ, Ω_s u⟩ = ∑ e, s_e * (R(δ) *ᵥ velVec u)_e`. -/
theorem dot_omegaStress_eq (s : E → ℝ) (δ u : Placement ℝ) :
    (∑ v : V, ((δ v).1 * (omegaStress s u v).1 + (δ v).2 * (omegaStress s u v).2)) =
      ∑ e : E, s e * (rigidityMatrix δ *ᵥ velVec u) e := by
  have hx : (∑ v : V, (δ v).1 * (omegaStress s u v).1) =
      ∑ e : E, s e * ((δ (edgeOf e).1).1 - (δ (edgeOf e).2).1) *
        ((u (edgeOf e).1).1 - (u (edgeOf e).2).1) := by
    simp only [omegaStress, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    let a := (edgeOf e).1
    let b := (edgeOf e).2
    have hab : a ≠ b := edge_ne e
    have hsplit : (∑ v : V, (δ v).1 *
        (if a = v then s e * ((u v).1 - (u b).1)
         else if b = v then s e * ((u v).1 - (u a).1) else 0)) =
        (δ a).1 * (s e * ((u a).1 - (u b).1)) + (δ b).1 * (s e * ((u b).1 - (u a).1)) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset V)) (fun v _ hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [Ne.symm hv.1, Ne.symm hv.2])]
      rw [Finset.sum_pair hab]
      simp [hab]
    rw [hsplit]; ring
  have hy : (∑ v : V, (δ v).2 * (omegaStress s u v).2) =
      ∑ e : E, s e * ((δ (edgeOf e).1).2 - (δ (edgeOf e).2).2) *
        ((u (edgeOf e).1).2 - (u (edgeOf e).2).2) := by
    simp only [omegaStress, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    let a := (edgeOf e).1
    let b := (edgeOf e).2
    have hab : a ≠ b := edge_ne e
    have hsplit : (∑ v : V, (δ v).2 *
        (if a = v then s e * ((u v).2 - (u b).2)
         else if b = v then s e * ((u v).2 - (u a).2) else 0)) =
        (δ a).2 * (s e * ((u a).2 - (u b).2)) + (δ b).2 * (s e * ((u b).2 - (u a).2)) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset V)) (fun v _ hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [Ne.symm hv.1, Ne.symm hv.2])]
      rw [Finset.sum_pair hab]
      simp [hab]
    rw [hsplit]; ring
  rw [Finset.sum_add_distrib, hx, hy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [rigidityMatrix_mulVec_velVec]; ring

/-- By equilibrium, `Ω_s` annihilates every infinitesimal rigid motion. -/
theorem omegaStress_rigidMotion_eq_zero {P : Placement ℝ} {s : E → ℝ} (hs : s ∈ StressSpace P)
    (tx ty ω : ℝ) :
    omegaStress s (rigidMotionOf P tx ty ω) = 0 := by
  have heq := (mem_stressSpace_iff P s).1 hs
  ext v
  · have hv2 := (heq v).2
    simp only [omegaStress, rigidMotionOf, Pi.zero_apply, Prod.fst_zero]
    have hterm : ∀ e : E,
        (if (edgeOf e).1 = v then s e * (tx - ω * (P v).2 - (tx - ω * (P (edgeOf e).2).2))
         else if (edgeOf e).2 = v then s e * (tx - ω * (P v).2 - (tx - ω * (P (edgeOf e).1).2))
         else 0) =
        ω * (if (edgeOf e).1 = v then s e * ((P (edgeOf e).2).2 - (P v).2)
             else if (edgeOf e).2 = v then s e * ((P (edgeOf e).1).2 - (P v).2)
             else 0) := fun e => by split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum, hv2, mul_zero]
  · have hv1 := (heq v).1
    simp only [omegaStress, rigidMotionOf, Pi.zero_apply, Prod.snd_zero]
    have hterm : ∀ e : E,
        (if (edgeOf e).1 = v then s e * (ty + ω * (P v).1 - (ty + ω * (P (edgeOf e).2).1))
         else if (edgeOf e).2 = v then s e * (ty + ω * (P v).1 - (ty + ω * (P (edgeOf e).1).1))
         else 0) =
        (-ω) * (if (edgeOf e).1 = v then s e * ((P (edgeOf e).2).1 - (P v).1)
                else if (edgeOf e).2 = v then s e * ((P (edgeOf e).1).1 - (P v).1)
                else 0) := fun e => by split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum, hv1, mul_zero]

theorem omegaStress_sub (s : E → ℝ) (u w : Placement ℝ) :
    omegaStress s (u - w) = omegaStress s u - omegaStress s w := by
  ext v
  · simp only [omegaStress, Pi.sub_apply, Prod.fst_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  · simp only [omegaStress, Pi.sub_apply, Prod.snd_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring

/-- No zero-length bar exists at any placement in `U_locus`. -/
theorem no_zero_length_bar_of_mem_U {P : Placement ℝ} (hP : P ∈ U_locus) (e : E) :
    P (edgeOf e).1 ≠ P (edgeOf e).2 := by
  intro heq
  -- A zero-length bar `e` supports `Pi.single e 1 ∈ StressSpace P`
  have hsingle : (Pi.single e (1 : ℝ) : E → ℝ) ∈ StressSpace P := by
    rw [mem_stressSpace_iff]
    intro v
    constructor
    · refine Finset.sum_eq_zero fun e' _ => ?_
      by_cases h : e' = e
      · subst h
        split_ifs with h1 h2
        · rw [← h1, heq, sub_self, mul_zero]
        · rw [← h2, ← heq, sub_self, mul_zero]
        · rfl
      · simp [Pi.single_eq_of_ne h]
    · refine Finset.sum_eq_zero fun e' _ => ?_
      by_cases h : e' = e
      · subst h
        split_ifs with h1 h2
        · rw [← h1, heq, sub_self, mul_zero]
        · rw [← h2, ← heq, sub_self, mul_zero]
        · rfl
      · simp [Pi.single_eq_of_ne h]
  obtain ⟨s, hs, hfull, huniq⟩ := (U_locus_iff_unique_full_support P).1 hP
  obtain ⟨c, hc⟩ := huniq _ hsingle
  -- Pick another edge `e' ≠ e`
  let e' : E := if e = 0 then 1 else 0
  have he' : e' ≠ e := by
    dsimp [e']
    split_ifs with h
    · subst h; decide
    · exact Ne.symm h
  have h0 : c * s e' = 0 := by
    have := congrFun hc e'
    simpa [Pi.single_eq_of_ne he', Pi.smul_apply, smul_eq_mul] using this.symm
  have hc0 : c = 0 := (mul_eq_zero.1 h0).resolve_right (hfull e')
  have h1 := congrFun hc e
  simp [hc0] at h1

/-- Every placement `P ∈ U_locus` admits a nonrigid infinitesimal motion `u`
    (`R(P) *ᵥ velVec u = 0` and `∀ tx ty ω, u ≠ rigidMotionOf P tx ty ω`). -/
theorem exists_nonrigid_motion_of_mem_U {P : Placement ℝ} (hP : P ∈ U_locus) :
    ∃ u : Placement ℝ, rigidityMatrix P *ᵥ velVec u = 0 ∧
      ∀ tx ty ω : ℝ, u ≠ rigidMotionOf P tx ty ω := by
  have hdim_ker : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (rigidityMatrix P))) = 4 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (rigidityMatrix P))
    have hr : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (rigidityMatrix P))) = 16 := by
      simpa [Matrix.rank] using hP.1
    have h20 : Module.finrank ℝ (Fin 20 → ℝ) = 20 := by simp
    omega
  let Rsub : Submodule ℝ (Fin 20 → ℝ) := LinearMap.range (Matrix.mulVecLin (rigidMotionMatrix P))
  have hR_le : Rsub ≤ LinearMap.ker (Matrix.mulVecLin (rigidityMatrix P)) := by
    rintro w ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      rigidityMatrix_mul_rigidMotion, Matrix.zero_mulVec]
  have hR_dim : Module.finrank ℝ Rsub ≤ 3 := by
    calc Module.finrank ℝ Rsub
        ≤ Module.finrank ℝ (Fin 3 → ℝ) := LinearMap.finrank_range_le _
      _ = 3 := by simp
  have hne : Rsub ≠ LinearMap.ker (Matrix.mulVecLin (rigidityMatrix P)) := by
    intro heq; rw [heq, hdim_ker] at hR_dim; omega
  have hlt : Rsub < LinearMap.ker (Matrix.mulVecLin (rigidityMatrix P)) := lt_of_le_of_ne hR_le hne
  obtain ⟨w, hw_ker, hw_not⟩ := SetLike.exists_of_lt hlt
  refine ⟨ofVelVec w, ?_, ?_⟩
  · rw [velVec_ofVelVec]; exact hw_ker
  · intro tx ty ω heq
    apply hw_not
    refine ⟨![tx, ty, ω], ?_⟩
    rw [Matrix.mulVecLin_apply, ← velVec_rigidMotionOf, ← heq, velVec_ofVelVec]

/-- **Singularity condition on `U_locus`**: if `P ∈ U_locus` has `fderiv ℝ evalF P = 0`,
    then `Ω_s u = 0` for every stress `s ∈ StressSpace P` and every infinitesimal motion `u`. -/
theorem omegaStress_eq_zero_of_fderiv_zero {P : Placement ℝ} (hP : P ∈ U_locus)
    (hsing : fderiv ℝ (fun Q : Placement ℝ => evalF Q) P = 0)
    {s : E → ℝ} (hs : s ∈ StressSpace P)
    {u : Placement ℝ} (hu : rigidityMatrix P *ᵥ velVec u = 0) :
    omegaStress s u = 0 := by
  by_cases hs0 : s = 0
  · subst hs0; ext v <;> simp [omegaStress]
  by_cases hu_rig : ∃ tx ty ω : ℝ, u = rigidMotionOf P tx ty ω
  · rcases hu_rig with ⟨tx, ty, ω, rfl⟩
    exact omegaStress_rigidMotion_eq_zero hs tx ty ω
  push Not at hu_rig
  -- Edge 0 has endpoints `0, 1`, which are distinct by `no_zero_length_bar_of_mem_U`
  have h01 : P 0 ≠ P 1 := no_zero_length_bar_of_mem_U hP 0
  have hab : (0 : V) ≠ 1 := by decide
  obtain ⟨useY, hsep⟩ : ∃ useY : Bool, (if useY then (P 0).2 - (P 1).2 else (P 1).1 - (P 0).1) ≠ 0 := by
    by_cases hx : (P 1).1 - (P 0).1 ≠ 0
    · exact ⟨false, hx⟩
    · push Not at hx
      refine ⟨true, fun hy => ?_⟩
      simp only [↓reduceIte] at hy
      exact h01 (Prod.ext (by linarith) (by linarith))
  -- Subtract a rigid motion from `u` to pin its 3 coordinates `pinCol 0 1 useY`
  let Mpin := rigidMotionPinnedBlock 0 1 useY P
  have hMpin_det : Mpin.det ≠ 0 := by rw [det_rigidMotionPinnedBlock]; exact hsep
  let b_pin : Fin 3 → ℝ := fun t => velVec u (pinCol 0 1 useY t)
  let coef : Fin 3 → ℝ := Mpin⁻¹ *ᵥ b_pin
  have hcoef : Mpin *ᵥ coef = b_pin := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Mpin (isUnit_iff_ne_zero.2 hMpin_det), Matrix.one_mulVec]
  let u_pin : Placement ℝ := u - rigidMotionOf P (coef 0) (coef 1) (coef 2)
  have hu_pin_ker : rigidityMatrix P *ᵥ velVec u_pin = 0 := by
    rw [velVec_sub, Matrix.mulVec_sub, hu, rigidMotionOf_in_ker, sub_self]
  have hu_pin_ne : u_pin ≠ 0 := fun h0 => hu_rig (coef 0) (coef 1) (coef 2) (sub_eq_zero.1 h0)
  have hu_pin_zero_at : ∀ t : Fin 3, velVec u_pin (pinCol 0 1 useY t) = 0 := fun t => by
    rw [velVec_sub, Pi.sub_apply, velVec_rigidMotionOf]
    have h3 : (rigidMotionMatrix P *ᵥ ![coef 0, coef 1, coef 2]) (pinCol 0 1 useY t) =
        (Mpin *ᵥ coef) t := by
      simp [Mpin, rigidMotionPinnedBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [h3, hcoef]
    exact sub_self _
  let M : Matrix E (Fin 17) ℝ := pinnedMatrixAt 0 1 hab useY P
  let v_pin : Fin 17 → ℝ := fun c => velVec u_pin (unpinCol 0 1 hab useY c)
  have hv_pin_ne : v_pin ≠ 0 := fun h0 => by
    apply hu_pin_ne
    rw [← ofVelVec_velVec u_pin]
    have hvec0 : velVec u_pin = 0 := by
      ext col
      obtain ⟨x, rfl⟩ := (pinnedSplit hab useY).surjective col
      rcases x with c | t
      · exact congrFun h0 c
      · exact hu_pin_zero_at t
    rw [hvec0]; ext v <;> simp [ofVelVec]
  have hMv : M *ᵥ v_pin = 0 := by
    ext e
    have hfull := congrFun hu_pin_ker e
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hfull ⊢
    rw [← Equiv.sum_comp (pinnedSplit hab useY), Fintype.sum_sum_type] at hfull
    have hright : (∑ t : Fin 3, rigidityMatrix P e (pinCol 0 1 useY t) * velVec u_pin (pinCol 0 1 useY t)) = 0 :=
      Finset.sum_eq_zero fun t _ => by rw [hu_pin_zero_at t, mul_zero]
    simpa [M, v_pin, pinnedMatrixAt, pinnedSplit_inl, pinnedSplit_inr, hright] using hfull
  have hMs : Mᵀ *ᵥ s = 0 := by
    ext c
    have hs' : (rigidityMatrix P)ᵀ *ᵥ s = 0 := hs
    simpa [M, pinnedMatrixAt, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
      congrFun hs' (unpinCol 0 1 hab useY c)
  -- `M` has rank 16, hence 1D left and right kernels
  have hM_rank : M.rank = 16 := by
    rw [← hP.1]
    exact rank_submatrix_pinned (id : Fin 17 → E) 0 1 hab useY P hsep
  have hker_v : ∀ w : Fin 17 → ℝ, M *ᵥ w = 0 → ∃ α : ℝ, w = α • v_pin := by
    have hdim1 : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin M)) = 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
      have hr : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin M)) = 16 := hM_rank
      have h17 : Module.finrank ℝ (Fin 17 → ℝ) = 17 := by simp
      omega
    have hv_mem : v_pin ∈ LinearMap.ker (Matrix.mulVecLin M) := hMv
    have hv_sub_ne : (⟨v_pin, hv_mem⟩ : LinearMap.ker (Matrix.mulVecLin M)) ≠ 0 :=
      fun h => hv_pin_ne (congrArg Subtype.val h)
    have hspan : Submodule.span ℝ ({⟨v_pin, hv_mem⟩} : Set (LinearMap.ker (Matrix.mulVecLin M))) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hv_sub_ne, hdim1]
    intro w hw
    have hm : (⟨w, hw⟩ : LinearMap.ker (Matrix.mulVecLin M)) ∈
        Submodule.span ℝ ({⟨v_pin, hv_mem⟩} : Set (LinearMap.ker (Matrix.mulVecLin M))) := by
      rw [hspan]; trivial
    rcases Submodule.mem_span_singleton.1 hm with ⟨α, hα⟩
    exact ⟨α, (congrArg Subtype.val hα).symm⟩
  have hker_u : ∀ w : E → ℝ, Mᵀ *ᵥ w = 0 → ∃ α : ℝ, w = α • s := by
    have hdim1 : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin Mᵀ)) = 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Mᵀ)
      have hr : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin Mᵀ)) = 16 := by
        rw [← Matrix.rank_transpose M] at hM_rank; exact hM_rank
      have h17 : Module.finrank ℝ (E → ℝ) = 17 := by simp
      omega
    have hs_mem : s ∈ LinearMap.ker (Matrix.mulVecLin Mᵀ) := hMs
    have hs_sub_ne : (⟨s, hs_mem⟩ : LinearMap.ker (Matrix.mulVecLin Mᵀ)) ≠ 0 :=
      fun h => hs0 (congrArg Subtype.val h)
    have hspan : Submodule.span ℝ ({⟨s, hs_mem⟩} : Set (LinearMap.ker (Matrix.mulVecLin Mᵀ))) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hs_sub_ne, hdim1]
    intro w hw
    have hm : (⟨w, hw⟩ : LinearMap.ker (Matrix.mulVecLin Mᵀ)) ∈
        Submodule.span ℝ ({⟨s, hs_mem⟩} : Set (LinearMap.ker (Matrix.mulVecLin Mᵀ))) := by
      rw [hspan]; trivial
    rcases Submodule.mem_span_singleton.1 hm with ⟨α, hα⟩
    exact ⟨α, (congrArg Subtype.val hα).symm⟩
  obtain ⟨c0, hc0_ne, hadj_eq⟩ := adjugate_rank_sub_one M s v_pin hMs hMv hs0 hv_pin_ne hker_v hker_u
  -- Now test against every direction `δ : Placement ℝ`
  have hdot0 : ∀ δ : Placement ℝ,
      (∑ v : V, ((δ v).1 * (omegaStress s u_pin v).1 + (δ v).2 * (omegaStress s u_pin v).2)) = 0 := by
    intro δ
    let H : Matrix E (Fin 17) ℝ := pinnedMatrixAt 0 1 hab useY δ
    have hlin_mat : ∀ t : ℝ, pinnedMatrixAt 0 1 hab useY (P + t • δ) = M + t • H := fun t => by
      ext e c
      simp [M, H, pinnedMatrixAt, rigidityMatrix_add_smul]
    have hderiv1 : HasDerivAt (fun t : ℝ => (pinnedMatrixAt 0 1 hab useY (P + t • δ)).det)
        (∑ e : E, ∑ l : Fin 17, M.adjugate l e * H e l) 0 := by
      simpa only [hlin_mat] using hasDerivAt_det_add_smul M H
    -- On the other hand, `(pinnedMatrixAt 0 1 hab useY Q).det = sgn * sep(Q) * evalF Q` has deriv 0 at `t = 0`
    obtain ⟨sgn, hsgn⟩ := pinnedDet_eq_tieDown_F 0 1 hab useY
    have hdet_fac : ∀ t : ℝ, (pinnedMatrixAt 0 1 hab useY (P + t • δ)).det =
        (sgn : ℝ) * (if useY then ((P + t • δ) 0).2 - ((P + t • δ) 1).2
                     else ((P + t • δ) 1).1 - ((P + t • δ) 0).1) * evalF (P + t • δ) := by
      intro t
      have h1 := congr_arg (MvPolynomial.aeval (coordVec (P + t • δ))) hsgn
      have hmat : MvPolynomial.aeval (coordVec (P + t • δ)) (pinnedMatrixAt 0 1 hab useY polyPlacement).det =
          (pinnedMatrixAt 0 1 hab useY (P + t • δ)).det := by
        rw [AlgHom.map_det]
        congr 1; ext e c
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, pinnedMatrixAt, rigidityMatrix, Matrix.of_apply,
          rigidityEntry, polyPlacement]
        split_ifs <;> simp only [map_sub, MvPolynomial.aeval_X, map_zero] <;> rfl
      rw [hmat] at h1
      rw [h1]
      cases useY <;> simp [evalF, coordVec, mul_assoc]
    have hγ : HasDerivAt (fun t : ℝ => P + t • δ) δ (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add P
    have hF_deriv : HasDerivAt (fun t : ℝ => evalF (P + t • δ)) 0 (0 : ℝ) := by
      have hfd := (differentiable_evalF P).hasFDerivAt
      rw [hsing] at hfd
      have hfd' : HasFDerivAt (fun Q : Placement ℝ => evalF Q) (0 : Placement ℝ →L[ℝ] ℝ) (P + (0 : ℝ) • δ) := by
        simpa using hfd
      have hcomp := hfd'.comp_hasDerivAt (0 : ℝ) hγ
      rw [_root_.zero_apply] at hcomp
      exact hcomp
    have hsep_deriv : ∃ dsep : ℝ, HasDerivAt
        (fun t : ℝ => (sgn : ℝ) * (if useY then ((P + t • δ) 0).2 - ((P + t • δ) 1).2
                                   else ((P + t • δ) 1).1 - ((P + t • δ) 0).1)) dsep (0 : ℝ) := by
      cases useY
      · refine ⟨(sgn : ℝ) * ((δ 1).1 - (δ 0).1), ?_⟩
        have h1 : HasDerivAt (fun t : ℝ => ((P 1).1 + t * (δ 1).1) - ((P 0).1 + t * (δ 0).1))
            ((δ 1).1 - (δ 0).1) (0 : ℝ) := by
          have ha : HasDerivAt (fun t : ℝ => (P 1).1 + t * (δ 1).1) (δ 1).1 (0 : ℝ) := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ 1).1).const_add (P 1).1
          have hb : HasDerivAt (fun t : ℝ => (P 0).1 + t * (δ 0).1) (δ 0).1 (0 : ℝ) := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ 0).1).const_add (P 0).1
          exact ha.fun_sub hb
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1.const_mul (sgn : ℝ)
      · refine ⟨(sgn : ℝ) * ((δ 0).2 - (δ 1).2), ?_⟩
        have h1 : HasDerivAt (fun t : ℝ => ((P 0).2 + t * (δ 0).2) - ((P 1).2 + t * (δ 1).2))
            ((δ 0).2 - (δ 1).2) (0 : ℝ) := by
          have ha : HasDerivAt (fun t : ℝ => (P 0).2 + t * (δ 0).2) (δ 0).2 (0 : ℝ) := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ 0).2).const_add (P 0).2
          have hb : HasDerivAt (fun t : ℝ => (P 1).2 + t * (δ 1).2) (δ 1).2 (0 : ℝ) := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ 1).2).const_add (P 1).2
          exact ha.fun_sub hb
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1.const_mul (sgn : ℝ)
    obtain ⟨dsep, hsep_d⟩ := hsep_deriv
    have hFP0 : evalF P = 0 := U_locus_subset_zeroF hP
    have hderiv2 : HasDerivAt (fun t : ℝ => (pinnedMatrixAt 0 1 hab useY (P + t • δ)).det) 0 (0 : ℝ) := by
      have hmul := hsep_d.fun_mul hF_deriv
      simp only [zero_smul, add_zero, hFP0, mul_zero] at hmul
      simpa only [hdet_fac] using hmul
    have hsum0 : (∑ e : E, ∑ l : Fin 17, M.adjugate l e * H e l) = 0 :=
      hderiv1.unique hderiv2
    have hrewrite : (∑ e : E, ∑ l : Fin 17, M.adjugate l e * H e l) =
        c0 * ∑ e : E, s e * (rigidityMatrix δ *ᵥ velVec u_pin) e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hrow_eq : (rigidityMatrix δ *ᵥ velVec u_pin) e = ∑ l : Fin 17, H e l * v_pin l := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Equiv.sum_comp (pinnedSplit hab useY), Fintype.sum_sum_type]
        have hright : (∑ t : Fin 3, rigidityMatrix δ e (pinCol 0 1 useY t) * velVec u_pin (pinCol 0 1 useY t)) = 0 :=
          Finset.sum_eq_zero fun t _ => by rw [hu_pin_zero_at t, mul_zero]
        simp [H, v_pin, pinnedMatrixAt, pinnedSplit_inl, pinnedSplit_inr, hright]
      rw [hrow_eq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hadj_eq l e]; ring
    rw [hrewrite] at hsum0
    have hsum_e : ∑ e : E, s e * (rigidityMatrix δ *ᵥ velVec u_pin) e = 0 :=
      (mul_eq_zero.1 hsum0).resolve_left hc0_ne
    rw [dot_omegaStress_eq]; exact hsum_e
  -- Recover `omegaStress s u_pin = 0` by testing coordinate basis vectors `δ`
  have hupin0 : omegaStress s u_pin = 0 := by
    ext v
    · have h1 := hdot0 (Pi.single v (1, 0))
      rw [Finset.sum_eq_single v (fun w _ hw => by simp [Pi.single_eq_of_ne hw])
        (fun h => absurd (Finset.mem_univ _) h)] at h1
      simpa using h1
    · have h1 := hdot0 (Pi.single v (0, 1))
      rw [Finset.sum_eq_single v (fun w _ hw => by simp [Pi.single_eq_of_ne hw])
        (fun h => absurd (Finset.mem_univ _) h)] at h1
      simpa using h1
  have hdiff : omegaStress s u_pin = omegaStress s u := by
    dsimp only [u_pin]
    rw [omegaStress_sub, omegaStress_rigidMotion_eq_zero hs, sub_zero]
  rw [← hdiff]; exact hupin0

/-! ## Section 3: Lemma 5.2 (Local Three-Point Velocity Lemma) -/

/-- Two-dimensional spanning condition for the 3 directions `q₁ - p, q₂ - p, q₃ - p`:
    not all three are collinear with `p`. -/
def SpansPlane3 (p q₁ q₂ q₃ : ℝ × ℝ) : Prop :=
  det2 (q₁.1 - p.1, q₁.2 - p.2) (q₂.1 - p.1, q₂.2 - p.2) ≠ 0 ∨
  det2 (q₁.1 - p.1, q₁.2 - p.2) (q₃.1 - p.1, q₃.2 - p.2) ≠ 0 ∨
  det2 (q₂.1 - p.1, q₂.2 - p.2) (q₃.1 - p.1, q₃.2 - p.2) ≠ 0

/-- **Lemma 5.2 (Preprint 1, Section 5.2)**:
    If `q₁, q₂, q₃ ∈ ℝ²` are three distinct points with velocities `u₁, u₂, u₃` such that
    for every `p` where `q₁ - p, q₂ - p, q₃ - p` span `ℝ²`, there exists `w` satisfying
    `(p - q_i) · (w - u_i) = 0`, then `u₁, u₂, u₃` are restrictions of a single infinitesimal
    rigid motion, and for every such `p` the extension `w` is uniquely determined by that motion. -/
theorem lemma_5_2 (q₁ q₂ q₃ u₁ u₂ u₃ : ℝ × ℝ)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (hext : ∀ p : ℝ × ℝ, SpansPlane3 p q₁ q₂ q₃ →
      ∃ w : ℝ × ℝ,
        (p.1 - q₁.1) * (w.1 - u₁.1) + (p.2 - q₁.2) * (w.2 - u₁.2) = 0 ∧
        (p.1 - q₂.1) * (w.1 - u₂.1) + (p.2 - q₂.2) * (w.2 - u₂.2) = 0 ∧
        (p.1 - q₃.1) * (w.1 - u₃.1) + (p.2 - q₃.2) * (w.2 - u₃.2) = 0) :
    ∃ (tx ty ω : ℝ),
      u₁ = (tx - ω * q₁.2, ty + ω * q₁.1) ∧
      u₂ = (tx - ω * q₂.2, ty + ω * q₂.1) ∧
      u₃ = (tx - ω * q₃.2, ty + ω * q₃.1) ∧
      ∀ (p w : ℝ × ℝ), SpansPlane3 p q₁ q₂ q₃ →
        (p.1 - q₁.1) * (w.1 - u₁.1) + (p.2 - q₁.2) * (w.2 - u₁.2) = 0 →
        (p.1 - q₂.1) * (w.1 - u₂.1) + (p.2 - q₂.2) * (w.2 - u₂.2) = 0 →
        (p.1 - q₃.1) * (w.1 - u₃.1) + (p.2 - q₃.2) * (w.2 - u₃.2) = 0 →
        w = (tx - ω * p.2, ty + ω * p.1) := by
  -- Helper: uniqueness of `w` once `(tx, ty, ω)` is found
  have huniq_ext : ∀ (tx ty ω : ℝ),
      u₁ = (tx - ω * q₁.2, ty + ω * q₁.1) →
      u₂ = (tx - ω * q₂.2, ty + ω * q₂.1) →
      u₃ = (tx - ω * q₃.2, ty + ω * q₃.1) →
      ∀ (p w : ℝ × ℝ), SpansPlane3 p q₁ q₂ q₃ →
        (p.1 - q₁.1) * (w.1 - u₁.1) + (p.2 - q₁.2) * (w.2 - u₁.2) = 0 →
        (p.1 - q₂.1) * (w.1 - u₂.1) + (p.2 - q₂.2) * (w.2 - u₂.2) = 0 →
        (p.1 - q₃.1) * (w.1 - u₃.1) + (p.2 - q₃.2) * (w.2 - u₃.2) = 0 →
        w = (tx - ω * p.2, ty + ω * p.1) := by
    intro tx ty ω hu1 hu2 hu3 p w hsp e1 e2 e3
    let δx := w.1 - (tx - ω * p.2)
    let δy := w.2 - (ty + ω * p.1)
    have h1 : (q₁.1 - p.1) * δx + (q₁.2 - p.2) * δy = 0 := by
      rw [hu1] at e1; dsimp only [δx, δy]; linarith
    have h2 : (q₂.1 - p.1) * δx + (q₂.2 - p.2) * δy = 0 := by
      rw [hu2] at e2; dsimp only [δx, δy]; linarith
    have h3 : (q₃.1 - p.1) * δx + (q₃.2 - p.2) * δy = 0 := by
      rw [hu3] at e3; dsimp only [δx, δy]; linarith
    have hsolve : ∀ (a₁ a₂ b₁ b₂ : ℝ), a₁ * b₂ - a₂ * b₁ ≠ 0 →
        a₁ * δx + a₂ * δy = 0 → b₁ * δx + b₂ * δy = 0 → δx = 0 ∧ δy = 0 := fun a₁ a₂ b₁ b₂ hdet ha hb => by
      have hx : (a₁ * b₂ - a₂ * b₁) * δx = 0 := by linear_combination b₂ * ha - a₂ * hb
      have hy : (a₁ * b₂ - a₂ * b₁) * δy = 0 := by linear_combination -b₁ * ha + a₁ * hb
      exact ⟨(mul_eq_zero.1 hx).resolve_left hdet, (mul_eq_zero.1 hy).resolve_left hdet⟩
    have hδ : δx = 0 ∧ δy = 0 := by
      rcases hsp with h | h | h
      · exact hsolve _ _ _ _ h h1 h2
      · exact hsolve _ _ _ _ h h1 h3
      · exact hsolve _ _ _ _ h h2 h3
    exact Prod.ext (by dsimp only [δx] at hδ; linarith) (by dsimp only [δy] at hδ; linarith)
  by_cases hcol : det2 (q₂.1 - q₁.1, q₂.2 - q₁.2) (q₃.1 - q₁.1, q₃.2 - q₁.2) ≠ 0
  · -- Case 1: Non-collinear triangle; test midpoints
    have hmid12 : (q₁.1 - q₂.1) * (u₁.1 - u₂.1) + (q₁.2 - q₂.2) * (u₁.2 - u₂.2) = 0 := by
      let p : ℝ × ℝ := ((q₁.1 + q₂.1) / 2, (q₁.2 + q₂.2) / 2)
      have hsp : SpansPlane3 p q₁ q₂ q₃ := Or.inr (Or.inl (by
        intro h0; apply hcol
        simp only [det2, p] at h0 ⊢; linarith))
      obtain ⟨w, e1, e2, _⟩ := hext p hsp
      dsimp only [p] at e1 e2; linarith
    have hmid13 : (q₁.1 - q₃.1) * (u₁.1 - u₃.1) + (q₁.2 - q₃.2) * (u₁.2 - u₃.2) = 0 := by
      let p : ℝ × ℝ := ((q₁.1 + q₃.1) / 2, (q₁.2 + q₃.2) / 2)
      have hsp : SpansPlane3 p q₁ q₂ q₃ := Or.inl (by
        intro h0; apply hcol
        simp only [det2, p] at h0 ⊢; linarith)
      obtain ⟨w, e1, _, e3⟩ := hext p hsp
      dsimp only [p] at e1 e3; linarith
    have hmid23 : (q₂.1 - q₃.1) * (u₂.1 - u₃.1) + (q₂.2 - q₃.2) * (u₂.2 - u₃.2) = 0 := by
      let p : ℝ × ℝ := ((q₂.1 + q₃.1) / 2, (q₂.2 + q₃.2) / 2)
      have hsp : SpansPlane3 p q₁ q₂ q₃ := Or.inl (by
        intro h0; apply hcol
        simp only [det2, p] at h0 ⊢; linarith)
      obtain ⟨w, _, e2, e3⟩ := hext p hsp
      dsimp only [p] at e2 e3; linarith
    -- Solve for `ω` from `q₂ - q₁ ≠ 0`
    have hr12 : (q₂.1 - q₁.1) ^ 2 + (q₂.2 - q₁.2) ^ 2 ≠ 0 := fun h0 => by
      have hx : q₂.1 - q₁.1 = 0 := by nlinarith [sq_nonneg (q₂.1 - q₁.1), sq_nonneg (q₂.2 - q₁.2)]
      have hy : q₂.2 - q₁.2 = 0 := by nlinarith [sq_nonneg (q₂.1 - q₁.1), sq_nonneg (q₂.2 - q₁.2)]
      exact h12 (Prod.ext (by linarith) (by linarith))
    have hr13 : (q₃.1 - q₁.1) ^ 2 + (q₃.2 - q₁.2) ^ 2 ≠ 0 := fun h0 => by
      have hx : q₃.1 - q₁.1 = 0 := by nlinarith [sq_nonneg (q₃.1 - q₁.1), sq_nonneg (q₃.2 - q₁.2)]
      have hy : q₃.2 - q₁.2 = 0 := by nlinarith [sq_nonneg (q₃.1 - q₁.1), sq_nonneg (q₃.2 - q₁.2)]
      exact h13 (Prod.ext (by linarith) (by linarith))
    let ω := (-(q₂.2 - q₁.2) * (u₂.1 - u₁.1) + (q₂.1 - q₁.1) * (u₂.2 - u₁.2)) /
      ((q₂.1 - q₁.1) ^ 2 + (q₂.2 - q₁.2) ^ 2)
    let ω' := (-(q₃.2 - q₁.2) * (u₃.1 - u₁.1) + (q₃.1 - q₁.1) * (u₃.2 - u₁.2)) /
      ((q₃.1 - q₁.1) ^ 2 + (q₃.2 - q₁.2) ^ 2)
    have hu2x : u₂.1 - u₁.1 = -ω * (q₂.2 - q₁.2) := by
      dsimp only [ω]; field_simp [hr12]; linear_combination (q₂.1 - q₁.1) * hmid12
    have hu2y : u₂.2 - u₁.2 = ω * (q₂.1 - q₁.1) := by
      dsimp only [ω]; field_simp [hr12]; linear_combination (q₂.2 - q₁.2) * hmid12
    have hu3x : u₃.1 - u₁.1 = -ω' * (q₃.2 - q₁.2) := by
      dsimp only [ω']; field_simp [hr13]; linear_combination (q₃.1 - q₁.1) * hmid13
    have hu3y : u₃.2 - u₁.2 = ω' * (q₃.1 - q₁.1) := by
      dsimp only [ω']; field_simp [hr13]; linear_combination (q₃.2 - q₁.2) * hmid13
    have hω_eq : ω' = ω := by
      have hdiff : (ω' - ω) * det2 (q₂.1 - q₁.1, q₂.2 - q₁.2) (q₃.1 - q₁.1, q₃.2 - q₁.2) = 0 := by
        simp only [det2]
        linear_combination hmid23 - (q₂.1 - q₃.1) * hu2x - (q₂.2 - q₃.2) * hu2y +
          (q₂.1 - q₃.1) * hu3x + (q₂.2 - q₃.2) * hu3y
      exact sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_right hcol)
    let tx := u₁.1 + ω * q₁.2
    let ty := u₁.2 - ω * q₁.1
    have h1 : u₁ = (tx - ω * q₁.2, ty + ω * q₁.1) := Prod.ext (by dsimp [tx]; ring) (by dsimp [ty]; ring)
    have h2 : u₂ = (tx - ω * q₂.2, ty + ω * q₂.1) := Prod.ext (by dsimp [tx]; linarith) (by dsimp [ty]; linarith)
    have h3 : u₃ = (tx - ω * q₃.2, ty + ω * q₃.1) := by
      rw [hω_eq] at hu3x hu3y
      exact Prod.ext (by dsimp [tx]; linarith) (by dsimp [ty]; linarith)
    exact ⟨tx, ty, ω, h1, h2, h3, huniq_ext tx ty ω h1 h2 h3⟩
  · -- Case 2: Collinear points; use orthogonal basis `e₁ = q₂ - q₁`, `e₂ = (-(q₂-q₁).2, (q₂-q₁).1)`
    push Not at hcol
    let dx := q₂.1 - q₁.1
    let dy := q₂.2 - q₁.2
    have hL : dx ^ 2 + dy ^ 2 ≠ 0 := fun h0 => by
      have hx : dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
      have hy : dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
      exact h12 (Prod.ext (by dsimp [dx] at hx; linarith) (by dsimp [dy] at hy; linarith))
    let a₃ : ℝ := (dx * (q₃.1 - q₁.1) + dy * (q₃.2 - q₁.2)) / (dx ^ 2 + dy ^ 2)
    have hcol' : dx * (q₃.2 - q₁.2) - dy * (q₃.1 - q₁.1) = 0 := hcol
    have hq3x : q₃.1 - q₁.1 = a₃ * dx := by
      dsimp only [a₃]; field_simp [hL]; linear_combination -dy * hcol'
    have hq3y : q₃.2 - q₁.2 = a₃ * dy := by
      dsimp only [a₃]; field_simp [hL]; linear_combination dx * hcol'
    have ha3_0 : a₃ ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hq3x hq3y
      exact h13 (Prod.ext (by linarith) (by linarith))
    have ha3_1 : a₃ ≠ 1 := fun h1 => by
      rw [h1, one_mul] at hq3x hq3y
      exact h23 (Prod.ext (by dsimp [dx] at hq3x; linarith) (by dsimp [dy] at hq3y; linarith))
    -- Express `u_i` in the orthogonal frame `(e₁, e₂)`: `v_i = u_i · e₁ / L`, `b_i = u_i · e₂ / L`
    let v₁ := (dx * u₁.1 + dy * u₁.2) / (dx ^ 2 + dy ^ 2)
    let b₁ := (-dy * u₁.1 + dx * u₁.2) / (dx ^ 2 + dy ^ 2)
    let v₂ := (dx * u₂.1 + dy * u₂.2) / (dx ^ 2 + dy ^ 2)
    let b₂ := (-dy * u₂.1 + dx * u₂.2) / (dx ^ 2 + dy ^ 2)
    let v₃ := (dx * u₃.1 + dy * u₃.2) / (dx ^ 2 + dy ^ 2)
    let b₃ := (-dy * u₃.1 + dx * u₃.2) / (dx ^ 2 + dy ^ 2)
    have hu_decomp : ∀ (u : ℝ × ℝ),
        let vu := (dx * u.1 + dy * u.2) / (dx ^ 2 + dy ^ 2)
        let bu := (-dy * u.1 + dx * u.2) / (dx ^ 2 + dy ^ 2)
        u.1 = vu * dx - bu * dy ∧ u.2 = vu * dy + bu * dx := by
      intro u
      dsimp only
      constructor <;> (field_simp [hL]; ring)
    -- Vandermonde annihilator of `span {(1,1,1), (0,1,a₃)}` is `V(z₁, z₂, z₃) = (1 - a₃) z₁ + a₃ z₂ - z₃`
    have hV_test : ∀ (x y : ℝ), y ≠ 0 →
        x * ((1 - a₃) * v₁ + a₃ * v₂ - v₃) + y * ((1 - a₃) * b₁ + a₃ * b₂ - b₃) -
          (a₃ * v₂ - a₃ * v₃) = 0 := by
      intro x y hy
      let p : ℝ × ℝ := (q₁.1 + x * dx - y * dy, q₁.2 + x * dy + y * dx)
      have hsp : SpansPlane3 p q₁ q₂ q₃ := Or.inl (by
        simp only [det2, p, dx, dy]
        have hdet_eq : (q₁.1 - (q₁.1 + x * (q₂.1 - q₁.1) - y * (q₂.2 - q₁.2))) *
            (q₂.2 - (q₁.2 + x * (q₂.2 - q₁.2) + y * (q₂.1 - q₁.1))) -
            (q₁.2 - (q₁.2 + x * (q₂.2 - q₁.2) + y * (q₂.1 - q₁.1))) *
            (q₂.1 - (q₁.1 + x * (q₂.1 - q₁.1) - y * (q₂.2 - q₁.2))) =
            y * ((q₂.1 - q₁.1) ^ 2 + (q₂.2 - q₁.2) ^ 2) := by ring
        rw [hdet_eq]
        exact mul_ne_zero hy hL)
      obtain ⟨w, e1, e2, e3⟩ := hext p hsp
      have h1_eq : (x * v₁ + y * b₁) * (dx ^ 2 + dy ^ 2) =
          (x * (dx * w.1 + dy * w.2) + y * (-dy * w.1 + dx * w.2)) := by
        dsimp only [v₁, b₁]; field_simp [hL]; dsimp only [p] at e1; linear_combination -e1
      have h2_eq : ((x - 1) * v₂ + y * b₂) * (dx ^ 2 + dy ^ 2) =
          ((x - 1) * (dx * w.1 + dy * w.2) + y * (-dy * w.1 + dx * w.2)) := by
        dsimp only [v₂, b₂]; field_simp [hL]; dsimp only [p, dx, dy] at e2 ⊢; linear_combination -e2
      have h3_eq : ((x - a₃) * v₃ + y * b₃) * (dx ^ 2 + dy ^ 2) =
          ((x - a₃) * (dx * w.1 + dy * w.2) + y * (-dy * w.1 + dx * w.2)) := by
        dsimp only [v₃, b₃]; field_simp [hL]; dsimp only [p, dx, dy] at e3 ⊢
        have hq3x' : q₃.1 = q₁.1 + a₃ * (q₂.1 - q₁.1) := by dsimp [dx] at hq3x; linarith
        have hq3y' : q₃.2 = q₁.2 + a₃ * (q₂.2 - q₁.2) := by dsimp [dy] at hq3y; linarith
        rw [hq3x', hq3y'] at e3
        linear_combination -e3
      have hcomb : (x * ((1 - a₃) * v₁ + a₃ * v₂ - v₃) + y * ((1 - a₃) * b₁ + a₃ * b₂ - b₃) -
          (a₃ * v₂ - a₃ * v₃)) * (dx ^ 2 + dy ^ 2) = 0 := by
        linear_combination (1 - a₃) * h1_eq + a₃ * h2_eq - h3_eq
      exact (mul_eq_zero.1 hcomb).resolve_right hL
    have ht01 := hV_test 0 1 one_ne_zero
    have ht11 := hV_test 1 1 one_ne_zero
    have ht02 := hV_test 0 2 two_ne_zero
    have hVb : (1 - a₃) * b₁ + a₃ * b₂ - b₃ = 0 := by linarith
    have hVv : (1 - a₃) * v₁ + a₃ * v₂ - v₃ = 0 := by linarith
    have hVav : a₃ * v₂ - a₃ * v₃ = 0 := by linarith
    have hv23 : v₂ = v₃ := sub_eq_zero.1 ((mul_eq_zero.1 (by linarith : a₃ * (v₂ - v₃) = 0)).resolve_left ha3_0)
    have hv12 : v₁ = v₂ := by
      have : (1 - a₃) * (v₁ - v₂) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ha3_1.symm))
    let ω := b₂ - b₁
    have hb3_eq : b₃ = b₁ + ω * a₃ := by dsimp only [ω]; linarith
    -- Convert back to global `(tx, ty, ω)`
    let tx := u₁.1 + ω * q₁.2
    let ty := u₁.2 - ω * q₁.1
    have h1 : u₁ = (tx - ω * q₁.2, ty + ω * q₁.1) := Prod.ext (by dsimp [tx]; ring) (by dsimp [ty]; ring)
    have hu1x : u₁.1 = v₁ * dx - b₁ * dy := (hu_decomp u₁).1
    have hu1y : u₁.2 = v₁ * dy + b₁ * dx := (hu_decomp u₁).2
    have hu2x : u₂.1 = v₂ * dx - b₂ * dy := (hu_decomp u₂).1
    have hu2y : u₂.2 = v₂ * dy + b₂ * dx := (hu_decomp u₂).2
    have hu3x : u₃.1 = v₃ * dx - b₃ * dy := (hu_decomp u₃).1
    have hu3y : u₃.2 = v₃ * dy + b₃ * dx := (hu_decomp u₃).2
    have hdx : q₂.1 - q₁.1 = dx := rfl
    have hdy : q₂.2 - q₁.2 = dy := rfl
    have h2 : u₂ = (tx - ω * q₂.2, ty + ω * q₂.1) := by
      refine Prod.ext ?_ ?_
      · dsimp only [tx, ω]
        rw [hu2x, hu1x, ← hv12, ← hdy]
        ring
      · dsimp only [ty, ω]
        rw [hu2y, hu1y, ← hv12, ← hdx]
        ring
    have h3 : u₃ = (tx - ω * q₃.2, ty + ω * q₃.1) := by
      have hv13 : v₁ = v₃ := hv12.trans hv23
      have hq3x' : q₃.1 = q₁.1 + a₃ * dx := by linarith
      have hq3y' : q₃.2 = q₁.2 + a₃ * dy := by linarith
      refine Prod.ext ?_ ?_
      · dsimp only [tx]
        rw [hu3x, hu1x, ← hv13, hb3_eq, hq3y']
        ring
      · dsimp only [ty]
        rw [hu3y, hu1y, ← hv13, hb3_eq, hq3x']
        ring
    exact ⟨tx, ty, ω, h1, h2, h3, huniq_ext tx ty ω h1 h2 h3⟩

/-! ## Section 4: Lemma 5.3 (Smoothness of `F = 0` on `U_locus`) -/

/-- Exact 3-neighbor tuple of every degree-3 vertex `v ∈ deg3Verts`. -/
def deg3Nbrs (v : V) : V × V × V :=
  match v with
  | 0 => (1, 5, 7)
  | 2 => (1, 3, 7)
  | 4 => (1, 3, 5)
  | 6 => (3, 5, 7)
  | 8 => (5, 7, 9)
  | 9 => (1, 3, 8)
  | _ => (0, 0, 0)

/-- Exact 3 incident edges of every degree-3 vertex `v ∈ deg3Verts`. -/
def deg3IncEdges (v : V) : E × E × E :=
  match v with
  | 0 => (0, 8, 7)   -- 01, 05, 07
  | 2 => (1, 2, 10)  -- 12, 23, 27
  | 4 => (9, 3, 4)   -- 14, 34, 45
  | 6 => (11, 5, 6)  -- 36, 56, 67
  | 8 => (12, 13, 16) -- 58, 78, 89
  | 9 => (14, 15, 16) -- 19, 39, 89
  | _ => (0, 0, 0)

private theorem deg3IncEdges_spec (v : V) (hv : v ∈ deg3Verts) :
    let (e₁, e₂, e₃) := deg3IncEdges v
    let (n₁, n₂, n₃) := deg3Nbrs v
    e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
    incEdges v = {e₁, e₂, e₃} ∧
    ((edgeOf e₁ = (v, n₁) ∨ edgeOf e₁ = (n₁, v)) ∧
     (edgeOf e₂ = (v, n₂) ∨ edgeOf e₂ = (n₂, v)) ∧
     (edgeOf e₃ = (v, n₃) ∨ edgeOf e₃ = (n₃, v))) ∧
    n₁ ≠ v ∧ n₂ ≠ v ∧ n₃ ≠ v ∧ n₁ ≠ n₂ ∧ n₁ ≠ n₃ ∧ n₂ ≠ n₃ := by
  revert v hv; decide

private theorem deg3_neighbors_eq (v : V) (hv : v ∈ deg3Verts) :
    neighbors v = {(deg3Nbrs v).1, (deg3Nbrs v).2.1, (deg3Nbrs v).2.2} := by
  revert v hv; decide

private theorem mem_deg3_of_mem_outer4 (v : V) (hv : v ∈ ({0, 2, 4, 6} : Finset V)) :
    v ∈ deg3Verts := by
  revert v hv; decide

/-- Step 1 of Lemma 5.3: at a singular point `P ∈ U_locus`, every degree-3 vertex `v`
    has three pairwise distinct supporting lines through `P v`. -/
private theorem deg3_three_distinct_lines {P : Placement ℝ} (hP : P ∈ U_locus)
    (hsing : fderiv ℝ (fun Q : Placement ℝ => evalF Q) P = 0)
    (v : V) (hv : v ∈ deg3Verts) :
    let (n₁, n₂, n₃) := deg3Nbrs v
    let d₁ := ((P n₁).1 - (P v).1, (P n₁).2 - (P v).2)
    let d₂ := ((P n₂).1 - (P v).1, (P n₂).2 - (P v).2)
    let d₃ := ((P n₃).1 - (P v).1, (P n₃).2 - (P v).2)
    det2 d₁ d₂ ≠ 0 ∧ det2 d₁ d₃ ≠ 0 ∧ det2 d₂ d₃ ≠ 0 := by
  obtain ⟨s, hs, hfull, _⟩ := (U_locus_iff_unique_full_support P).1 hP
  have hspec := deg3IncEdges_spec v hv
  dsimp only at hspec ⊢
  set e₁ := (deg3IncEdges v).1
  set e₂ := (deg3IncEdges v).2.1
  set e₃ := (deg3IncEdges v).2.2
  set n₁ := (deg3Nbrs v).1
  set n₂ := (deg3Nbrs v).2.1
  set n₃ := (deg3Nbrs v).2.2
  rcases hspec with ⟨he12, he13, he23, hinc, ⟨hbe1, hbe2, hbe3⟩, hn1v, hn2v, hn3v, hn12, hn13, hn23⟩
  let d₁ : ℝ × ℝ := ((P n₁).1 - (P v).1, (P n₁).2 - (P v).2)
  let d₂ : ℝ × ℝ := ((P n₂).1 - (P v).1, (P n₂).2 - (P v).2)
  let d₃ : ℝ × ℝ := ((P n₃).1 - (P v).1, (P n₃).2 - (P v).2)
  -- Equilibrium at `v`: `s e₁ • d₁ + s e₂ • d₂ + s e₃ • d₃ = 0`
  have heq_v : s e₁ * d₁.1 + s e₂ * d₂.1 + s e₃ * d₃.1 = 0 ∧
               s e₁ * d₁.2 + s e₂ * d₂.2 + s e₃ * d₃.2 = 0 := by
    rcases (mem_stressSpace_iff P s).1 hs v with ⟨heq1, heq2⟩
    have hsum_inc : ∀ f : E → ℝ, (∀ e ∉ incEdges v, f e = 0) →
        (∑ e : E, f e) = f e₁ + f e₂ + f e₃ := fun f hf => by
      rw [← Finset.sum_subset (Finset.subset_univ (incEdges v)) (fun e _ hnot => hf e hnot), hinc]
      have hnot1 : e₁ ∉ ({e₂, e₃} : Finset E) := by simp [he12, he13]
      have hnot2 : e₂ ∉ ({e₃} : Finset E) := by simp [he23]
      rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton, add_assoc]
    have hnot_inc : ∀ e : E, e ∉ incEdges v → (edgeOf e).1 ≠ v ∧ (edgeOf e).2 ≠ v := fun e hnot => by
      simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true, beq_iff_eq,
        not_or] at hnot
      exact hnot
    constructor
    · rw [hsum_inc _ (fun e hnot => by have ⟨h1, h2⟩ := hnot_inc e hnot; simp [h1, h2])] at heq1
      rcases hbe1 with h1 | h1 <;> rcases hbe2 with h2 | h2 <;> rcases hbe3 with h3 | h3 <;>
        (simp only [h1, h2, h3, hn1v, hn2v, hn3v, ↓reduceIte] at heq1; exact heq1)
    · rw [hsum_inc _ (fun e hnot => by have ⟨h1, h2⟩ := hnot_inc e hnot; simp [h1, h2])] at heq2
      rcases hbe1 with h1 | h1 <;> rcases hbe2 with h2 | h2 <;> rcases hbe3 with h3 | h3 <;>
        (simp only [h1, h2, h3, hn1v, hn2v, hn3v, ↓reduceIte] at heq2; exact heq2)
  -- Each `d_k ≠ 0` by `no_zero_length_bar_of_mem_U`
  have hd1_ne : d₁ ≠ (0, 0) := fun h0 => by
    have hne := no_zero_length_bar_of_mem_U hP e₁
    rcases hbe1 with h1 | h1 <;> rw [h1] at hne <;>
      exact hne (Prod.ext (by have := congrArg Prod.fst h0; dsimp [d₁] at this; linarith)
        (by have := congrArg Prod.snd h0; dsimp [d₁] at this; linarith))
  have hd2_ne : d₂ ≠ (0, 0) := fun h0 => by
    have hne := no_zero_length_bar_of_mem_U hP e₂
    rcases hbe2 with h2 | h2 <;> rw [h2] at hne <;>
      exact hne (Prod.ext (by have := congrArg Prod.fst h0; dsimp [d₂] at this; linarith)
        (by have := congrArg Prod.snd h0; dsimp [d₂] at this; linarith))
  -- If all three `d₁, d₂, d₃` are collinear, a nonzero velocity `w` supported at `v` perpendicular to them
  -- is an infinitesimal motion with `(Ω_s w)_{n₁} ≠ 0`, contradicting `omegaStress_eq_zero_of_fderiv_zero`
  have hno_all_col : ¬ (det2 d₁ d₂ = 0 ∧ det2 d₁ d₃ = 0 ∧ det2 d₂ d₃ = 0) := by
    rintro ⟨h12, h13, _⟩
    let w : Placement ℝ := Pi.single v (-d₁.2, d₁.1)
    have hw_ker : rigidityMatrix P *ᵥ velVec w = 0 := by
      ext e
      rw [rigidityMatrix_mulVec_velVec]
      by_cases he : e ∈ incEdges v
      · rw [hinc] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · rcases hbe1 with h1 | h1 <;> rw [h1] <;>
            simp [w, hn1v, d₁] <;> ring
        · rcases hbe2 with h2 | h2 <;> rw [h2] <;>
            (simp only [w, Pi.single_eq_same, Pi.single_eq_of_ne hn2v,
              Pi.zero_apply, Prod.fst_zero, Prod.snd_zero];
             simp only [det2, d₁, d₂] at h12; dsimp only [d₁]; linarith)
        · rcases hbe3 with h3 | h3 <;> rw [h3] <;>
            (simp only [w, Pi.single_eq_same, Pi.single_eq_of_ne hn3v,
              Pi.zero_apply, Prod.fst_zero, Prod.snd_zero];
             simp only [det2, d₁, d₃] at h13; dsimp only [d₁]; linarith)
      · simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
          beq_iff_eq, not_or] at he
        simp [w, Pi.single_eq_of_ne he.1, Pi.single_eq_of_ne he.2]
    have hΩ0 := omegaStress_eq_zero_of_fderiv_zero hP hsing hs hw_ker
    have hΩn1 := congrFun hΩ0 n₁
    -- At `n₁`, only the unique edge `e₁` connecting `v` and `n₁` contributes to `(Ω_s w)_{n₁}`
    have honly : ∀ e : E, e ≠ e₁ →
        (if (edgeOf e).1 = n₁ then s e * ((w n₁).1 - (w (edgeOf e).2).1)
         else if (edgeOf e).2 = n₁ then s e * ((w n₁).1 - (w (edgeOf e).1).1) else 0) = 0 ∧
        (if (edgeOf e).1 = n₁ then s e * ((w n₁).2 - (w (edgeOf e).2).2)
         else if (edgeOf e).2 = n₁ then s e * ((w n₁).2 - (w (edgeOf e).1).2) else 0) = 0 := by
      intro e he
      have hnot_both : ¬ ((edgeOf e).1 = n₁ ∧ (edgeOf e).2 = v) ∧
                       ¬ ((edgeOf e).2 = n₁ ∧ (edgeOf e).1 = v) := by
        have hlt_e := edge_lt e
        have hlt_e1 := edge_lt e₁
        constructor <;> rintro ⟨ha, hb⟩ <;> rcases hbe1 with h1 | h1
        · rw [h1] at hlt_e1; rw [ha, hb] at hlt_e
          exact absurd hlt_e (not_lt.2 (le_of_lt hlt_e1))
        · exact he (edges_distinct (by rw [h1]; exact Prod.ext ha hb))
        · exact he (edges_distinct (by rw [h1]; exact Prod.ext hb ha))
        · rw [h1] at hlt_e1; rw [ha, hb] at hlt_e
          exact absurd hlt_e (not_lt.2 (le_of_lt hlt_e1))
      constructor <;> (
        split_ifs with h1 h2
        · have hne2 : (edgeOf e).2 ≠ v := fun hv2 => hnot_both.1 ⟨h1, hv2⟩
          simp [w, Pi.single_eq_of_ne hn1v, Pi.single_eq_of_ne hne2]
        · have hne1 : (edgeOf e).1 ≠ v := fun hv1 => hnot_both.2 ⟨h2, hv1⟩
          simp [w, Pi.single_eq_of_ne hn1v, Pi.single_eq_of_ne hne1]
        · rfl)
    have hfx : (omegaStress s w n₁).1 = s e₁ * d₁.2 := by
      dsimp only [omegaStress]
      rw [Finset.sum_eq_single e₁ (fun e _ he => (honly e he).1) (fun h => absurd (Finset.mem_univ _) h)]
      rcases hbe1 with h1 | h1 <;> rw [h1] <;> simp [w, hn1v, hn1v.symm]
    have hfy : (omegaStress s w n₁).2 = -(s e₁ * d₁.1) := by
      dsimp only [omegaStress]
      rw [Finset.sum_eq_single e₁ (fun e _ he => (honly e he).2) (fun h => absurd (Finset.mem_univ _) h)]
      rcases hbe1 with h1 | h1 <;> rw [h1] <;> simp [w, hn1v, hn1v.symm]
    have hx0 : s e₁ * d₁.2 = 0 := by rw [← hfx, hΩn1]; rfl
    have hy0 : -(s e₁ * d₁.1) = 0 := by rw [← hfy, hΩn1]; rfl
    have hd1y : d₁.2 = 0 := (mul_eq_zero.1 hx0).resolve_left (hfull e₁)
    have hd1x : d₁.1 = 0 := (mul_eq_zero.1 (neg_eq_zero.1 hy0)).resolve_left (hfull e₁)
    exact hd1_ne (Prod.ext hd1x hd1y)
  -- By equilibrium `s e₁ d₁ + s e₂ d₂ + s e₃ d₃ = 0` with `s e_k ≠ 0`, any one vanishing `det2` forces all three!
  have h12_to_all : det2 d₁ d₂ = 0 → det2 d₁ d₃ = 0 ∧ det2 d₂ d₃ = 0 := fun h12 => by
    have h13' : s e₃ * det2 d₁ d₃ = 0 := by
      simp only [det2] at h12 ⊢
      linear_combination d₁.1 * heq_v.2 - d₁.2 * heq_v.1 - s e₂ * h12
    have h23' : s e₃ * det2 d₂ d₃ = 0 := by
      simp only [det2] at h12 ⊢
      linear_combination d₂.1 * heq_v.2 - d₂.2 * heq_v.1 + s e₁ * h12
    exact ⟨(mul_eq_zero.1 h13').resolve_left (hfull e₃), (mul_eq_zero.1 h23').resolve_left (hfull e₃)⟩
  have h13_to_all : det2 d₁ d₃ = 0 → det2 d₁ d₂ = 0 ∧ det2 d₂ d₃ = 0 := fun h13 => by
    have h12' : s e₂ * det2 d₁ d₂ = 0 := by
      simp only [det2] at h13 ⊢
      linear_combination d₁.1 * heq_v.2 - d₁.2 * heq_v.1 - s e₃ * h13
    have h12'' : det2 d₁ d₂ = 0 := (mul_eq_zero.1 h12').resolve_left (hfull e₂)
    exact ⟨h12'', (h12_to_all h12'').2⟩
  have h23_to_all : det2 d₂ d₃ = 0 → det2 d₁ d₂ = 0 ∧ det2 d₁ d₃ = 0 := fun h23 => by
    have h12' : s e₁ * det2 d₁ d₂ = 0 := by
      simp only [det2] at h23 ⊢
      linear_combination d₂.2 * heq_v.1 - d₂.1 * heq_v.2 + s e₃ * h23
    have h12'' : det2 d₁ d₂ = 0 := (mul_eq_zero.1 h12').resolve_left (hfull e₁)
    exact ⟨h12'', (h12_to_all h12'').1⟩
  refine ⟨fun h => hno_all_col ⟨h, (h12_to_all h).1, (h12_to_all h).2⟩,
          fun h => hno_all_col ⟨(h13_to_all h).1, h, (h13_to_all h).2⟩,
          fun h => hno_all_col ⟨(h23_to_all h).1, (h23_to_all h).2, h⟩⟩

/-- Step 2 of Lemma 5.3: at a singular point `P ∈ U_locus`, replacing any degree-3 vertex `v`
    by ANY `p ∈ ℝ²` still gives `evalF (Function.update P v p) = 0`. -/
private theorem evalF_update_deg3_eq_zero {P : Placement ℝ} (hP : P ∈ U_locus)
    (hsing : fderiv ℝ (fun Q : Placement ℝ => evalF Q) P = 0)
    (v : V) (hv : v ∈ deg3Verts) (p : ℝ × ℝ) :
    evalF (Function.update P v p) = 0 := by
  let Qv : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom ℝ))
      (fun wc : Fin 10 × Fin 2 =>
        if wc.1 = v then MvPolynomial.X wc.2 else MvPolynomial.C (coordVec P wc))
      F_poly
  have hQv_eval : ∀ q : ℝ × ℝ, MvPolynomial.eval ![q.1, q.2] Qv = evalF (Function.update P v q) := by
    intro q
    have hcomp : ∀ F : MvPolynomial (Fin 10 × Fin 2) ℤ,
        MvPolynomial.eval ![q.1, q.2]
          (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom ℝ))
            (fun wc : Fin 10 × Fin 2 =>
              if wc.1 = v then MvPolynomial.X wc.2 else MvPolynomial.C (coordVec P wc)) F) =
        MvPolynomial.aeval (coordVec (Function.update P v q)) F := by
      intro F
      induction F using MvPolynomial.induction_on with
      | C z => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a wc ha =>
        rw [map_mul, map_mul, map_mul, ha]
        congr 1
        rw [MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
        rcases wc with ⟨w, c⟩
        by_cases hw : w = v
        · subst hw; fin_cases c <;> simp [coordVec]
        · fin_cases c <;> simp [hw, coordVec]
    exact hcomp F_poly
  have hQv_deg : Qv.totalDegree ≤ 2 := by
    have hF := F_poly_blockDeg_le v
    have hdeg3 : deg v = 3 := (deg_eq_three_iff v).2 hv
    have hdeg2 : deg v - 1 = 2 := by omega
    rw [hdeg2] at hF
    dsimp only [Qv]
    conv_lhs => rw [F_poly.as_sum, map_sum]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun m hm => ?_)
    rw [MvPolynomial.eval₂Hom_monomial]
    simp only [RingHom.comp_apply]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    rw [Finsupp.prod]
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    have hle : ∑ wc ∈ m.support,
        ((if wc.1 = v then (MvPolynomial.X wc.2 : MvPolynomial (Fin 2) ℝ)
          else MvPolynomial.C (coordVec P wc)) ^ m wc).totalDegree ≤
        ∑ wc ∈ m.support, if wc.1 = v then m wc else 0 := by
      refine Finset.sum_le_sum fun wc _ => ?_
      split_ifs with hw
      · exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [MvPolynomial.totalDegree_X])
      · rw [← map_pow, MvPolynomial.totalDegree_C]
    refine le_trans hle ?_
    calc ∑ wc ∈ m.support, (if wc.1 = v then m wc else 0)
        ≤ ∑ wc : Fin 10 × Fin 2, (if wc.1 = v then m wc else 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = m (v, 0) + m (v, 1) := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single v (fun w _ hw => by simp [hw])
            (fun h => absurd (Finset.mem_univ _) h), Fin.sum_univ_two]
          simp
      _ ≤ 2 := hF m hm
  -- Write `Qv` explicitly as `a x² + b x y + c y² + d x + e y + f`
  have hQ_form := quad_eq_of_six_points (R := ℝ) (2 : ℝ)⁻¹ (by norm_num) Qv hQv_deg
  set v00 := MvPolynomial.eval ![0, 0] Qv
  set v10 := MvPolynomial.eval ![1, 0] Qv
  set vm10 := MvPolynomial.eval ![-1, 0] Qv
  set v01 := MvPolynomial.eval ![0, 1] Qv
  set v0m1 := MvPolynomial.eval ![0, -1] Qv
  set v11 := MvPolynomial.eval ![1, 1] Qv
  set a := (2 : ℝ)⁻¹ * (v10 + vm10 - 2 * v00)
  set d := (2 : ℝ)⁻¹ * (v10 - vm10)
  set c := (2 : ℝ)⁻¹ * (v01 + v0m1 - 2 * v00)
  set e := (2 : ℝ)⁻¹ * (v01 - v0m1)
  set b := v11 - a - c - d - e - v00
  have heval_poly : ∀ q : ℝ × ℝ, evalF (Function.update P v q) =
      a * q.1 ^ 2 + b * q.1 * q.2 + c * q.2 ^ 2 + d * q.1 + e * q.2 + v00 := fun q => by
    rw [← hQv_eval q, hQ_form]
    simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  -- Expand around `p₀ = P v`: `evalF (update P v (p₀ + (x, y))) = a x² + b x y + c y² + d' x + e' y + f'`
  let p₀ := P v
  let d' := 2 * a * p₀.1 + b * p₀.2 + d
  let e' := b * p₀.1 + 2 * c * p₀.2 + e
  let f' := a * p₀.1 ^ 2 + b * p₀.1 * p₀.2 + c * p₀.2 ^ 2 + d * p₀.1 + e * p₀.2 + v00
  have hshift : ∀ x y : ℝ, evalF (Function.update P v (p₀.1 + x, p₀.2 + y)) =
      a * x ^ 2 + b * x * y + c * y ^ 2 + d' * x + e' * y + f' := fun x y => by
    rw [heval_poly]; dsimp only [d', e', f']; ring
  have hf'0 : f' = 0 := by
    have := hshift 0 0
    have hupd : Function.update P v (p₀.1 + 0, p₀.2 + 0) = P := by
      ext w <;> by_cases hw : w = v <;> simp [hw, p₀]
    rw [hupd, U_locus_subset_zeroF hP] at this
    linarith
  have hd'0 : d' = 0 := by
    let δx : Placement ℝ := Pi.single v ((1 : ℝ), (0 : ℝ))
    have hγ : ∀ t : ℝ, Function.update P v (p₀.1 + t, p₀.2 + 0) = P + t • δx := fun t => by
      ext w
      · by_cases hw : w = v
        · subst hw; simp [δx, p₀]
        · simp [δx, Function.update_of_ne hw, Pi.single_eq_of_ne hw]
      · by_cases hw : w = v
        · subst hw; simp [δx, p₀]
        · simp [δx, Function.update_of_ne hw, Pi.single_eq_of_ne hw]
    have hd1 : HasDerivAt (fun t : ℝ => evalF (Function.update P v (p₀.1 + t, p₀.2 + 0))) d' (0 : ℝ) := by
      have hfun : (fun t : ℝ => evalF (Function.update P v (p₀.1 + t, p₀.2 + 0))) =
          fun t : ℝ => a * t ^ 2 + d' * t + f' := by
        funext t; rw [hshift t 0]; ring
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ => a * t ^ 2) (a * (2 * (0 : ℝ) ^ 1)) (0 : ℝ) :=
        (hasDerivAt_pow 2 (0 : ℝ)).const_mul a
      have h2 : HasDerivAt (fun t : ℝ => d' * t) (d' * 1) (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).const_mul d'
      simpa using (h1.fun_add h2).add_const f'
    have hd2 : HasDerivAt (fun t : ℝ => evalF (Function.update P v (p₀.1 + t, p₀.2 + 0))) 0 (0 : ℝ) := by
      have hfd := (differentiable_evalF P).hasFDerivAt
      rw [hsing] at hfd
      have hfd' : HasFDerivAt (fun Q : Placement ℝ => evalF Q) (0 : Placement ℝ →L[ℝ] ℝ) (P + (0 : ℝ) • δx) := by
        simpa using hfd
      have hcurve : HasDerivAt (fun t : ℝ => P + t • δx) δx (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δx).const_add P
      have hcomp := hfd'.comp_hasDerivAt (0 : ℝ) hcurve
      rw [_root_.zero_apply] at hcomp
      have hfun : (fun t : ℝ => evalF (Function.update P v (p₀.1 + t, p₀.2 + 0))) =
          (fun Q : Placement ℝ => evalF Q) ∘ (fun t : ℝ => P + t • δx) :=
        funext fun t => by rw [hγ t]; rfl
      rw [hfun]
      exact hcomp
    exact hd1.unique hd2
  have he'0 : e' = 0 := by
    let δy : Placement ℝ := Pi.single v ((0 : ℝ), (1 : ℝ))
    have hγ : ∀ t : ℝ, Function.update P v (p₀.1 + 0, p₀.2 + t) = P + t • δy := fun t => by
      ext w
      · by_cases hw : w = v
        · subst hw; simp [δy, p₀]
        · simp [δy, Function.update_of_ne hw, Pi.single_eq_of_ne hw]
      · by_cases hw : w = v
        · subst hw; simp [δy, p₀]
        · simp [δy, Function.update_of_ne hw, Pi.single_eq_of_ne hw]
    have hd1 : HasDerivAt (fun t : ℝ => evalF (Function.update P v (p₀.1 + 0, p₀.2 + t))) e' (0 : ℝ) := by
      have hfun : (fun t : ℝ => evalF (Function.update P v (p₀.1 + 0, p₀.2 + t))) =
          fun t : ℝ => c * t ^ 2 + e' * t + f' := by
        funext t; rw [hshift 0 t]; ring
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ => c * t ^ 2) (c * (2 * (0 : ℝ) ^ 1)) (0 : ℝ) :=
        (hasDerivAt_pow 2 (0 : ℝ)).const_mul c
      have h2 : HasDerivAt (fun t : ℝ => e' * t) (e' * 1) (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).const_mul e'
      simpa using (h1.fun_add h2).add_const f'
    have hd2 : HasDerivAt (fun t : ℝ => evalF (Function.update P v (p₀.1 + 0, p₀.2 + t))) 0 (0 : ℝ) := by
      have hfd := (differentiable_evalF P).hasFDerivAt
      rw [hsing] at hfd
      have hfd' : HasFDerivAt (fun Q : Placement ℝ => evalF Q) (0 : Placement ℝ →L[ℝ] ℝ) (P + (0 : ℝ) • δy) := by
        simpa using hfd
      have hcurve : HasDerivAt (fun t : ℝ => P + t • δy) δy (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δy).const_add P
      have hcomp := hfd'.comp_hasDerivAt (0 : ℝ) hcurve
      rw [_root_.zero_apply] at hcomp
      have hfun : (fun t : ℝ => evalF (Function.update P v (p₀.1 + 0, p₀.2 + t))) =
          (fun Q : Placement ℝ => evalF Q) ∘ (fun t : ℝ => P + t • δy) :=
        funext fun t => by rw [hγ t]; rfl
      rw [hfun]
      exact hcomp
    exact hd1.unique hd2
  -- Now `evalF (update P v (p₀ + (x, y))) = a x² + b x y + c y²`, vanishing on the 3 non-collinear neighbor directions
  have hspec := deg3IncEdges_spec v hv
  dsimp only at hspec
  set e₁ := (deg3IncEdges v).1
  set e₂ := (deg3IncEdges v).2.1
  set e₃ := (deg3IncEdges v).2.2
  set n₁ := (deg3Nbrs v).1
  set n₂ := (deg3Nbrs v).2.1
  set n₃ := (deg3Nbrs v).2.2
  rcases hspec with ⟨_, _, _, _, ⟨hbe1, hbe2, hbe3⟩, hn1v, hn2v, hn3v, _, _, _⟩
  have hvan_nbr : ∀ (e : E) (n : V), (edgeOf e = (v, n) ∨ edgeOf e = (n, v)) → n ≠ v →
      evalF (Function.update P v (P n)) = 0 := fun e n hbe hnv => by
    rw [evalF_eq_zero_iff_exists_stress]
    refine ⟨Pi.single e 1, fun h => by have := congrFun h e; simp at this, ?_⟩
    rw [mem_stressSpace_iff]
    intro w
    constructor <;> (
      refine Finset.sum_eq_zero fun e' _ => ?_
      by_cases he' : e' = e
      · subst he'
        rcases hbe with h1 | h1 <;> rw [h1] <;>
          (split_ifs with h2 h3
           · simp [← h2, Function.update_of_ne hnv]
           · simp [← h3, Function.update_of_ne hnv]
           · rfl)
      · simp [Pi.single_eq_of_ne he'])
  let d₁ := ((P n₁).1 - p₀.1, (P n₁).2 - p₀.2)
  let d₂ := ((P n₂).1 - p₀.1, (P n₂).2 - p₀.2)
  let d₃ := ((P n₃).1 - p₀.1, (P n₃).2 - p₀.2)
  have hq1 : a * d₁.1 ^ 2 + b * d₁.1 * d₁.2 + c * d₁.2 ^ 2 = 0 := by
    have h1 := hshift d₁.1 d₁.2
    have hpt : (p₀.1 + d₁.1, p₀.2 + d₁.2) = P n₁ := Prod.ext (by dsimp [d₁]; ring) (by dsimp [d₁]; ring)
    rw [hpt, hvan_nbr e₁ n₁ hbe1 hn1v, hd'0, he'0, hf'0] at h1
    linarith
  have hq2 : a * d₂.1 ^ 2 + b * d₂.1 * d₂.2 + c * d₂.2 ^ 2 = 0 := by
    have h1 := hshift d₂.1 d₂.2
    have hpt : (p₀.1 + d₂.1, p₀.2 + d₂.2) = P n₂ := Prod.ext (by dsimp [d₂]; ring) (by dsimp [d₂]; ring)
    rw [hpt, hvan_nbr e₂ n₂ hbe2 hn2v, hd'0, he'0, hf'0] at h1
    linarith
  have hq3 : a * d₃.1 ^ 2 + b * d₃.1 * d₃.2 + c * d₃.2 ^ 2 = 0 := by
    have h1 := hshift d₃.1 d₃.2
    have hpt : (p₀.1 + d₃.1, p₀.2 + d₃.2) = P n₃ := Prod.ext (by dsimp [d₃]; ring) (by dsimp [d₃]; ring)
    rw [hpt, hvan_nbr e₃ n₃ hbe3 hn3v, hd'0, he'0, hf'0] at h1
    linarith
  have hlines := deg3_three_distinct_lines hP hsing v hv
  have hdet12 : det2 d₁ d₂ ≠ 0 := hlines.1
  have hdet13 : det2 d₁ d₃ ≠ 0 := hlines.2.1
  have hdet23 : det2 d₂ d₃ ≠ 0 := hlines.2.2
  let M3 : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![d₁.1 ^ 2, d₁.1 * d₁.2, d₁.2 ^ 2],
                ![d₂.1 ^ 2, d₂.1 * d₂.2, d₂.2 ^ 2],
                ![d₃.1 ^ 2, d₃.1 * d₃.2, d₃.2 ^ 2]]
  have hM3_det : M3.det ≠ 0 := by
    have hfac : M3.det = -(det2 d₁ d₂ * det2 d₂ d₃ * det2 d₃ d₁) := by
      rw [Matrix.det_fin_three]
      have h00 : M3 0 0 = d₁.1 ^ 2 := rfl
      have h01 : M3 0 1 = d₁.1 * d₁.2 := rfl
      have h02 : M3 0 2 = d₁.2 ^ 2 := rfl
      have h10 : M3 1 0 = d₂.1 ^ 2 := rfl
      have h11 : M3 1 1 = d₂.1 * d₂.2 := rfl
      have h12 : M3 1 2 = d₂.2 ^ 2 := rfl
      have h20 : M3 2 0 = d₃.1 ^ 2 := rfl
      have h21 : M3 2 1 = d₃.1 * d₃.2 := rfl
      have h22 : M3 2 2 = d₃.2 ^ 2 := rfl
      rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
      simp only [det2]
      ring
    rw [hfac]
    have hdet31 : det2 d₃ d₁ ≠ 0 := fun h => hdet13 (by simp only [det2] at h ⊢; linarith)
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hdet12 hdet23) hdet31)
  have hM3_mul : M3 *ᵥ ![a, b, c] = 0 := by
    ext i
    fin_cases i <;> simp [M3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · linear_combination hq1
    · linear_combination hq2
    · linear_combination hq3
  have habc0 := Matrix.eq_zero_of_mulVec_eq_zero hM3_det hM3_mul
  have ha0 : a = 0 := congrFun habc0 0
  have hb0 : b = 0 := congrFun habc0 1
  have hc0 : c = 0 := congrFun habc0 2
  have hfinal := hshift (p.1 - p₀.1) (p.2 - p₀.2)
  have hpt : (p₀.1 + (p.1 - p₀.1), p₀.2 + (p.2 - p₀.2)) = p := Prod.ext (by ring) (by ring)
  rw [hpt, ha0, hb0, hc0, hd'0, he'0, hf'0] at hfinal
  simpa using hfinal

/-- Step 3 of Lemma 5.3: at a singular point `P ∈ U_locus`, any infinitesimal motion `u`
    restricts to a rigid motion on the closed star `{v} ∪ neighbors v` of every degree-3 vertex `v`. -/
private theorem motion_rigid_on_deg3_star {P : Placement ℝ} (hP : P ∈ U_locus)
    (hsing : fderiv ℝ (fun Q : Placement ℝ => evalF Q) P = 0)
    {u : Placement ℝ} (hu : rigidityMatrix P *ᵥ velVec u = 0)
    (v : V) (hv : v ∈ deg3Verts) :
    ∃ (tx ty ω : ℝ),
      ∀ w : V, (w = v ∨ w ∈ neighbors v) →
        u w = (tx - ω * (P w).2, ty + ω * (P w).1) := by
  have hspec := deg3IncEdges_spec v hv
  dsimp only at hspec
  set e₁ := (deg3IncEdges v).1
  set e₂ := (deg3IncEdges v).2.1
  set e₃ := (deg3IncEdges v).2.2
  set n₁ := (deg3Nbrs v).1
  set n₂ := (deg3Nbrs v).2.1
  set n₃ := (deg3Nbrs v).2.2
  rcases hspec with ⟨he12, he13, he23, hinc, ⟨hbe1, hbe2, hbe3⟩, hn1v, hn2v, hn3v, hn12, hn13, hn23⟩
  -- The 14 edges of `G - v`
  let E_rem := {e : E // e ∉ incEdges v}
  let V_rem := {w : V // w ≠ v}
  have hE_card : Fintype.card E_rem = 14 := by
    have hcard : (incEdges v).card = 3 := (deg_eq_three_iff v).2 hv
    simp only [E_rem, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcard]
  have hV_card : Fintype.card V_rem = 9 := by
    simp only [V_rem, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  -- Rigidity linear map `L_rem : (V_rem × Fin 2 → ℝ) →ₗ[ℝ] (E_rem → ℝ)` for `G - v`
  let R_rem : Matrix E_rem (V_rem × Fin 2) ℝ :=
    fun e wc => rigidityMatrix P e.1 (colOf wc.1.1 wc.2)
  -- The 14 rows of `R_rem` are linearly independent: any dependence extends by `0` on `incEdges v`
  have hker_remT : LinearMap.ker (Matrix.mulVecLin R_remᵀ) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro t ht
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ht
    let s : E → ℝ := fun e => if h : e ∈ incEdges v then 0 else t ⟨e, h⟩
    have hs : s ∈ StressSpace P := by
      rw [StressSpace, StressSpaceK, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext col
      let w : V := ⟨col.1 / 2, by omega⟩
      let c : Fin 2 := ⟨col.1 % 2, by omega⟩
      have hcol : col = colOf w c := Fin.ext (by simp [colOf, w, c]; omega)
      rw [hcol]
      by_cases hw : w = v
      · rw [hw]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
        refine Finset.sum_eq_zero fun e _ => ?_
        by_cases he : e ∈ incEdges v
        · simp [s, he]
        · simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
            beq_iff_eq, not_or] at he
          have hv1 : (⟨(colOf v c).1 / 2, by omega⟩ : V) = v := Fin.ext (by simp [colOf]; omega)
          have he1 : v ≠ (edgeFn e).1 := Ne.symm he.1
          have he2 : v ≠ (edgeFn e).2 := Ne.symm he.2
          simp [rigidityMatrix, rigidityEntry, hv1, he1, he2]
      · have h1 := congrFun ht (⟨w, hw⟩, c)
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, R_rem, Pi.zero_apply] at h1 ⊢
        have hsub : (∑ x : E_rem, rigidityMatrix P x.1 (colOf w c) * t x) =
            ∑ e : E, rigidityMatrix P e (colOf w c) * s e := by
          calc (∑ x : E_rem, rigidityMatrix P x.1 (colOf w c) * t x)
              = ∑ x : E_rem, rigidityMatrix P x.1 (colOf w c) * s x.1 := by
                refine Finset.sum_congr rfl fun ⟨e, he⟩ _ => by simp [s, he]
            _ = ∑ e ∈ Finset.univ.filter (fun e : E => e ∉ incEdges v),
                  rigidityMatrix P e (colOf w c) * s e := by
                exact (Finset.sum_subtype (Finset.univ.filter fun e : E => e ∉ incEdges v)
                  (fun _ => by simp) (fun e : E => rigidityMatrix P e (colOf w c) * s e)).symm
            _ = ∑ e : E, rigidityMatrix P e (colOf w c) * s e := by
                refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
                simp [s, hnot]
        rw [← hsub]
        exact h1
    have hs0 : s = 0 := by
      have hse1 : s e₁ = 0 := by
        have hm : e₁ ∈ incEdges v := by rw [hinc]; simp
        simp [s, hm]
      exact (rank_del_eq_16_iff P e₁).1 (hP.2 e₁) s hs hse1
    ext ⟨e, he⟩
    have := congrFun hs0 e
    simpa [s, he] using this
  have hdim_ker_rem : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin R_rem)) = 4 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin R_rem)
    have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin R_remᵀ)
    rw [hker_remT, finrank_bot, add_zero] at h2
    have hr1 : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin R_rem)) = 14 := by
      have hrt : R_rem.rank = R_remᵀ.rank := (Matrix.rank_transpose R_rem).symm
      change R_rem.rank = 14
      rw [hrt]
      change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin R_remᵀ)) = 14
      rw [h2, Module.finrank_pi, hE_card]
    have h18 : Module.finrank ℝ (V_rem × Fin 2 → ℝ) = 18 := by
      rw [Module.finrank_pi, Fintype.card_prod, hV_card, Fintype.card_fin]
    omega
  -- Now for any `p : ℝ × ℝ` with `SpansPlane3 p (P n₁) (P n₂) (P n₃)`, `u|_{G-v}` extends to `ker R(P_v(p))`
  have hext : ∀ p : ℝ × ℝ, SpansPlane3 p (P n₁) (P n₂) (P n₃) →
      ∃ w : ℝ × ℝ,
        (p.1 - (P n₁).1) * (w.1 - (u n₁).1) + (p.2 - (P n₁).2) * (w.2 - (u n₁).2) = 0 ∧
        (p.1 - (P n₂).1) * (w.1 - (u n₂).1) + (p.2 - (P n₂).2) * (w.2 - (u n₂).2) = 0 ∧
        (p.1 - (P n₃).1) * (w.1 - (u n₃).1) + (p.2 - (P n₃).2) * (w.2 - (u n₃).2) = 0 := by
    intro p hsp
    let Pp : Placement ℝ := Function.update P v p
    have hFp : evalF Pp = 0 := evalF_update_deg3_eq_zero hP hsing v hv p
    -- `dim ker R(Pp) ≥ 4` since `evalF Pp = 0` ⇒ `rank R(Pp) ≤ 16`
    have hdim_Pp : 4 ≤ Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (rigidityMatrix Pp))) := by
      obtain ⟨sp, hsp0, hsp_mem⟩ := (evalF_eq_zero_iff_exists_stress Pp).1 hFp
      have hrn := finrank_stressSpace_add_rank Pp
      have hpos : 0 < Module.finrank ℝ (StressSpace Pp) := finrank_pos_of_ne_zero hsp_mem hsp0
      have hrank_le : (rigidityMatrix Pp).rank ≤ 16 := by omega
      have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (rigidityMatrix Pp))
      have h20 : Module.finrank ℝ (Fin 20 → ℝ) = 20 := by simp
      change (rigidityMatrix Pp).rank + _ = _ at h1
      omega
    -- Restriction linear map `ρ : ker R(Pp) →ₗ[ℝ] ker R_rem`
    let restrictVec : (Fin 20 → ℝ) →ₗ[ℝ] (V_rem × Fin 2 → ℝ) :=
      { toFun := fun x wc => x (colOf wc.1.1 wc.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hρ_maps : ∀ x ∈ LinearMap.ker (Matrix.mulVecLin (rigidityMatrix Pp)),
        restrictVec x ∈ LinearMap.ker (Matrix.mulVecLin R_rem) := by
      intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
      ext ⟨e, he⟩
      have hx_e := congrFun hx e
      rw [← velVec_ofVelVec x, rigidityMatrix_mulVec_velVec] at hx_e
      have hne1 : (edgeOf e).1 ≠ v := by
        simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
          beq_iff_eq, not_or] at he; exact he.1
      have hne2 : (edgeOf e).2 ≠ v := by
        simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
          beq_iff_eq, not_or] at he; exact he.2
      -- Compare `(R_rem *ᵥ restrictVec x) ⟨e, he⟩` with `(rigidityMatrix Pp *ᵥ x) e`
      have hrem_eq : (R_rem *ᵥ restrictVec x) ⟨e, he⟩ = (rigidityMatrix P *ᵥ x) e := by
        simp only [Matrix.mulVec, dotProduct, R_rem, restrictVec, LinearMap.coe_mk, AddHom.coe_mk]
        have hsum_split : (∑ col : Fin 20, rigidityMatrix P e col * x col) =
            (∑ wc : V_rem × Fin 2, rigidityMatrix P e (colOf wc.1.1 wc.2) * x (colOf wc.1.1 wc.2)) +
            (rigidityMatrix P e (colOf v 0) * x (colOf v 0) +
             rigidityMatrix P e (colOf v 1) * x (colOf v 1)) := by
          let e20 : (V_rem × Fin 2) ⊕ Fin 2 ≃ Fin 20 :=
            { toFun := fun z => match z with
                | Sum.inl wc => colOf wc.1.1 wc.2
                | Sum.inr c => colOf v c
              invFun := fun col =>
                let w : V := ⟨col.1 / 2, by omega⟩
                let c : Fin 2 := ⟨col.1 % 2, by omega⟩
                if hw : w = v then Sum.inr c else Sum.inl (⟨w, hw⟩, c)
              left_inv := fun z => by
                rcases z with ⟨⟨w, hw⟩, c⟩ | c
                · have hdiv : (⟨(colOf w c).1 / 2, by omega⟩ : V) = w := Fin.ext (by simp [colOf]; omega)
                  have hmod : (⟨(colOf w c).1 % 2, by omega⟩ : Fin 2) = c := Fin.ext (by simp [colOf]; omega)
                  simp [hdiv, hmod, hw]
                · have hdiv : (⟨(colOf v c).1 / 2, by omega⟩ : V) = v := Fin.ext (by simp [colOf]; omega)
                  have hmod : (⟨(colOf v c).1 % 2, by omega⟩ : Fin 2) = c := Fin.ext (by simp [colOf]; omega)
                  simp [hdiv, hmod]
              right_inv := fun col => by
                dsimp only; split_ifs with hw
                · have hdiv : col.1 / 2 = v.1 := congrArg Fin.val hw
                  exact Fin.ext (by simp [colOf]; omega)
                · exact Fin.ext (by simp [colOf]; omega) }
          rw [← Equiv.sum_comp e20, Fintype.sum_sum_type, Fin.sum_univ_two]
          rfl
        have hne1' : v ≠ (edgeFn e).1 := Ne.symm hne1
        have hne2' : v ≠ (edgeFn e).2 := Ne.symm hne2
        have hv0 : rigidityMatrix P e (colOf v 0) = 0 := by
          have hdiv : (⟨(colOf v 0).1 / 2, by omega⟩ : V) = v := Fin.ext (by simp [colOf])
          simp [rigidityMatrix, rigidityEntry, hdiv, hne1', hne2']
        have hv1 : rigidityMatrix P e (colOf v 1) = 0 := by
          have hdiv : (⟨(colOf v 1).1 / 2, by omega⟩ : V) = v := Fin.ext (by simp [colOf]; omega)
          simp [rigidityMatrix, rigidityEntry, hdiv, hne1', hne2']
        rw [hsum_split, hv0, hv1]; ring
      rw [hrem_eq, ← velVec_ofVelVec x, rigidityMatrix_mulVec_velVec]
      simpa [Pp, Function.update_of_ne hne1, Function.update_of_ne hne2] using hx_e
    let ρ : LinearMap.ker (Matrix.mulVecLin (rigidityMatrix Pp)) →ₗ[ℝ]
        LinearMap.ker (Matrix.mulVecLin R_rem) :=
      (restrictVec.comp (Submodule.subtype _)).codRestrict _ (fun x => hρ_maps x.1 x.2)
    -- `ρ` is injective because any kernel vector is supported at `v` and orthogonal to all 3 `P n_k - p`
    have hρ_inj : Function.Injective ρ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, hx⟩ hρx
      have hx' : rigidityMatrix Pp *ᵥ x = 0 := by
        simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hx
      have hzero_rem : ∀ w : V, w ≠ v → ∀ c : Fin 2, x (colOf w c) = 0 := fun w hw c => by
        exact congrFun (congrArg Subtype.val hρx) (⟨w, hw⟩, c)
      let xv : ℝ × ℝ := (x (colOf v 0), x (colOf v 1))
      have hbar : ∀ (e : E) (n : V), (edgeOf e = (v, n) ∨ edgeOf e = (n, v)) → n ≠ v →
          ((P n).1 - p.1) * xv.1 + ((P n).2 - p.2) * xv.2 = 0 := fun e n hbe hnv => by
        have hx_e := congrFun hx' e
        rw [← velVec_ofVelVec x, rigidityMatrix_mulVec_velVec] at hx_e
        have hxn : ofVelVec x n = (0, 0) := Prod.ext (hzero_rem n hnv 0) (hzero_rem n hnv 1)
        have hxv : ofVelVec x v = xv := rfl
        have hPpv : Pp v = p := by simp [Pp]
        have hPpn : Pp n = P n := Function.update_of_ne hnv p P
        rcases hbe with h1 | h1 <;> rw [h1, hPpv, hPpn, hxv, hxn] at hx_e <;>
          (simp only [Pi.zero_apply] at hx_e; linarith)
      have hb1 := hbar e₁ n₁ hbe1 hn1v
      have hb2 := hbar e₂ n₂ hbe2 hn2v
      have hb3 := hbar e₃ n₃ hbe3 hn3v
      have hsolve : ∀ (a₁ a₂ b₁ b₂ : ℝ), a₁ * b₂ - a₂ * b₁ ≠ 0 →
          a₁ * xv.1 + a₂ * xv.2 = 0 → b₁ * xv.1 + b₂ * xv.2 = 0 → xv.1 = 0 ∧ xv.2 = 0 :=
        fun a₁ a₂ b₁ b₂ hdet ha hb => by
          have hx1 : (a₁ * b₂ - a₂ * b₁) * xv.1 = 0 := by linear_combination b₂ * ha - a₂ * hb
          have hx2 : (a₁ * b₂ - a₂ * b₁) * xv.2 = 0 := by linear_combination -b₁ * ha + a₁ * hb
          exact ⟨(mul_eq_zero.1 hx1).resolve_left hdet, (mul_eq_zero.1 hx2).resolve_left hdet⟩
      have hxv0 : xv.1 = 0 ∧ xv.2 = 0 := by
        rcases hsp with h | h | h
        · exact hsolve _ _ _ _ h hb1 hb2
        · exact hsolve _ _ _ _ h hb1 hb3
        · exact hsolve _ _ _ _ h hb2 hb3
      apply Subtype.ext
      ext col
      let w : V := ⟨col.1 / 2, by omega⟩
      let c : Fin 2 := ⟨col.1 % 2, by omega⟩
      have hcol : col = colOf w c := Fin.ext (by simp [colOf, w, c]; omega)
      rw [hcol]
      by_cases hw : w = v
      · rw [hw]
        match c with
        | 0 => exact hxv0.1
        | 1 => exact hxv0.2
      · exact hzero_rem w hw c
    -- By dimension comparison (`dim dom ≥ 4 = dim cod`), `ρ` is surjective!
    have hρ_surj : Function.Surjective ρ := by
      have hle : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (rigidityMatrix Pp))) ≤
          Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin R_rem)) :=
        LinearMap.finrank_le_finrank_of_injective hρ_inj
      have heq_dim : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (rigidityMatrix Pp))) =
          Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin R_rem)) := by omega
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq_dim).1 hρ_inj
    -- Restrict `u` to `ker R_rem` and pull back via `ρ`!
    have hu_rem : restrictVec (velVec u) ∈ LinearMap.ker (Matrix.mulVecLin R_rem) := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext ⟨e, he⟩
      have hu_e := congrFun hu e
      have hne1 : (edgeOf e).1 ≠ v := by
        simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
          beq_iff_eq, not_or] at he; exact he.1
      have hne2 : (edgeOf e).2 ≠ v := by
        simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
          beq_iff_eq, not_or] at he; exact he.2
      have hrem_eq : (R_rem *ᵥ restrictVec (velVec u)) ⟨e, he⟩ = (rigidityMatrix P *ᵥ velVec u) e := by
        simp only [Matrix.mulVec, dotProduct, R_rem, restrictVec, LinearMap.coe_mk, AddHom.coe_mk]
        let e20 : (V_rem × Fin 2) ⊕ Fin 2 ≃ Fin 20 :=
          { toFun := fun z => match z with | Sum.inl wc => colOf wc.1.1 wc.2 | Sum.inr c => colOf v c
            invFun := fun col =>
              let w : V := ⟨col.1 / 2, by omega⟩; let c : Fin 2 := ⟨col.1 % 2, by omega⟩
              if hw : w = v then Sum.inr c else Sum.inl (⟨w, hw⟩, c)
            left_inv := fun z => by
              rcases z with ⟨⟨w, hw⟩, c⟩ | c
              · have hdiv : (⟨(colOf w c).1 / 2, by omega⟩ : V) = w := Fin.ext (by simp [colOf]; omega)
                have hmod : (⟨(colOf w c).1 % 2, by omega⟩ : Fin 2) = c := Fin.ext (by simp [colOf]; omega)
                simp [hdiv, hmod, hw]
              · have hdiv : (⟨(colOf v c).1 / 2, by omega⟩ : V) = v := Fin.ext (by simp [colOf]; omega)
                have hmod : (⟨(colOf v c).1 % 2, by omega⟩ : Fin 2) = c := Fin.ext (by simp [colOf]; omega)
                simp [hdiv, hmod]
            right_inv := fun col => by
              dsimp only; split_ifs with hw
              · have hdiv : col.1 / 2 = v.1 := congrArg Fin.val hw
                exact Fin.ext (by simp [colOf]; omega)
              · exact Fin.ext (by simp [colOf]; omega) }
        rw [← Equiv.sum_comp e20, Fintype.sum_sum_type, Fin.sum_univ_two]
        have hne1' : v ≠ (edgeFn e).1 := Ne.symm hne1
        have hne2' : v ≠ (edgeFn e).2 := Ne.symm hne2
        have hv0 : rigidityMatrix P e (colOf v 0) = 0 := by
          have hdiv : (⟨(colOf v 0).1 / 2, by omega⟩ : V) = v := Fin.ext (by simp [colOf])
          simp [rigidityMatrix, rigidityEntry, hdiv, hne1', hne2']
        have hv1 : rigidityMatrix P e (colOf v 1) = 0 := by
          have hdiv : (⟨(colOf v 1).1 / 2, by omega⟩ : V) = v := Fin.ext (by simp [colOf]; omega)
          simp [rigidityMatrix, rigidityEntry, hdiv, hne1', hne2']
        simp [e20, hv0, hv1]
      rw [hrem_eq]; exact hu_e
    obtain ⟨⟨x, hx⟩, hρx⟩ := hρ_surj ⟨restrictVec (velVec u), hu_rem⟩
    have hx' : rigidityMatrix Pp *ᵥ x = 0 := by
      simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hx
    have hu_ext_agree : ∀ w : V, w ≠ v → ofVelVec x w = u w := fun w hw => by
      have h0 : x (colOf w 0) = velVec u (colOf w 0) :=
        congrFun (congrArg Subtype.val hρx) (⟨w, hw⟩, 0)
      have h1 : x (colOf w 1) = velVec u (colOf w 1) :=
        congrFun (congrArg Subtype.val hρx) (⟨w, hw⟩, 1)
      have hv0 : velVec u (colOf w 0) = (u w).1 := by simp [velVec, colOf]
      have hv1 : velVec u (colOf w 1) = (u w).2 := by
        have hd : (2 * w.1 + 1) / 2 = w.1 := by omega
        simp [velVec, colOf, hd]
      exact Prod.ext (h0.trans hv0) (h1.trans hv1)
    refine ⟨ofVelVec x v, ?_, ?_, ?_⟩
    · have h1 := congrFun hx' e₁
      rw [← velVec_ofVelVec x, rigidityMatrix_mulVec_velVec] at h1
      rcases hbe1 with h | h <;> rw [h] at h1 <;>
        (simp only [Pp, Function.update_self, Function.update_of_ne hn1v, hu_ext_agree n₁ hn1v,
          Pi.zero_apply] at h1; linarith)
    · have h2 := congrFun hx' e₂
      rw [← velVec_ofVelVec x, rigidityMatrix_mulVec_velVec] at h2
      rcases hbe2 with h | h <;> rw [h] at h2 <;>
        (simp only [Pp, Function.update_self, Function.update_of_ne hn2v, hu_ext_agree n₂ hn2v,
          Pi.zero_apply] at h2; linarith)
    · have h3 := congrFun hx' e₃
      rw [← velVec_ofVelVec x, rigidityMatrix_mulVec_velVec] at h3
      rcases hbe3 with h | h <;> rw [h] at h3 <;>
        (simp only [Pp, Function.update_self, Function.update_of_ne hn3v, hu_ext_agree n₃ hn3v,
          Pi.zero_apply] at h3; linarith)
  -- The 3 neighbors occupy pairwise distinct points because their supporting lines through `P v` are distinct
  have hlines := deg3_three_distinct_lines hP hsing v hv
  have hdet12 : det2 ((P n₁).1 - (P v).1, (P n₁).2 - (P v).2) ((P n₂).1 - (P v).1, (P n₂).2 - (P v).2) ≠ 0 := hlines.1
  have hdet13 : det2 ((P n₁).1 - (P v).1, (P n₁).2 - (P v).2) ((P n₃).1 - (P v).1, (P n₃).2 - (P v).2) ≠ 0 := hlines.2.1
  have hdet23 : det2 ((P n₂).1 - (P v).1, (P n₂).2 - (P v).2) ((P n₃).1 - (P v).1, (P n₃).2 - (P v).2) ≠ 0 := hlines.2.2
  have hp12 : P n₁ ≠ P n₂ := fun h => hdet12 (by simp only [det2, h]; ring)
  have hp13 : P n₁ ≠ P n₃ := fun h => hdet13 (by simp only [det2, h]; ring)
  have hp23 : P n₂ ≠ P n₃ := fun h => hdet23 (by simp only [det2, h]; ring)
  obtain ⟨tx, ty, ω, hu1, hu2, hu3, huniq_w⟩ := lemma_5_2 (P n₁) (P n₂) (P n₃) (u n₁) (u n₂) (u n₃)
    hp12 hp13 hp23 hext
  -- At the original `P v`, `u v` satisfies the 3 bar equations, so `u v = (tx - ω (P v).2, ty + ω (P v).1)`!
  have huv : u v = (tx - ω * (P v).2, ty + ω * (P v).1) := by
    refine huniq_w (P v) (u v) (Or.inl hdet12) ?_ ?_ ?_
    · have h1 := congrFun hu e₁; rw [rigidityMatrix_mulVec_velVec] at h1
      rcases hbe1 with h | h <;> rw [h] at h1 <;> (simp only [Pi.zero_apply] at h1; linarith)
    · have h2 := congrFun hu e₂; rw [rigidityMatrix_mulVec_velVec] at h2
      rcases hbe2 with h | h <;> rw [h] at h2 <;> (simp only [Pi.zero_apply] at h2; linarith)
    · have h3 := congrFun hu e₃; rw [rigidityMatrix_mulVec_velVec] at h3
      rcases hbe3 with h | h <;> rw [h] at h3 <;> (simp only [Pi.zero_apply] at h3; linarith)
  have hnbr_set : neighbors v = {n₁, n₂, n₃} := deg3_neighbors_eq v hv
  refine ⟨tx, ty, ω, fun w hw => ?_⟩
  rcases hw with rfl | hmem
  · exact huv
  · rw [hnbr_set] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hu1
    · exact hu2
    · exact hu3

/-- Two infinitesimal rigid motions agreeing at two distinct points are equal. -/
private theorem rigidMotion_eq_of_agree_two {q₁ q₂ : ℝ × ℝ} (hne : q₁ ≠ q₂)
    {tx₁ ty₁ ω₁ tx₂ ty₂ ω₂ : ℝ}
    (h1 : (tx₁ - ω₁ * q₁.2, ty₁ + ω₁ * q₁.1) = (tx₂ - ω₂ * q₁.2, ty₂ + ω₂ * q₁.1))
    (h2 : (tx₁ - ω₁ * q₂.2, ty₁ + ω₁ * q₂.1) = (tx₂ - ω₂ * q₂.2, ty₂ + ω₂ * q₂.1)) :
    tx₁ = tx₂ ∧ ty₁ = ty₂ ∧ ω₁ = ω₂ := by
  have h1x := congrArg Prod.fst h1
  have h1y := congrArg Prod.snd h1
  have h2x := congrArg Prod.fst h2
  have h2y := congrArg Prod.snd h2
  dsimp only at h1x h1y h2x h2y
  have hω : ω₁ = ω₂ := by
    by_contra hneω
    apply hne
    have hdy : (ω₁ - ω₂) * (q₂.2 - q₁.2) = 0 := by linarith
    have hdx : (ω₁ - ω₂) * (q₂.1 - q₁.1) = 0 := by linarith
    have hx := (mul_eq_zero.1 hdx).resolve_left (sub_ne_zero.2 hneω)
    have hy := (mul_eq_zero.1 hdy).resolve_left (sub_ne_zero.2 hneω)
    exact Prod.ext (by linarith) (by linarith)
  subst hω
  refine ⟨by linarith, by linarith, rfl⟩

/-- **Lemma 5.3 (Preprint 1, Section 5.2)**:
    The hypersurface `F = 0` is smooth (`fderiv ℝ evalF P ≠ 0`) at every point `P ∈ U_locus`. -/
theorem lemma_5_3_smooth_on_U {P : Placement ℝ} (hP : P ∈ U_locus) :
    fderiv ℝ (fun Q : Placement ℝ => evalF Q) P ≠ 0 := by
  intro hsing
  obtain ⟨u, hu_ker, hu_nonrig⟩ := exists_nonrigid_motion_of_mem_U hP
  -- Obtain a rigid motion `(tx v, ty v, ω v)` on the closed star of each degree-3 vertex `v`
  have hstar : ∀ v ∈ deg3Verts, ∃ tx ty ω : ℝ, ∀ w : V, (w = v ∨ w ∈ neighbors v) →
      u w = (tx - ω * (P w).2, ty + ω * (P w).1) :=
    fun v hv => motion_rigid_on_deg3_star hP hsing hu_ker v hv
  -- Any two distinct anchors occupy distinct points, because they share a star among `{0,2,4,6}`
  have hanc_dist : ∀ a ∈ anchors, ∀ b ∈ anchors, a ≠ b → P a ≠ P b := by
    intro a ha b hb hab
    obtain ⟨v, hv, hav, hbv⟩ := anchors_pair_in_star a b ha hb hab
    have hv3 : v ∈ deg3Verts := mem_deg3_of_mem_outer4 v hv
    have ⟨h12, h13, h23⟩ := deg3_three_distinct_lines hP hsing v hv3
    have hcheck : ∀ (v' : V), v' ∈ ({0, 2, 4, 6} : Finset V) →
        ∀ a' ∈ neighbors v', ∀ b' ∈ neighbors v', a' ≠ b' →
        let (n₁, n₂, n₃) := deg3Nbrs v'
        (a' = n₁ ∧ b' = n₂) ∨ (a' = n₂ ∧ b' = n₁) ∨
        (a' = n₁ ∧ b' = n₃) ∨ (a' = n₃ ∧ b' = n₁) ∨
        (a' = n₂ ∧ b' = n₃) ∨ (a' = n₃ ∧ b' = n₂) := by decide
    have hc := hcheck v hv a hav b hbv hab
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      intro hpeq
    · exact h12 (by simp only [det2, hpeq]; ring)
    · exact h12 (by simp only [det2, hpeq]; ring)
    · exact h13 (by simp only [det2, hpeq]; ring)
    · exact h13 (by simp only [det2, hpeq]; ring)
    · exact h23 (by simp only [det2, hpeq]; ring)
    · exact h23 (by simp only [det2, hpeq]; ring)
  -- Get the rigid motions for stars 0, 2, 4, 6, 8
  obtain ⟨tx0, ty0, ω0, h0⟩ := hstar 0 (by decide)
  obtain ⟨tx2, ty2, ω2, h2⟩ := hstar 2 (by decide)
  obtain ⟨tx4, ty4, ω4, h4⟩ := hstar 4 (by decide)
  obtain ⟨tx6, ty6, ω6, h6⟩ := hstar 6 (by decide)
  obtain ⟨tx8, ty8, ω8, h8⟩ := hstar 8 (by decide)
  -- Star 0 (`{0, 1, 5, 7}`) and star 2 (`{2, 1, 3, 7}`) share anchors 1, 7
  have h02 : tx2 = tx0 ∧ ty2 = ty0 ∧ ω2 = ω0 :=
    rigidMotion_eq_of_agree_two (hanc_dist 1 (by decide) 7 (by decide) (by decide))
      ((h2 1 (Or.inr (by rw [star_2_neighbors]; decide))).symm.trans (h0 1 (Or.inr (by rw [star_0_neighbors]; decide))))
      ((h2 7 (Or.inr (by rw [star_2_neighbors]; decide))).symm.trans (h0 7 (Or.inr (by rw [star_0_neighbors]; decide))))
  -- Star 0 (`{0, 1, 5, 7}`) and star 4 (`{4, 1, 3, 5}`) share anchors 1, 5
  have h04 : tx4 = tx0 ∧ ty4 = ty0 ∧ ω4 = ω0 :=
    rigidMotion_eq_of_agree_two (hanc_dist 1 (by decide) 5 (by decide) (by decide))
      ((h4 1 (Or.inr (by rw [star_4_neighbors]; decide))).symm.trans (h0 1 (Or.inr (by rw [star_0_neighbors]; decide))))
      ((h4 5 (Or.inr (by rw [star_4_neighbors]; decide))).symm.trans (h0 5 (Or.inr (by rw [star_0_neighbors]; decide))))
  -- Star 0 (`{0, 1, 5, 7}`) and star 6 (`{6, 3, 5, 7}`) share anchors 5, 7
  have h06 : tx6 = tx0 ∧ ty6 = ty0 ∧ ω6 = ω0 :=
    rigidMotion_eq_of_agree_two (hanc_dist 5 (by decide) 7 (by decide) (by decide))
      ((h6 5 (Or.inr (by rw [star_6_neighbors]; decide))).symm.trans (h0 5 (Or.inr (by rw [star_0_neighbors]; decide))))
      ((h6 7 (Or.inr (by rw [star_6_neighbors]; decide))).symm.trans (h0 7 (Or.inr (by rw [star_0_neighbors]; decide))))
  -- Star 0 (`{0, 1, 5, 7}`) and star 8 (`{8, 5, 7, 9}`) share anchors 5, 7
  have h08 : tx8 = tx0 ∧ ty8 = ty0 ∧ ω8 = ω0 :=
    rigidMotion_eq_of_agree_two (hanc_dist 5 (by decide) 7 (by decide) (by decide))
      ((h8 5 (Or.inr (by rw [star_8_neighbors]; decide))).symm.trans (h0 5 (Or.inr (by rw [star_0_neighbors]; decide))))
      ((h8 7 (Or.inr (by rw [star_8_neighbors]; decide))).symm.trans (h0 7 (Or.inr (by rw [star_0_neighbors]; decide))))
  -- Therefore `u = rigidMotionOf P tx0 ty0 ω0` on ALL 10 vertices!
  apply hu_nonrig tx0 ty0 ω0
  funext v
  dsimp only [rigidMotionOf]
  match v with
  | 0 => exact h0 0 (Or.inl rfl)
  | 1 => exact h0 1 (Or.inr (by rw [star_0_neighbors]; decide))
  | 2 => simpa [h02.1, h02.2.1, h02.2.2] using h2 2 (Or.inl rfl)
  | 3 => simpa [h02.1, h02.2.1, h02.2.2] using h2 3 (Or.inr (by rw [star_2_neighbors]; decide))
  | 4 => simpa [h04.1, h04.2.1, h04.2.2] using h4 4 (Or.inl rfl)
  | 5 => exact h0 5 (Or.inr (by rw [star_0_neighbors]; decide))
  | 6 => simpa [h06.1, h06.2.1, h06.2.2] using h6 6 (Or.inl rfl)
  | 7 => exact h0 7 (Or.inr (by rw [star_0_neighbors]; decide))
  | 8 => simpa [h08.1, h08.2.1, h08.2.2] using h8 8 (Or.inl rfl)
  | 9 => simpa [h08.1, h08.2.1, h08.2.2] using h8 9 (Or.inr (by rw [star_8_neighbors]; decide))

end Karpenkov.Smoothness
