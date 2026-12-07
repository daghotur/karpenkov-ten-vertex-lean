import Karpenkov.StrongEquations
import Karpenkov.Smoothness
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Self-Stress Strata, Smooth 19-Manifold Structure, Boolean Test, and Remark 5.4

Formalizes Section 5.3, Theorem 1.1(2), the Boolean strong-equation test for `U`,
Remark 5.4, and the strata separation from Remark 3.2:

1. **Stress Equivalence & Strata**:
   - `StressEquiv P Q`: sign-preserving homeomorphism `StressSpace P ≃ₜ StressSpace Q`.
   - `IsStratum S`: maximal connected set of placements with pairwise `StressEquiv` stress spaces.
   - `stressEquiv_mem_U_locus`: any placement sign-equivalent to a point of `U_locus` lies in `U_locus`.
   - `signClass σ` (`U_σ`): open-and-closed partition of `U_locus` by normalized Gram-adjugate signs
     `sgn C_{e,0}`; connected components of `U_σ` equal connected components of `U_locus`.
   - `isStratum_connectedComponentIn_U`, `isStratum_eq_connectedComponentIn_U`: strata meeting
     `U_locus` are precisely the connected components of `U_locus` (and of `U_σ`).
2. **Smooth 19-Manifold Charts on `U_locus`**:
   - `contDiff_evalF`: `evalF` is real-analytic (`C^ω`, hence `C^∞`).
   - `U_locus_locally_smooth_graph_19`: via `ContDiffAt.implicitFunction` and Lemma 5.3
     (`lemma_5_3_smooth_on_U`), every `P ∈ U_locus` has a neighborhood in `U_locus` (and in its
     connected component / stratum) that is the `C^ω` graph of a function over an open ball in `ℝ^19`.
3. **Codimension `≥ 2` Outside `U_locus` & Codimension-1 Strata Classification**:
   - `exists_elim_poly_of_bad_locus`: using `F_ℝ_irreducible` (`Lemma 5.1`), `P20_cofactor_ne_zero`,
     and Bézout elimination over `FractionRing (MvPolynomial (Fin 19) ℝ)`, for any coordinate `i₀`
     in which `F` varies, there is a nonzero 19-variable polynomial `R` vanishing on the projection
     of `{evalF = 0} \ U_locus` (proving codimension `≥ 2`, real dimension `≤ 18`).
   - `dense_U_locus_in_smoothF`: every neighborhood of any smooth point of `F = 0` meets `U_locus`,
     so no open 19-dimensional subset of `{evalF = 0}` lies outside `U_locus`.
   - `unstressed_stratum_isOpen`: every stratum in `{evalF ≠ 0}` is open in `ℝ²⁰` (dimension 20).
4. **Boolean Strong-Equation Test for `U_locus`** (Section 5.3, p. 11):
   - `systemGMinusE e`: 2730 strong equations testing `rank R_{-e} < 16` via sum of squares of the
     17 maximal `16×16` minors of the `16×17` pinned matrix for `G - e`.
   - `no_frame_not_mem_U_locus`: frameless placements lie outside `U_locus` (using `Graph.oddCycle5`).
   - `mem_U_locus_iff_boolean_strongEq`:
     `P ∈ U_locus ↔ P ∈ solutionSet system2730 ∧ ∀ e : E, P ∉ solutionSet (systemGMinusE e)`.
5. **Remark 5.4 & Remark 3.2 Strata Separation**:
   - `U_locus_not_closed_by_dilation`: positive dilations `t • P(20)` remain in the same stratum
     and converge to `0 ∉ U_locus`.
   - `P_family_two_sides_distinct_strata`: for small `δ > 0`, `P_family (19 - δ)` and
     `P_family (19 + δ)` lie in `U_locus ∩ GPLocus` in **distinct strata**.
   - `U_locus_not_relClosed_in_GP_smooth` & `U_locus_ne_finite_union_strongEq`:
     `U_locus` is not relatively closed in `GPLocus ∩ Smooth(F = 0)` and cannot be a finite union
     of solution sets of strong geometric equation systems.
-/

namespace Karpenkov.Strata

open Karpenkov.Graph Karpenkov.MatrixCert Karpenkov.Rigidity Karpenkov.Counterexample
open Karpenkov.StrongEquations Karpenkov.Irreducibility Karpenkov.Smoothness
open Matrix
open scoped Matrix Topology ContDiff

/-! ## Section 1: Self-Stress Equivalence, Sign Classes `U_σ`, and Strata -/

/-- Two placements `P, Q` have combinatorially equivalent self-stress spaces if there exists a
    homeomorphism `StressSpace P ≃ₜ StressSpace Q` preserving the sign (`> 0`, `< 0`, `= 0`)
    of every edge coordinate. -/
def StressEquiv (P Q : Placement ℝ) : Prop :=
  ∃ φ : StressSpace P ≃ₜ StressSpace Q,
    ∀ (s : StressSpace P) (e : E),
      (0 < s.1 e ↔ 0 < (φ s).1 e) ∧ (s.1 e < 0 ↔ (φ s).1 e < 0)

theorem stressEquiv_refl (P : Placement ℝ) : StressEquiv P P :=
  ⟨Homeomorph.refl _, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩

theorem stressEquiv_symm {P Q : Placement ℝ} (h : StressEquiv P Q) : StressEquiv Q P := by
  rcases h with ⟨φ, hφ⟩
  refine ⟨φ.symm, fun t e => ?_⟩
  have h1 := hφ (φ.symm t) e
  rw [φ.apply_symm_apply] at h1
  exact ⟨h1.1.symm, h1.2.symm⟩

theorem stressEquiv_trans {P Q R : Placement ℝ} (h1 : StressEquiv P Q) (h2 : StressEquiv Q R) :
    StressEquiv P R := by
  rcases h1 with ⟨φ, hφ⟩
  rcases h2 with ⟨ψ, hψ⟩
  refine ⟨φ.trans ψ, fun s e => ?_⟩
  exact ⟨(hφ s e).1.trans (hψ (φ s) e).1, (hφ s e).2.trans (hψ (φ s) e).2⟩

/-- A self-stress stratum is a maximal connected set of placements with pairwise equivalent
    self-stress spaces. -/
def IsStratum (S : Set (Placement ℝ)) : Prop :=
  IsConnected S ∧
  (∀ P ∈ S, ∀ Q ∈ S, StressEquiv P Q) ∧
  ∀ T : Set (Placement ℝ), IsConnected T → (∀ P ∈ T, ∀ Q ∈ T, StressEquiv P Q) → S ⊆ T → T = S

/-- A sign-preserving homeomorphism preserves zero coordinates. -/
private theorem signPreserve_eq_zero_iff {P Q : Placement ℝ}
    {φ : StressSpace P ≃ₜ StressSpace Q}
    (hφ : ∀ (s : StressSpace P) (e : E), (0 < s.1 e ↔ 0 < (φ s).1 e) ∧ (s.1 e < 0 ↔ (φ s).1 e < 0))
    (s : StressSpace P) (e : E) :
    s.1 e = 0 ↔ (φ s).1 e = 0 := by
  have hlt := (hφ s e).2
  have hgt := (hφ s e).1
  constructor <;> intro h0
  · rcases lt_trichotomy ((φ s).1 e) 0 with h | h | h
    · exact absurd (hlt.2 h) (by linarith)
    · exact h
    · exact absurd (hgt.2 h) (by linarith)
  · rcases lt_trichotomy (s.1 e) 0 with h | h | h
    · exact absurd (hlt.1 h) (by linarith)
    · exact h
    · exact absurd (hgt.1 h) (by linarith)

/-- Any placement sign-equivalent to a placement in `U_locus` also lies in `U_locus`. -/
theorem stressEquiv_mem_U_locus {P Q : Placement ℝ} (hP : P ∈ U_locus) (heq : StressEquiv P Q) :
    Q ∈ U_locus := by
  obtain ⟨s, hs, hfull, _⟩ := (U_locus_iff_unique_full_support P).1 hP
  rcases heq with ⟨φ, hφ⟩
  let t : StressSpace Q := φ ⟨s, hs⟩
  have ht_full : ∀ e : E, t.1 e ≠ 0 := fun e h0 =>
    hfull e ((signPreserve_eq_zero_iff hφ ⟨s, hs⟩ e).2 h0)
  have hQ_all_full : ∀ u ∈ StressSpace Q, u ≠ 0 → ∀ e : E, u e ≠ 0 := by
    intro u hu hu0 e hue0
    let pre : StressSpace P := φ.symm ⟨u, hu⟩
    have hpre_eq : φ pre = ⟨u, hu⟩ := φ.apply_symm_apply _
    have hpre_e0 : pre.1 e = 0 := by
      rw [signPreserve_eq_zero_iff hφ pre e, hpre_eq]; exact hue0
    have hpre0 : pre.1 = 0 := (rank_del_eq_16_iff P e).1 (hP.2 e) pre.1 pre.2 hpre_e0
    apply hu0
    ext e'
    have hpre_e'0 : pre.1 e' = 0 := congrFun hpre0 e'
    have := (signPreserve_eq_zero_iff hφ pre e').1 hpre_e'0
    rw [hpre_eq] at this
    exact this
  rw [U_locus_iff_unique_full_support]
  refine ⟨t.1, t.2, ht_full, fun u hu => ?_⟩
  let c : ℝ := u 0 / t.1 0
  have hdiff_mem : u - c • t.1 ∈ StressSpace Q :=
    Submodule.sub_mem _ hu (Submodule.smul_mem _ c t.2)
  have hdiff_0 : (u - c • t.1) 0 = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
    rw [div_mul_cancel₀ _ (ht_full 0), sub_self]
  have hdiff_eq0 : u - c • t.1 = 0 := by
    by_contra hne
    exact hQ_all_full _ hdiff_mem hne 0 hdiff_0
  exact ⟨c, sub_eq_zero.1 hdiff_eq0⟩

/-- Normalized sign vector on `U_locus`: `normSign P e = true ↔ 0 < C_{e, 0}(P)`
    (corresponding to normalizing `s_{01} > 0`, Section 5.3). -/
noncomputable def normSign (P : Placement ℝ) (e : E) : Bool :=
  decide (0 < gramAdj P e 0)

/-- The sign class `U_σ = {P ∈ U_locus | ∀ e, σ_e C_{e,0}(P) > 0}` from Section 5.3. -/
def signClass (σ : E → Bool) : Set (Placement ℝ) :=
  {P ∈ U_locus | ∀ e : E, 0 < (if σ e then (1 : ℝ) else -1) * gramAdj P e 0}

/-- On `U_locus`, every entry `gramAdj P e₁ e₂` is nonzero. -/
theorem gramAdj_ne_zero_of_mem_U {P : Placement ℝ} (hP : P ∈ U_locus) (e₁ e₂ : E) :
    gramAdj P e₁ e₂ ≠ 0 := by
  obtain ⟨s, hs, hfull, _⟩ := (U_locus_iff_unique_full_support P).1 hP
  have hs0 : s ≠ 0 := fun h => hfull 0 (by simp [h])
  obtain ⟨c, hc, hfac⟩ := gramAdj_eq_pos_mul_outer hP hs hs0
  rw [hfac e₁ e₂]
  exact mul_ne_zero (mul_ne_zero (ne_of_gt hc) (hfull e₁)) (hfull e₂)

theorem mem_signClass_normSign {P : Placement ℝ} (hP : P ∈ U_locus) :
    P ∈ signClass (normSign P) := by
  refine ⟨hP, fun e => ?_⟩
  have hne := gramAdj_ne_zero_of_mem_U hP e 0
  unfold normSign
  by_cases hpos : 0 < gramAdj P e 0
  · simp [hpos]
  · have hneg : gramAdj P e 0 < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
    simp [hpos]; linarith

theorem normSign_zero_of_mem_U {P : Placement ℝ} (hP : P ∈ U_locus) :
    normSign P 0 = true := by
  have h00 : 0 < gramAdj P 0 0 := (gramAdj_diag_pos_iff P 0).2 (hP.2 0)
  simp [normSign, h00]

theorem signClass_disjoint {σ₁ σ₂ : E → Bool} (hne : σ₁ ≠ σ₂) :
    Disjoint (signClass σ₁) (signClass σ₂) := by
  rw [Set.disjoint_iff]
  rintro P ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  have hex : ∃ e : E, σ₁ e ≠ σ₂ e := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨e, he⟩
  have h1e := h1 e
  have h2e := h2 e
  cases hσ1 : σ₁ e <;> cases hσ2 : σ₂ e <;> simp_all <;> linarith

/-- Every sign class `U_σ` is open in `U_locus` (`U_σ = W_σ ∩ U_locus` for an open set `W_σ`). -/
theorem isOpen_signClass_in_U (σ : E → Bool) :
    ∃ W : Set (Placement ℝ), IsOpen W ∧ signClass σ = W ∩ U_locus := by
  refine ⟨⋂ e : E, {P | 0 < (if σ e then (1 : ℝ) else -1) * gramAdj P e 0},
    isOpen_iInter_of_finite fun e => isOpen_lt continuous_const
      (continuous_const.mul (continuous_gramAdj_entry e 0)), ?_⟩
  ext P
  simp [signClass, and_comm]

/-- Every sign class `U_σ` is relatively closed in `U_locus` (its complement in `U_locus` is a
    union of the other open sign classes). -/
theorem isClosed_signClass_in_U (σ : E → Bool) :
    ∃ C : Set (Placement ℝ), IsClosed C ∧ signClass σ = C ∩ U_locus := by
  let W_other : Set (Placement ℝ) :=
    ⋃ (τ : E → Bool) (_ : τ ≠ σ), ⋂ e : E, {P | 0 < (if τ e then (1 : ℝ) else -1) * gramAdj P e 0}
  have hopen : IsOpen W_other :=
    isOpen_iUnion fun τ => isOpen_iUnion fun _ =>
      isOpen_iInter_of_finite fun e => isOpen_lt continuous_const
        (continuous_const.mul (continuous_gramAdj_entry e 0))
  refine ⟨W_otherᶜ, hopen.isClosed_compl, ?_⟩
  ext P
  simp only [Set.mem_inter_iff, Set.mem_compl_iff]
  constructor
  · intro hP
    refine ⟨fun hmem => ?_, hP.1⟩
    simp only [W_other, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨τ, hne, hτ⟩
    exact Set.disjoint_left.1 (signClass_disjoint hne) ⟨hP.1, hτ⟩ hP
  · rintro ⟨hnot, hU⟩
    by_cases hσ : normSign P = σ
    · rw [← hσ]; exact mem_signClass_normSign hU
    · exfalso
      apply hnot
      simp only [W_other, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨normSign P, hσ, (mem_signClass_normSign hU).2⟩

/-- Two placements in the same sign class `U_σ` have equivalent self-stress spaces
    (via an explicit linear homeomorphism). -/
theorem stressEquiv_of_mem_signClass {σ : E → Bool} {P Q : Placement ℝ}
    (hP : P ∈ signClass σ) (hQ : Q ∈ signClass σ) :
    StressEquiv P Q := by
  obtain ⟨sP₀, hsP₀, hfullP₀, huniqP₀⟩ := (U_locus_iff_unique_full_support P).1 hP.1
  obtain ⟨sQ₀, hsQ₀, hfullQ₀, huniqQ₀⟩ := (U_locus_iff_unique_full_support Q).1 hQ.1
  let sP : E → ℝ := if 0 < sP₀ 0 then sP₀ else -sP₀
  let sQ : E → ℝ := if 0 < sQ₀ 0 then sQ₀ else -sQ₀
  have hsP : sP ∈ StressSpace P := by
    dsimp only [sP]; split_ifs
    · exact hsP₀
    · exact Submodule.neg_mem _ hsP₀
  have hsQ : sQ ∈ StressSpace Q := by
    dsimp only [sQ]; split_ifs
    · exact hsQ₀
    · exact Submodule.neg_mem _ hsQ₀
  have hsP0_pos : 0 < sP 0 := by
    dsimp only [sP]; split_ifs with h
    · exact h
    · have hne := hfullP₀ 0
      simp only [Pi.neg_apply]
      have : sP₀ 0 < 0 := lt_of_le_of_ne (le_of_not_gt h) hne
      linarith
  have hsQ0_pos : 0 < sQ 0 := by
    dsimp only [sQ]; split_ifs with h
    · exact h
    · have hne := hfullQ₀ 0
      simp only [Pi.neg_apply]
      have : sQ₀ 0 < 0 := lt_of_le_of_ne (le_of_not_gt h) hne
      linarith
  have hsP_ne : sP ≠ 0 := fun h => ne_of_gt hsP0_pos (by simp [h])
  have hsQ_ne : sQ ≠ 0 := fun h => ne_of_gt hsQ0_pos (by simp [h])
  have huniqP : ∀ u ∈ StressSpace P, u = (u 0 / sP 0) • sP := fun u hu => by
    obtain ⟨c, rfl⟩ := huniqP₀ u hu
    have hmul : ∃ α : ℝ, sP = α • sP₀ ∧ α ≠ 0 := by
      dsimp only [sP]; split_ifs
      · exact ⟨1, by simp, one_ne_zero⟩
      · exact ⟨-1, by simp, neg_ne_zero.2 one_ne_zero⟩
    rcases hmul with ⟨α, hαeq, hα0⟩
    ext e
    simp only [Pi.smul_apply, smul_eq_mul, hαeq]
    have h0 : sP₀ 0 ≠ 0 := hfullP₀ 0
    field_simp [hα0, h0]
  have huniqQ : ∀ u ∈ StressSpace Q, u = (u 0 / sQ 0) • sQ := fun u hu => by
    obtain ⟨c, rfl⟩ := huniqQ₀ u hu
    have hmul : ∃ α : ℝ, sQ = α • sQ₀ ∧ α ≠ 0 := by
      dsimp only [sQ]; split_ifs
      · exact ⟨1, by simp, one_ne_zero⟩
      · exact ⟨-1, by simp, neg_ne_zero.2 one_ne_zero⟩
    rcases hmul with ⟨α, hαeq, hα0⟩
    ext e
    simp only [Pi.smul_apply, smul_eq_mul, hαeq]
    have h0 : sQ₀ 0 ≠ 0 := hfullQ₀ 0
    field_simp [hα0, h0]
  have hsame_sign : ∀ e : E, 0 < sP e * sQ e := by
    intro e
    obtain ⟨cP, hcP, hCP⟩ := gramAdj_eq_pos_mul_outer hP.1 hsP hsP_ne
    obtain ⟨cQ, hcQ, hCQ⟩ := gramAdj_eq_pos_mul_outer hQ.1 hsQ hsQ_ne
    have h1 := hP.2 e
    have h2 := hQ.2 e
    rw [hCP e 0] at h1
    rw [hCQ e 0] at h2
    let sg : ℝ := if σ e then 1 else -1
    have hsg_sq : sg * sg = 1 := by dsimp [sg]; split_ifs <;> norm_num
    have hprod : 0 < (sg * (cP * sP e * sP 0)) * (sg * (cQ * sQ e * sQ 0)) := mul_pos h1 h2
    have hrew : (sg * (cP * sP e * sP 0)) * (sg * (cQ * sQ e * sQ 0)) =
        (sg * sg) * (cP * cQ * sP 0 * sQ 0) * (sP e * sQ e) := by ring
    rw [hrew, hsg_sq, one_mul] at hprod
    have hpos_fac : 0 < cP * cQ * sP 0 * sQ 0 :=
      mul_pos (mul_pos (mul_pos hcP hcQ) hsP0_pos) hsQ0_pos
    nlinarith
  let φ : StressSpace P ≃ₜ StressSpace Q :=
    { toFun := fun x => ⟨(x.1 0 / sP 0) • sQ, Submodule.smul_mem _ _ hsQ⟩
      invFun := fun y => ⟨(y.1 0 / sQ 0) • sP, Submodule.smul_mem _ _ hsP⟩
      left_inv := fun x => by
        apply Subtype.ext
        dsimp only
        have h0 : ((x.1 0 / sP 0) • sQ) 0 / sQ 0 = x.1 0 / sP 0 := by
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [mul_div_cancel_right₀ _ (ne_of_gt hsQ0_pos)]
        rw [h0, ← huniqP x.1 x.2]
      right_inv := fun y => by
        apply Subtype.ext
        dsimp only
        have h0 : ((y.1 0 / sQ 0) • sP) 0 / sP 0 = y.1 0 / sQ 0 := by
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [mul_div_cancel_right₀ _ (ne_of_gt hsP0_pos)]
        rw [h0, ← huniqQ y.1 y.2]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hc0 : Continuous (fun x : StressSpace P => x.1 0) :=
          (continuous_apply (0 : E)).comp continuous_subtype_val
        exact (hc0.div_const (sP 0)).smul continuous_const
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have hc0 : Continuous (fun y : StressSpace Q => y.1 0) :=
          (continuous_apply (0 : E)).comp continuous_subtype_val
        exact (hc0.div_const (sQ 0)).smul continuous_const }
  refine ⟨φ, fun x e => ?_⟩
  have hx := huniqP x.1 x.2
  have hxe : x.1 e = (x.1 0 / sP 0) * sP e := by
    have := congrFun hx e
    simpa [Pi.smul_apply, smul_eq_mul] using this
  have hye : (φ x).1 e = (x.1 0 / sP 0) * sQ e := rfl
  have hss := hsame_sign e
  rw [hxe, hye]
  have hsP_ne_e : sP e ≠ 0 := fun h0 => by rw [h0, zero_mul] at hss; linarith
  rcases lt_or_gt_of_ne hsP_ne_e with hsPn | hsPp
  · have hsQn : sQ e < 0 := by nlinarith
    rcases lt_trichotomy (x.1 0 / sP 0) 0 with hc | hc | hc
    · have h1 := mul_pos_of_neg_of_neg hc hsPn
      have h2 := mul_pos_of_neg_of_neg hc hsQn
      constructor <;> constructor <;> intro h <;> linarith
    · rw [hc, zero_mul, zero_mul]; exact ⟨Iff.rfl, Iff.rfl⟩
    · have h1 := mul_neg_of_pos_of_neg hc hsPn
      have h2 := mul_neg_of_pos_of_neg hc hsQn
      constructor <;> constructor <;> intro h <;> linarith
  · have hsQp : 0 < sQ e := by nlinarith
    rcases lt_trichotomy (x.1 0 / sP 0) 0 with hc | hc | hc
    · have h1 := mul_neg_of_neg_of_pos hc hsPp
      have h2 := mul_neg_of_neg_of_pos hc hsQp
      constructor <;> constructor <;> intro h <;> linarith
    · rw [hc, zero_mul, zero_mul]; exact ⟨Iff.rfl, Iff.rfl⟩
    · have h1 := mul_pos hc hsPp
      have h2 := mul_pos hc hsQp
      constructor <;> constructor <;> intro h <;> linarith

/-- On any connected subset of `U_locus`, the normalized sign vector is constant. -/
theorem normSign_const_on_connected {S : Set (Placement ℝ)} (hconn : IsConnected S)
    (hsub : S ⊆ U_locus) {P Q : Placement ℝ} (hP : P ∈ S) (hQ : Q ∈ S) :
    normSign P = normSign Q := by
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_signClass_in_U (normSign P)
  obtain ⟨C, hC_closed, hC_eq⟩ := isClosed_signClass_in_U (normSign P)
  have hdisj : S ⊆ W ∪ Cᶜ := by
    intro R hR
    by_cases hRσ : R ∈ signClass (normSign P)
    · left; rw [hW_eq] at hRσ; exact hRσ.1
    · right; intro hRC; exact hRσ (by rw [hC_eq]; exact ⟨hRC, hsub hR⟩)
  have hinter : S ∩ (W ∩ Cᶜ) = ∅ := by
    ext R
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hRS hRW hRnotC
    have hRσ : R ∈ signClass (normSign P) := by rw [hW_eq]; exact ⟨hRW, hsub hRS⟩
    rw [hC_eq] at hRσ
    exact hRnotC hRσ.1
  have hP_in_W : (S ∩ W).Nonempty := ⟨P, hP, by
    have := mem_signClass_normSign (hsub hP)
    rw [hW_eq] at this; exact this.1⟩
  have hQ_not_Cc : Q ∉ Cᶜ := by
    intro hQCc
    have hQ_in_Cc : (S ∩ Cᶜ).Nonempty := ⟨Q, hQ, hQCc⟩
    have hmeet := hconn.isPreconnected W Cᶜ hW_open hC_closed.isOpen_compl hdisj hP_in_W hQ_in_Cc
    rw [hinter] at hmeet
    exact Set.not_nonempty_empty hmeet
  have hQσ : Q ∈ signClass (normSign P) := by
    rw [hC_eq]; exact ⟨not_not.1 hQ_not_Cc, hsub hQ⟩
  by_contra hne
  exact Set.disjoint_left.1 (signClass_disjoint hne) hQσ (mem_signClass_normSign (hsub hQ))

/-- Connected components of `signClass σ` coincide with connected components of `U_locus`. -/
theorem connectedComponentIn_signClass_eq {σ : E → Bool} {P : Placement ℝ} (hP : P ∈ signClass σ) :
    connectedComponentIn (signClass σ) P = connectedComponentIn U_locus P := by
  apply Set.Subset.antisymm
  · exact connectedComponentIn_mono P fun Q hQ => hQ.1
  · have hconn : IsConnected (connectedComponentIn U_locus P) :=
      isConnected_connectedComponentIn_iff.2 hP.1
    have hsub : connectedComponentIn U_locus P ⊆ signClass σ := by
      intro Q hQ
      have hsame : normSign P = normSign Q :=
        normSign_const_on_connected hconn (connectedComponentIn_subset U_locus P)
          (mem_connectedComponentIn hP.1) hQ
      have hP_norm : normSign P = σ := by
        by_contra hne
        exact Set.disjoint_left.1 (signClass_disjoint hne) (mem_signClass_normSign hP.1) hP
      rw [← hP_norm, hsame]
      exact mem_signClass_normSign (connectedComponentIn_subset U_locus P hQ)
    exact hconn.isPreconnected.subset_connectedComponentIn (mem_connectedComponentIn hP.1) hsub

/-- **Main Strata Characterization on `U_locus` (Section 5.3, Theorem 1.1(2))**:
    Every connected component of `U_locus` is a self-stress stratum, and conversely every
    self-stress stratum intersecting `U_locus` equals `connectedComponentIn U_locus P`. -/
theorem isStratum_connectedComponentIn_U {P : Placement ℝ} (hP : P ∈ U_locus) :
    IsStratum (connectedComponentIn U_locus P) := by
  have hconn : IsConnected (connectedComponentIn U_locus P) :=
    isConnected_connectedComponentIn_iff.2 hP
  refine ⟨hconn, ?_, ?_⟩
  · intro Q hQ R hR
    have hQσ : Q ∈ signClass (normSign P) := by
      rw [← connectedComponentIn_signClass_eq (mem_signClass_normSign hP)] at hQ
      exact connectedComponentIn_subset _ _ hQ
    have hRσ : R ∈ signClass (normSign P) := by
      rw [← connectedComponentIn_signClass_eq (mem_signClass_normSign hP)] at hR
      exact connectedComponentIn_subset _ _ hR
    exact stressEquiv_of_mem_signClass hQσ hRσ
  · intro T hT_conn hT_eq hsub
    apply Set.Subset.antisymm _ hsub
    have hTU : T ⊆ U_locus := fun Q hQ =>
      stressEquiv_mem_U_locus hP (hT_eq P (hsub (mem_connectedComponentIn hP)) Q hQ)
    exact hT_conn.isPreconnected.subset_connectedComponentIn (hsub (mem_connectedComponentIn hP)) hTU

theorem isStratum_eq_connectedComponentIn_U {S : Set (Placement ℝ)} (hS : IsStratum S)
    {P : Placement ℝ} (hPS : P ∈ S) (hPU : P ∈ U_locus) :
    S = connectedComponentIn U_locus P := by
  have hSU : S ⊆ U_locus := fun Q hQ => stressEquiv_mem_U_locus hPU (hS.2.1 P hPS Q hQ)
  have hsub : S ⊆ connectedComponentIn U_locus P :=
    hS.1.isPreconnected.subset_connectedComponentIn hPS hSU
  have hstr := isStratum_connectedComponentIn_U hPU
  exact (hS.2.2 _ hstr.1 hstr.2.1 hsub).symm

/-! ## Section 2: Smooth 19-Manifold Local Charts on `U_locus` -/

/-- Continuous linear equivalence between `Placement ℝ` and `Fin 20 → ℝ` via `coordVec`. -/
noncomputable def placementToFin20 : Placement ℝ ≃L[ℝ] (Fin 20 → ℝ) :=
  { toFun := fun P c => coordVec P (⟨c.1 / 2, by omega⟩, ⟨c.1 % 2, by omega⟩)
    invFun := fun w v => (w (colOf v 0), w (colOf v 1))
    map_add' := fun P Q => by
      ext c
      rcases (by omega : c.1 % 2 = 0 ∨ c.1 % 2 = 1) with hm | hm
      · have hc : (⟨c.1 % 2, by omega⟩ : Fin 2) = 0 := Fin.ext hm
        simp only [coordVec, hc, Pi.add_apply, Prod.fst_add]
      · have hc : (⟨c.1 % 2, by omega⟩ : Fin 2) = 1 := Fin.ext hm
        simp only [coordVec, hc, Pi.add_apply, Prod.snd_add]
    map_smul' := fun r P => by
      ext c
      rcases (by omega : c.1 % 2 = 0 ∨ c.1 % 2 = 1) with hm | hm
      · have hc : (⟨c.1 % 2, by omega⟩ : Fin 2) = 0 := Fin.ext hm
        simp only [coordVec, hc, Pi.smul_apply, Prod.smul_fst, smul_eq_mul, RingHom.id_apply]
      · have hc : (⟨c.1 % 2, by omega⟩ : Fin 2) = 1 := Fin.ext hm
        simp only [coordVec, hc, Pi.smul_apply, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    left_inv := fun P => by
      ext v
      · simp [coordVec, colOf]
      · have h1 : (2 * v.1 + 1) / 2 = v.1 := by omega
        have h2 : (⟨(2 * v.1 + 1) % 2, by omega⟩ : Fin 2) = 1 :=
          Fin.ext (show (2 * v.1 + 1) % 2 = 1 by omega)
        simp only [coordVec, colOf, Fin.val_one, h1, h2]
    right_inv := fun w => by
      ext c
      rcases (by omega : c.1 % 2 = 0 ∨ c.1 % 2 = 1) with hm | hm
      · have hc : (⟨c.1 % 2, by omega⟩ : Fin 2) = 0 := Fin.ext hm
        simp only [coordVec, hc]
        congr 1; exact Fin.ext (by simp [colOf]; omega)
      · have hc : (⟨c.1 % 2, by omega⟩ : Fin 2) = 1 := Fin.ext hm
        simp only [coordVec, hc]
        congr 1; exact Fin.ext (by simp [colOf]; omega)
    continuous_toFun := by
      refine continuous_pi fun c => ?_
      rcases (by omega : c.1 % 2 = 0 ∨ c.1 % 2 = 1) with hm | hm
      · have hc : (⟨c.1 % 2, by omega⟩ : Fin 2) = 0 := Fin.ext hm
        simp only [coordVec, hc]; fun_prop
      · have hc : (⟨c.1 % 2, by omega⟩ : Fin 2) = 1 := Fin.ext hm
        simp only [coordVec, hc]; fun_prop
    continuous_invFun := by
      refine continuous_pi fun v => Continuous.prodMk (continuous_apply _) (continuous_apply _) }

/-- Split `(Fin 19 → ℝ) × ℝ` into `Placement ℝ` by inserting the `i₀`-th coordinate. -/
noncomputable def splitCoordEquiv (i₀ : Fin 20) : ((Fin 19 → ℝ) × ℝ) ≃L[ℝ] Placement ℝ :=
  { toFun := fun xy => placementToFin20.symm (i₀.insertNth xy.2 xy.1)
    invFun := fun P => (fun j : Fin 19 => placementToFin20 P (i₀.succAbove j), placementToFin20 P i₀)
    map_add' := fun a b => by
      rw [← map_add]
      congr 1; ext c
      by_cases hc : c = i₀
      · subst hc; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hc; simp
    map_smul' := fun r a => by
      rw [← map_smul]
      congr 1; ext c
      by_cases hc : c = i₀
      · subst hc; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hc; simp
    left_inv := fun ⟨x, y⟩ => by
      apply Prod.ext
      · ext j; simp
      · simp
    right_inv := fun P => by
      apply placementToFin20.injective
      simp only [ContinuousLinearEquiv.apply_symm_apply]
      ext c
      by_cases hc : c = i₀
      · subst hc; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hc; simp
    continuous_toFun := by
      refine placementToFin20.symm.continuous.comp (continuous_pi fun c => ?_)
      by_cases hc : c = i₀
      · subst hc; simpa using continuous_snd
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hc
        simp only [Fin.insertNth_apply_succAbove]
        exact (continuous_apply j).comp continuous_fst
    continuous_invFun := Continuous.prodMk
      (continuous_pi fun j => (continuous_apply _).comp placementToFin20.continuous)
      ((continuous_apply _).comp placementToFin20.continuous) }

@[simp] private theorem splitCoordEquiv_symm_fst (i₀ : Fin 20) (P : Placement ℝ) :
    ((splitCoordEquiv i₀).symm P).1 = fun j : Fin 19 => placementToFin20 P (i₀.succAbove j) := rfl

@[simp] private theorem splitCoordEquiv_symm_snd (i₀ : Fin 20) (P : Placement ℝ) :
    ((splitCoordEquiv i₀).symm P).2 = placementToFin20 P i₀ := rfl

/-- Evaluation of any multivariate polynomial on `Placement ℝ` is real-analytic (`C^ω`, hence `C^∞`). -/
theorem contDiff_eval_mvPoly (p : MvPolynomial (Fin 10 × Fin 2) ℝ) :
    ContDiff ℝ ω (fun P : Placement ℝ => MvPolynomial.eval (coordVec P) p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simpa only [MvPolynomial.eval_C] using contDiff_const
  | add a b ha hb =>
    simpa only [map_add] using ha.add hb
  | mul_X a wc ha =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine ha.mul ?_
    rcases wc with ⟨v, c⟩
    match c with
    | 0 =>
      change ContDiff ℝ ω (fun P : Placement ℝ => (P v).1)
      fun_prop
    | 1 =>
      change ContDiff ℝ ω (fun P : Placement ℝ => (P v).2)
      fun_prop

/-- `evalF : Placement ℝ → ℝ` is real-analytic (`C^ω`, hence `C^∞`). -/
theorem contDiff_evalF : ContDiff ℝ ω (fun P : Placement ℝ => evalF P) := by
  have heq : (fun P : Placement ℝ => evalF P) =
      fun P => MvPolynomial.eval (coordVec P) (F_K ℝ) := by
    funext P
    simp only [evalF, F_K, MvPolynomial.aeval_def, MvPolynomial.eval_map]
    rfl
  rw [heq]
  exact contDiff_eval_mvPoly (F_K ℝ)

/-- General local 19-dimensional `C^ω` implicit-function graph chart around any smooth point
    `P` of `{evalF = 0}` (i.e. `evalF P = 0` and `fderiv ℝ evalF P ≠ 0`). -/
theorem smoothF_locally_graph_19 {P : Placement ℝ} (hF0 : evalF P = 0)
    (hsmooth : fderiv ℝ (fun Q : Placement ℝ => evalF Q) P ≠ 0) :
    ∃ (i₀ : Fin 20) (ψ : (Fin 19 → ℝ) → ℝ) (W : Set (Placement ℝ)) (r : ℝ),
      0 < r ∧ IsOpen W ∧ P ∈ W ∧
      fderiv ℝ (fun Q : Placement ℝ => evalF Q) P (placementToFin20.symm (Pi.single i₀ 1)) ≠ 0 ∧
      ContDiffAt ℝ ω ψ ((splitCoordEquiv i₀).symm P).1 ∧
      ContDiffOn ℝ ω ψ (Metric.ball ((splitCoordEquiv i₀).symm P).1 r) ∧
      ψ ((splitCoordEquiv i₀).symm P).1 = ((splitCoordEquiv i₀).symm P).2 ∧
      (∀ Q ∈ W, evalF Q = 0 ↔ ψ ((splitCoordEquiv i₀).symm Q).1 = ((splitCoordEquiv i₀).symm Q).2) ∧
      (∀ x ∈ Metric.ball ((splitCoordEquiv i₀).symm P).1 r,
        splitCoordEquiv i₀ (x, ψ x) ∈ W ∧ evalF (splitCoordEquiv i₀ (x, ψ x)) = 0) := by
  have hex_i0 : ∃ i₀ : Fin 20,
      fderiv ℝ (fun Q : Placement ℝ => evalF Q) P (placementToFin20.symm (Pi.single i₀ 1)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hsmooth
    ext δ
    rw [_root_.zero_apply]
    have hdecomp : δ = ∑ i : Fin 20, placementToFin20 δ i • placementToFin20.symm (Pi.single i 1) := by
      apply placementToFin20.injective
      rw [map_sum]
      ext j
      simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hdecomp, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, hall i, smul_zero]
  obtain ⟨i₀, hi₀⟩ := hex_i0
  let e := splitCoordEquiv i₀
  let u : (Fin 19 → ℝ) × ℝ := e.symm P
  let g : (Fin 19 → ℝ) × ℝ → ℝ := fun xy => evalF (e xy)
  have hcd : ContDiffAt ℝ ω g u :=
    (contDiff_evalF.contDiffAt).comp u (e.contDiff.contDiffAt)
  have hgu0 : g u = 0 := by
    simp only [g, u, ContinuousLinearEquiv.apply_symm_apply]; exact hF0
  have hderiv_g : HasFDerivAt g ((fderiv ℝ (fun Q : Placement ℝ => evalF Q) P).comp e.toContinuousLinearMap) u := by
    have h1 := (differentiable_evalF P).hasFDerivAt
    have h1' : HasFDerivAt (fun Q : Placement ℝ => evalF Q)
        (fderiv ℝ (fun Q : Placement ℝ => evalF Q) P) (e u) := by
      simpa [u] using h1
    exact h1'.comp u e.hasFDerivAt
  have hfg : fderiv ℝ g u = (fderiv ℝ (fun Q : Placement ℝ => evalF Q) P).comp e.toContinuousLinearMap :=
    hderiv_g.fderiv
  let L : ℝ →L[ℝ] ℝ := fderiv ℝ g u ∘L ContinuousLinearMap.inr ℝ (Fin 19 → ℝ) ℝ
  have hL1 : L 1 = fderiv ℝ (fun Q : Placement ℝ => evalF Q) P (placementToFin20.symm (Pi.single i₀ 1)) := by
    simp only [L, hfg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearEquiv.coe_coe, e]
    refine congrArg (fderiv ℝ (fun Q : Placement ℝ => evalF Q) P) ?_
    refine congrArg placementToFin20.symm ?_
    ext c
    by_cases hc : c = i₀
    · subst hc; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hc; simp
  have hL1_ne : L 1 ≠ 0 := hL1 ▸ hi₀
  have hL_inv : L.IsInvertible := by
    let eL : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun t => t * L 1
        invFun := fun t => t * (L 1)⁻¹
        map_add' := fun a b => add_mul a b (L 1)
        map_smul' := fun r a => by simp [mul_assoc]
        left_inv := fun t => by simp [mul_assoc, mul_inv_cancel₀ hL1_ne]
        right_inv := fun t => by simp [mul_assoc, inv_mul_cancel₀ hL1_ne]
        continuous_toFun := continuous_id.mul continuous_const
        continuous_invFun := continuous_id.mul continuous_const }
    refine ⟨eL, ?_⟩
    ext
    simp [eL]
  have hω_ne : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let ψ : (Fin 19 → ℝ) → ℝ := hcd.implicitFunction hω_ne hL_inv
  have hψ_self : ψ u.1 = u.2 := hcd.implicitFunction_apply_self hω_ne hL_inv
  have hψ_cd : ContDiffAt ℝ ω ψ u.1 := hcd.contDiffAt_implicitFunction hω_ne hL_inv
  have hev_iff := hcd.eventually_apply_eq_iff_implicitFunction hω_ne hL_inv
  have hev_app := hcd.eventually_apply_implicitFunction hω_ne hL_inv
  rw [hgu0] at hev_iff hev_app
  obtain ⟨U_nhd, hU_sub, hU_open, hu_in⟩ := mem_nhds_iff.1 hev_iff
  let W : Set (Placement ℝ) := e.symm ⁻¹' U_nhd
  have hW_isOpen : IsOpen W := hU_open.preimage e.symm.continuous
  have hPW : P ∈ W := hu_in
  have hψ_ev_cd : ∀ᶠ x in 𝓝 u.1, ContDiffAt ℝ ω ψ x := hψ_cd.eventually (by simp)
  have hcont_graph : ContinuousAt (fun x : Fin 19 → ℝ => e (x, ψ x)) u.1 :=
    e.continuous.continuousAt.comp (continuousAt_id.prodMk hψ_cd.continuousAt)
  have hgraph_mem : ∀ᶠ x in 𝓝 u.1, (e (x, ψ x) ∈ W ∧ g (x, ψ x) = 0) ∧ ContDiffAt ℝ ω ψ x := by
    have h1 : ∀ᶠ x in 𝓝 u.1, e (x, ψ x) ∈ W := by
      have hself : e (u.1, ψ u.1) = P := by rw [hψ_self]; exact e.apply_symm_apply P
      exact hcont_graph.eventually (by dsimp only; rw [hself]; exact hW_isOpen.mem_nhds hPW)
    exact (h1.and hev_app).and hψ_ev_cd
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.1 hgraph_mem
  refine ⟨i₀, ψ, W, r, hr_pos, hW_isOpen, hPW, hi₀, hψ_cd, ?_, hψ_self, ?_, ?_⟩
  · intro x hx
    exact (hr_sub (Metric.mem_ball.1 hx)).2.contDiffWithinAt
  · intro Q hQW
    have hiff := hU_sub hQW
    simpa [g, e] using hiff
  · intro x hx
    exact (hr_sub (Metric.mem_ball.1 hx)).1

/-- **Smooth 19-manifold structure on `U_locus` (Theorem 1.1(2))**:
    Every `P ∈ U_locus` has an open neighborhood `W` in `ℝ²⁰` and a real-analytic (`C^ω`) graph
    `ψ : ℝ¹⁹ → ℝ` on an open ball `V = B(u₁, r) ⊆ ℝ¹⁹` such that `W ∩ connectedComponentIn U_locus P`
    equals `W ∩ U_locus`, equals `W ∩ {evalF = 0}`, and is precisely the `C^ω` graph of `ψ` over `V`
    (showing every connected component / stratum in `U_locus` is an embedded 19-dimensional `C^ω`
    submanifold of `ℝ²⁰`). -/
theorem U_locus_locally_smooth_graph_19 {P : Placement ℝ} (hP : P ∈ U_locus) :
    ∃ (i₀ : Fin 20) (ψ : (Fin 19 → ℝ) → ℝ) (W : Set (Placement ℝ)) (r : ℝ),
      0 < r ∧ IsOpen W ∧ P ∈ W ∧
      ContDiffOn ℝ ω ψ (Metric.ball ((splitCoordEquiv i₀).symm P).1 r) ∧
      ψ ((splitCoordEquiv i₀).symm P).1 = ((splitCoordEquiv i₀).symm P).2 ∧
      (∀ Q ∈ W, Q ∈ U_locus ↔ evalF Q = 0) ∧
      (∀ Q ∈ W, evalF Q = 0 ↔ ψ ((splitCoordEquiv i₀).symm Q).1 = ((splitCoordEquiv i₀).symm Q).2) ∧
      W ∩ U_locus = (fun x => splitCoordEquiv i₀ (x, ψ x)) '' Metric.ball ((splitCoordEquiv i₀).symm P).1 r ∧
      W ∩ connectedComponentIn U_locus P =
        (fun x => splitCoordEquiv i₀ (x, ψ x)) '' Metric.ball ((splitCoordEquiv i₀).symm P).1 r := by
  obtain ⟨i₀, ψ, W₁, r₁, hr₁_pos, hW₁_open, hPW₁, _, hψ_cd, hψ_cd_on, hψ_self, hiff₁, hball₁⟩ :=
    smoothF_locally_graph_19 (U_locus_subset_zeroF hP) (lemma_5_3_smooth_on_U hP)
  obtain ⟨W_open, hW_open, hW_eq⟩ := isOpen_U_locus_in_F
  let W₀ : Set (Placement ℝ) := W_open ∩ W₁
  have hW₀_isOpen : IsOpen W₀ := hW_open.inter hW₁_open
  have hPW₀ : P ∈ W₀ := ⟨(by rw [hW_eq] at hP; exact hP.1), hPW₁⟩
  let e := splitCoordEquiv i₀
  let u := e.symm P
  have hcont_graph : ContinuousAt (fun x : Fin 19 → ℝ => e (x, ψ x)) u.1 :=
    e.continuous.continuousAt.comp (continuousAt_id.prodMk hψ_cd.continuousAt)
  have hev_W : ∀ᶠ x in 𝓝 u.1, e (x, ψ x) ∈ W₀ := by
    have hself : e (u.1, ψ u.1) = P := by rw [hψ_self]; exact e.apply_symm_apply P
    exact hcont_graph.eventually (by dsimp only; rw [hself]; exact hW₀_isOpen.mem_nhds hPW₀)
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.eventually_nhds_iff.1 hev_W
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hψ_cd_r : ContDiffOn ℝ ω ψ (Metric.ball u.1 r) :=
    hψ_cd_on.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hV_conn : IsConnected (Metric.ball u.1 r) :=
    (convex_ball u.1 r).isConnected (Metric.nonempty_ball.2 hr_pos)
  have hgraph_cont : ContinuousOn (fun x : Fin 19 → ℝ => e (x, ψ x)) (Metric.ball u.1 r) :=
    e.continuous.continuousOn.comp
      (continuousOn_id.prodMk hψ_cd_r.continuousOn)
      (Set.mapsTo_univ _ _)
  have himg_conn : IsConnected ((fun x => e (x, ψ x)) '' Metric.ball u.1 r) :=
    hV_conn.image _ hgraph_cont
  have hP_in_img : P ∈ (fun x => e (x, ψ x)) '' Metric.ball u.1 r :=
    ⟨u.1, Metric.mem_ball_self hr_pos, by dsimp only; rw [hψ_self]; exact e.apply_symm_apply P⟩
  have himg_sub_W₀ : (fun x => e (x, ψ x)) '' Metric.ball u.1 r ⊆ W₀ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hr₂_sub (lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_right _ _))
  have himg_sub_U : (fun x => e (x, ψ x)) '' Metric.ball u.1 r ⊆ U_locus := by
    rintro _ ⟨x, hx, rfl⟩
    have hx₁ : x ∈ Metric.ball u.1 r₁ := Metric.ball_subset_ball (min_le_left _ _) hx
    have hx₂ : dist x u.1 < r₂ := lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_right _ _)
    rw [hW_eq]
    exact ⟨(hr₂_sub hx₂).1, (hball₁ x hx₁).2⟩
  have himg_sub_cc : (fun x => e (x, ψ x)) '' Metric.ball u.1 r ⊆ connectedComponentIn U_locus P :=
    himg_conn.isPreconnected.subset_connectedComponentIn hP_in_img himg_sub_U
  let W : Set (Placement ℝ) := W₀ ∩ e.symm ⁻¹' (Metric.ball u.1 r ×ˢ Set.univ)
  have hW_isOpen : IsOpen W :=
    hW₀_isOpen.inter ((Metric.isOpen_ball.prod isOpen_univ).preimage e.symm.continuous)
  have hPW : P ∈ W := ⟨hPW₀, ⟨Metric.mem_ball_self hr_pos, trivial⟩⟩
  have hWU_eq : W ∩ U_locus = (fun x => e (x, ψ x)) '' Metric.ball u.1 r := by
    ext Q
    constructor
    · rintro ⟨⟨hQW₀, hQball, _⟩, hQU⟩
      have hQF0 : evalF Q = 0 := U_locus_subset_zeroF hQU
      have hψQ : ψ (e.symm Q).1 = (e.symm Q).2 := (hiff₁ Q hQW₀.2).1 hQF0
      refine ⟨(e.symm Q).1, hQball, ?_⟩
      change e ((e.symm Q).1, ψ (e.symm Q).1) = Q
      rw [hψQ, Prod.mk.eta, e.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨himg_sub_W₀ ⟨x, hx, rfl⟩, ?_, trivial⟩, himg_sub_U ⟨x, hx, rfl⟩⟩
      simpa [e] using hx
  have hWcc_eq : W ∩ connectedComponentIn U_locus P = (fun x => e (x, ψ x)) '' Metric.ball u.1 r := by
    apply Set.Subset.antisymm
    · rw [← hWU_eq]
      exact Set.inter_subset_inter_right W (connectedComponentIn_subset U_locus P)
    · rintro Q hQ
      have hQW : Q ∈ W := (hWU_eq.symm ▸ hQ).1
      exact ⟨hQW, himg_sub_cc hQ⟩
  refine ⟨i₀, ψ, W, r, hr_pos, hW_isOpen, hPW, hψ_cd_r, hψ_self, ?_, ?_, hWU_eq, hWcc_eq⟩
  · intro Q hQW
    rw [hW_eq]
    exact ⟨fun h => h.2, fun h => ⟨hQW.1.1, h⟩⟩
  · intro Q hQW
    exact hiff₁ Q hQW.1.2

/-! ## Section 3: Codimension `≥ 2` Outside `U_locus` & Codimension-1 Strata Classification -/

/-- A nonzero multivariate polynomial over `ℝ` cannot vanish on any nonempty open ball. -/
theorem mvPoly_eq_zero_of_eval_zero_on_ball :
    ∀ {n : ℕ} (R : MvPolynomial (Fin n) ℝ) (x₀ : Fin n → ℝ) (r : ℝ), 0 < r →
      (∀ x ∈ Metric.ball x₀ r, MvPolynomial.eval x R = 0) → R = 0
  | 0, R, x₀, r, hr, hvan => by
    have heq : ∀ Q : MvPolynomial (Fin 0) ℝ, Q = MvPolynomial.C (MvPolynomial.eval x₀ Q) := fun Q => by
      induction Q using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]
      | mul_X a i _ => exact i.elim0
    rw [heq R, hvan x₀ (Metric.mem_ball_self hr), map_zero]
  | n + 1, R, x₀, r, hr, hvan => by
    let p : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n R
    have hp0 : p = 0 := by
      apply Polynomial.ext; intro k
      simp only [Polynomial.coeff_zero]
      apply mvPoly_eq_zero_of_eval_zero_on_ball (p.coeff k) (fun i => x₀ i.succ) r hr
      intro x' hx'
      let q : Polynomial ℝ := p.map (MvPolynomial.eval x')
      have hq_roots : ∀ t ∈ Set.Ioo (x₀ 0 - r) (x₀ 0 + r), q.eval t = 0 := by
        intro t ht
        let x : Fin (n + 1) → ℝ := Fin.cons t x'
        have hx_ball : x ∈ Metric.ball x₀ r := by
          rw [Metric.mem_ball, dist_pi_lt_iff hr]
          intro i
          refine Fin.cases ?_ ?_ i
          · simp only [x, Fin.cons_zero, Real.dist_eq, abs_lt]
            constructor <;> linarith [ht.1, ht.2]
          · intro j
            have hj := (dist_pi_lt_iff hr).1 (Metric.mem_ball.1 hx') j
            simpa [x] using hj
        have heval_eq : q.eval t = MvPolynomial.eval x R := by
          have h := MvPolynomial.eval_eq_eval_mv_eval' x' t R
          simpa [q, p, x] using h.symm
        rw [heval_eq]
        exact hvan x hx_ball
      have hq0 : q = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot q
        have hinf : (Set.Ioo (x₀ 0 - r) (x₀ 0 + r)).Infinite :=
          Set.Ioo_infinite (by linarith)
        exact hinf.mono fun t ht => hq_roots t ht
      have hck := congrArg (fun f : Polynomial ℝ => f.coeff k) hq0
      simpa [q, Polynomial.coeff_map] using hck
    exact (MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [p] using hp0)

/-- Clear denominators of any polynomial over `FractionRing A` for an integral domain `A`. -/
private theorem exists_clear_denom {A : Type*} [CommRing A] [IsDomain A]
    (p : Polynomial (FractionRing A)) :
    ∃ c : A, c ≠ 0 ∧ ∃ pA : Polynomial A,
      pA.map (algebraMap A (FractionRing A)) = Polynomial.C (algebraMap A (FractionRing A) c) * p := by
  let f := algebraMap A (FractionRing A)
  have hcoeff : ∀ k : ℕ, ∃ (num den : A), den ≠ 0 ∧ f den * p.coeff k = f num := fun k => by
    obtain ⟨⟨num, ⟨den, hden⟩⟩, hEq⟩ := IsLocalization.surj (nonZeroDivisors A) (p.coeff k)
    have hden0 : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hden
    refine ⟨num, den, hden0, ?_⟩
    simpa [f, mul_comm] using hEq
  choose num den hden0 hEq using hcoeff
  let S := p.support
  let c : A := ∏ k ∈ S, den k
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hden0 k
  let pA : Polynomial A := ∑ k ∈ S, Polynomial.monomial k (num k * ∏ j ∈ S.erase k, den j)
  refine ⟨c, hc0, pA, ?_⟩
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  by_cases hk : k ∈ S
  · have hpA_k : pA.coeff k = num k * ∏ j ∈ S.erase k, den j := by
      dsimp only [pA]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
      · intro h; exact absurd hk h
    rw [hpA_k, map_mul, map_prod]
    have hc_split : c = den k * ∏ j ∈ S.erase k, den j := (Finset.mul_prod_erase S den hk).symm
    rw [hc_split, map_mul, map_prod]
    have h1 := hEq k
    calc f (num k) * ∏ j ∈ S.erase k, f (den j)
        = (f (den k) * p.coeff k) * ∏ j ∈ S.erase k, f (den j) := by rw [← h1]
      _ = f (den k) * (∏ j ∈ S.erase k, f (den j)) * p.coeff k := by ring
  · have hpA_k : pA.coeff k = 0 := by
      dsimp only [pA]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      simp [Polynomial.coeff_monomial, hjk]
    have hpk0 : p.coeff k = 0 := Polynomial.notMem_support_iff.1 hk
    rw [hpA_k, hpk0, map_zero, mul_zero]

/-- **Bézout elimination over a UFD `A`**: if `f ∈ A[X]` is irreducible of positive degree
    and does not divide `g ∈ A[X]`, there exist `R ∈ A \ {0}` and `U, V ∈ A[X]` with
    `U * f + V * g = C R`. -/
private theorem bezout_elim_of_irreducible {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {f g : Polynomial A}
    (hf_irr : Irreducible f) (hf_deg : 0 < f.natDegree) (hndvd : ¬ f ∣ g) :
    ∃ (R : A) (U V : Polynomial A), R ≠ 0 ∧ U * f + V * g = Polynomial.C R := by
  classical
  let K := FractionRing A
  let ι := algebraMap A K
  have hι_inj : Function.Injective ι := IsFractionRing.injective A K
  let fK : Polynomial K := f.map ι
  let gK : Polynomial K := g.map ι
  have hfK_ne : fK ≠ 0 := fun h => hf_irr.ne_zero (Polynomial.map_injective ι hι_inj (by simpa [fK] using h))
  let dK : Polynomial K := EuclideanDomain.gcd fK gK
  have hdK_ne : dK ≠ 0 := fun h => hfK_ne (by
    have hdv : dK ∣ fK := EuclideanDomain.gcd_dvd_left fK gK
    rw [h, zero_dvd_iff] at hdv; exact hdv)
  -- `dK` must have degree 0 (otherwise clearing denominators contradicts irreducibility of `f` and `¬ f ∣ g`)
  have hdK_deg0 : dK.natDegree = 0 := by
    by_contra hpos
    have hdK_pos : 0 < dK.natDegree := Nat.pos_of_ne_zero hpos
    obtain ⟨q1, hq1⟩ := EuclideanDomain.gcd_dvd_left fK gK
    obtain ⟨q2, hq2⟩ := EuclideanDomain.gcd_dvd_right fK gK
    obtain ⟨cD, hcD0, DA, hDA⟩ := exists_clear_denom dK
    obtain ⟨c1, hc10, Q1, hQ1⟩ := exists_clear_denom q1
    obtain ⟨c2, hc20, Q2, hQ2⟩ := exists_clear_denom q2
    have hDA_deg : DA.natDegree = dK.natDegree := by
      have h1 : (DA.map ι).natDegree = DA.natDegree := Polynomial.natDegree_map_eq_of_injective hι_inj _
      rw [← h1, hDA, Polynomial.natDegree_C_mul (by intro h; exact hcD0 (hι_inj (by simpa using h)))]
    have hmul1 : Polynomial.C (cD * c1) * f = DA * Q1 := by
      apply Polynomial.map_injective ι hι_inj
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_mul, hDA, hQ1]
      change Polynomial.C (ι cD * ι c1) * fK = Polynomial.C (ι cD) * dK * (Polynomial.C (ι c1) * q1)
      rw [hq1, Polynomial.C_mul]
      dsimp only [dK]
      ring
    have hmul2 : Polynomial.C (cD * c2) * g = DA * Q2 := by
      apply Polynomial.map_injective ι hι_inj
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_mul, hDA, hQ2]
      change Polynomial.C (ι cD * ι c2) * gK = Polynomial.C (ι cD) * dK * (Polynomial.C (ι c2) * q2)
      rw [hq2, Polynomial.C_mul]
      dsimp only [dK]
      ring
    have hf_prime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.1 hf_irr
    have hf_dvd_DQ1 : f ∣ DA * Q1 := ⟨Polynomial.C (cD * c1), by rw [← hmul1]; ring⟩
    have hf_dvd_DA : f ∣ DA := by
      rcases hf_prime.dvd_or_dvd hf_dvd_DQ1 with hD | hQ
      · exact hD
      · rcases hQ with ⟨Q1', rfl⟩
        have hcancel : Polynomial.C (cD * c1) = DA * Q1' :=
          mul_right_cancel₀ hf_irr.ne_zero (by rw [hmul1]; ring)
        have hC_ne : Polynomial.C (cD * c1) ≠ 0 := Polynomial.C_ne_zero.2 (mul_ne_zero hcD0 hc10)
        have hDA_ne : DA ≠ 0 := fun h => hC_ne (by rw [hcancel, h, zero_mul])
        have hQ1'_ne : Q1' ≠ 0 := fun h => hC_ne (by rw [hcancel, h, mul_zero])
        have hdeg_eq : (Polynomial.C (cD * c1)).natDegree = DA.natDegree + Q1'.natDegree := by
          rw [hcancel, Polynomial.natDegree_mul hDA_ne hQ1'_ne]
        rw [Polynomial.natDegree_C] at hdeg_eq
        omega
    have hf_dvd_Cg : f ∣ Polynomial.C (cD * c2) * g := by
      rw [hmul2]; exact dvd_mul_of_dvd_left hf_dvd_DA Q2
    rcases hf_prime.dvd_or_dvd hf_dvd_Cg with hC | hg
    · rcases hC with ⟨H, hH⟩
      have hC_ne : Polynomial.C (cD * c2) ≠ 0 := Polynomial.C_ne_zero.2 (mul_ne_zero hcD0 hc20)
      have hH_ne : H ≠ 0 := fun h => hC_ne (by rw [hH, h, mul_zero])
      have hdeg_eq : (Polynomial.C (cD * c2)).natDegree = f.natDegree + H.natDegree := by
        rw [hH, Polynomial.natDegree_mul hf_irr.ne_zero hH_ne]
      rw [Polynomial.natDegree_C] at hdeg_eq
      omega
    · exact hndvd hg
  -- Since `dK` is a nonzero constant, rescale Bézout's identity and clear denominators
  have hdK_eq : dK = Polynomial.C (dK.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdK_deg0
  have hd0_ne : dK.coeff 0 ≠ 0 := fun h => hdK_ne (by rw [hdK_eq, h, map_zero])
  have hbez := EuclideanDomain.gcd_eq_gcd_ab fK gK
  change dK = fK * EuclideanDomain.gcdA fK gK + gK * EuclideanDomain.gcdB fK gK at hbez
  let uK : Polynomial K := Polynomial.C (dK.coeff 0)⁻¹ * EuclideanDomain.gcdA fK gK
  let vK : Polynomial K := Polynomial.C (dK.coeff 0)⁻¹ * EuclideanDomain.gcdB fK gK
  have hbez1 : uK * fK + vK * gK = 1 := by
    have hmul : Polynomial.C (dK.coeff 0)⁻¹ * dK = 1 := by
      conv_lhs => rhs; rw [hdK_eq]
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hd0_ne, map_one]
    calc uK * fK + vK * gK
        = Polynomial.C (dK.coeff 0)⁻¹ * (fK * EuclideanDomain.gcdA fK gK + gK * EuclideanDomain.gcdB fK gK) := by
          dsimp only [uK, vK]; ring
      _ = Polynomial.C (dK.coeff 0)⁻¹ * dK := by rw [← hbez]
      _ = 1 := hmul
  obtain ⟨cu, hcu0, UA, hUA⟩ := exists_clear_denom uK
  obtain ⟨cv, hcv0, VA, hVA⟩ := exists_clear_denom vK
  refine ⟨cu * cv, Polynomial.C cv * UA, Polynomial.C cu * VA, mul_ne_zero hcu0 hcv0, ?_⟩
  apply Polynomial.map_injective ι hι_inj
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, map_mul, hUA, hVA]
  change Polynomial.C (ι cv) * (Polynomial.C (ι cu) * uK) * fK +
    Polynomial.C (ι cu) * (Polynomial.C (ι cv) * vK) * gK = Polynomial.C (ι cu * ι cv)
  calc Polynomial.C (ι cv) * (Polynomial.C (ι cu) * uK) * fK +
      Polynomial.C (ι cu) * (Polynomial.C (ι cv) * vK) * gK
      = Polynomial.C (ι cu * ι cv) * (uK * fK + vK * gK) := by rw [Polynomial.C_mul]; ring
    _ = Polynomial.C (ι cu * ι cv) := by rw [hbez1, mul_one]

/-- Polynomial over `ℝ` giving `cofactorStress P e`. -/
noncomputable def cofactorPoly (e : E) : MvPolynomial (Fin 10 × Fin 2) ℝ :=
  MvPolynomial.C ((-1 : ℝ) ^ e.1) *
    (Matrix.of (cofactorSub (fun v => (MvPolynomial.X (v, 0), MvPolynomial.X (v, 1))) e)).det

theorem eval_cofactorPoly (P : Placement ℝ) (e : E) :
    MvPolynomial.eval (coordVec P) (cofactorPoly e) = cofactorStress P e := by
  simp only [cofactorPoly, cofactorStress, map_mul, MvPolynomial.eval_C]
  congr 1
  rw [RingHom.map_det]
  congr 1; ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, cofactorSub, rigidityEntry]
  split_ifs <;> simp [map_sub, MvPolynomial.eval_X, coordVec]

/-- If `rank R_{-e}(P) < 16`, then `cofactorStress P e = 0`. -/
theorem cofactorStress_eq_zero_of_rank_del_lt_16 {P : Placement ℝ} {e : E}
    (hlt : (rigidityMatrixDel P e).rank < 16) :
    cofactorStress P e = 0 := by
  by_contra hne
  have hdet_ne : (Matrix.of (cofactorSub P e)).det ≠ 0 := by
    intro h0; exact hne (by simp [cofactorStress, h0])
  have hker_bot : LinearMap.ker (Matrix.mulVecLin (rigidityMatrixDel P e)ᵀ) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    let M16 : Matrix (Fin 16) (Fin 16) ℝ := Matrix.of (cofactorSub P e)
    have hM16T : M16ᵀ *ᵥ v = 0 := by
      ext c
      have := congrFun hv (jColFn c)
      simpa [M16, cofactorSub, rigidityMatrixDel, rigidityMatrix, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply] using this
    have hdetT : M16ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    exact Matrix.eq_zero_of_mulVec_eq_zero hdetT hM16T
  have hrn := finrank_ker_del_add_rank P e
  rw [hker_bot, finrank_bot, zero_add] at hrn
  omega

/-- Because `P(20)` satisfies `F = 0` with `cofactorStress (P_family 20) e ≠ 0`, `F_K ℝ` does not
    divide `cofactorPoly e`. -/
theorem not_F_K_dvd_cofactorPoly (e : E) : ¬ (F_K ℝ ∣ cofactorPoly e) := by
  rintro ⟨q, hq⟩
  have h1 := congrArg (MvPolynomial.eval (coordVec (P_family 20))) hq
  rw [eval_cofactorPoly, map_mul] at h1
  have hF0 : MvPolynomial.eval (coordVec (P_family 20)) (F_K ℝ) = 0 := by
    have := evalF_P_family denom_20_ne_zero
    simpa [evalF, F_K, MvPolynomial.aeval_def, MvPolynomial.eval_map] using this
  rw [hF0, zero_mul] at h1
  exact P20_cofactor_ne_zero e h1

/-- Equivalence `(Fin 10 × Fin 2) ≃ Option (Fin 19)` isolating coordinate `i₀ : Fin 20`. -/
private def coordOptionEquiv (i₀ : Fin 20) : (Fin 10 × Fin 2) ≃ Option (Fin 19) :=
  { toFun := fun wc =>
      let c : Fin 20 := colOf wc.1 wc.2
      if c = i₀ then none
      else if hlt : c.1 < i₀.1 then some ⟨c.1, by omega⟩
      else some ⟨c.1 - 1, by omega⟩
    invFun := fun o =>
      let c : Fin 20 := match o with
        | none => i₀
        | some j => i₀.succAbove j
      (⟨c.1 / 2, by omega⟩, ⟨c.1 % 2, by omega⟩)
    left_inv := fun ⟨v, k⟩ => by
      dsimp only
      split_ifs with h hlt
      · exact Prod.ext (Fin.ext (by dsimp only; rw [← h]; simp [colOf]; omega))
          (Fin.ext (by dsimp only; rw [← h]; simp [colOf]; omega))
      · have hsp : i₀.succAbove ⟨(colOf v k).1, by omega⟩ = colOf v k := by
          apply Fin.ext
          simp only [Fin.succAbove, Fin.castSucc_mk, Fin.lt_def]
          split_ifs with hs
          · rfl
          · omega
        exact Prod.ext (Fin.ext (by dsimp only; rw [hsp]; simp [colOf]; omega))
          (Fin.ext (by dsimp only; rw [hsp]; simp [colOf]; omega))
      · have hne : (colOf v k).1 ≠ i₀.1 := fun heq => h (Fin.ext heq)
        have hsp : i₀.succAbove ⟨(colOf v k).1 - 1, by omega⟩ = colOf v k := by
          apply Fin.ext
          simp only [Fin.succAbove, Fin.castSucc_mk, Fin.lt_def]
          split_ifs with hs
          · omega
          · simp only [Fin.val_succ]; omega
        exact Prod.ext (Fin.ext (by dsimp only; rw [hsp]; simp [colOf]; omega))
          (Fin.ext (by dsimp only; rw [hsp]; simp [colOf]; omega))
    right_inv := fun o => by
      rcases o with _ | j
      · dsimp only
        have hcol : colOf ⟨i₀.1 / 2, by omega⟩ ⟨i₀.1 % 2, by omega⟩ = i₀ :=
          Fin.ext (by simp [colOf]; omega)
        simp [hcol]
      · dsimp only
        have hcol : colOf ⟨(i₀.succAbove j).1 / 2, by omega⟩ ⟨(i₀.succAbove j).1 % 2, by omega⟩ =
            i₀.succAbove j := Fin.ext (by simp [colOf]; omega)
        have hne : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
        simp only [hcol, hne, ↓reduceIte]
        by_cases hlt : (i₀.succAbove j).1 < i₀.1
        · simp only [hlt, ↓reduceDIte]
          congr 1; apply Fin.ext
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc] at hlt ⊢
          split_ifs at hlt ⊢
          · rfl
          · simp only [Fin.val_succ] at hlt; omega
        · simp only [hlt, ↓reduceDIte]
          congr 1; apply Fin.ext
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc] at hlt ⊢
          split_ifs at hlt ⊢ with hs
          · simp only [Fin.val_castSucc] at hlt; omega
          · simp only [Fin.val_succ]; omega }

/-- **Codimension `≥ 2` algebraic elimination outside `U_locus`**:
    For any coordinate `i₀ : Fin 20` along which `F` has a nonzero partial derivative somewhere,
    there exists a nonzero 19-variable polynomial `R : MvPolynomial (Fin 19) ℝ` vanishing on the
    projection of `{evalF = 0} \ U_locus` (so `{evalF = 0} \ U_locus` projects into a proper
    hypersurface of `ℝ^19`, real dimension `≤ 18`, codimension `≥ 2`). -/
theorem exists_elim_poly_of_bad_locus {i₀ : Fin 20}
    (hvar : ∃ P : Placement ℝ,
      fderiv ℝ (fun Q : Placement ℝ => evalF Q) P (placementToFin20.symm (Pi.single i₀ 1)) ≠ 0) :
    ∃ R : MvPolynomial (Fin 19) ℝ, R ≠ 0 ∧
      ∀ Q : Placement ℝ, evalF Q = 0 → Q ∉ U_locus →
        MvPolynomial.eval ((splitCoordEquiv i₀).symm Q).1 R = 0 := by
  let Φ : MvPolynomial (Fin 10 × Fin 2) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin 19) ℝ) :=
    (MvPolynomial.renameEquiv ℝ (coordOptionEquiv i₀)).trans (MvPolynomial.optionEquivLeft ℝ (Fin 19))
  have hΦ_eval : ∀ (Q : Placement ℝ) (p : MvPolynomial (Fin 10 × Fin 2) ℝ),
      (Polynomial.map (MvPolynomial.eval ((splitCoordEquiv i₀).symm Q).1) (Φ p)).eval
        ((splitCoordEquiv i₀).symm Q).2 = MvPolynomial.eval (coordVec Q) p := by
    intro Q p
    let s : Fin 19 → ℝ := ((splitCoordEquiv i₀).symm Q).1
    let y : ℝ := ((splitCoordEquiv i₀).symm Q).2
    have h1 := MvPolynomial.optionEquivLeft_elim_eval (R := ℝ) (S₁ := Fin 19) s y
      (MvPolynomial.rename (coordOptionEquiv i₀) p)
    have heq_f : (fun wc : Fin 10 × Fin 2 => Option.elim' y s (coordOptionEquiv i₀ wc)) = coordVec Q := by
      funext ⟨v, k⟩
      have hopt : Option.elim' y s (coordOptionEquiv i₀ (v, k)) =
          placementToFin20 Q (Option.elim' i₀ i₀.succAbove (coordOptionEquiv i₀ (v, k))) := by
        cases coordOptionEquiv i₀ (v, k) <;> simp [y, s]
      rw [hopt]
      have hcol_inv : ∀ o : Option (Fin 19),
          colOf ((coordOptionEquiv i₀).symm o).1 ((coordOptionEquiv i₀).symm o).2 =
            Option.elim' i₀ i₀.succAbove o := fun o => by
        cases o <;> apply Fin.ext <;> simp [coordOptionEquiv, colOf] <;> omega
      have hcol : Option.elim' i₀ i₀.succAbove (coordOptionEquiv i₀ (v, k)) = colOf v k := by
        rw [← hcol_inv, Equiv.symm_apply_apply]
      rw [hcol]
      change coordVec Q (⟨(colOf v k).1 / 2, by omega⟩, ⟨(colOf v k).1 % 2, by omega⟩) = coordVec Q (v, k)
      have hvc : (⟨(colOf v k).1 / 2, by omega⟩, ⟨(colOf v k).1 % 2, by omega⟩) = (v, k) :=
        Prod.ext (Fin.ext (by simp [colOf]; omega)) (Fin.ext (by simp [colOf]; omega))
      rw [hvc]
    have h2 : MvPolynomial.eval (fun x => x.elim y s) (MvPolynomial.rename (coordOptionEquiv i₀) p) =
        MvPolynomial.eval (coordVec Q) p := by
      have heq_opt : (fun x : Option (Fin 19) => x.elim y s) = Option.elim' y s :=
        funext fun o => by cases o <;> rfl
      rw [heq_opt, MvPolynomial.eval_rename]
      exact congrArg (fun fn => MvPolynomial.eval fn p) heq_f
    simpa [Φ, Polynomial.eval_map, s, y] using h1.symm.trans h2
  let f := Φ (F_K ℝ)
  have hf_irr : Irreducible f := by
    have := F_ℝ_irreducible
    exact (MulEquiv.irreducible_iff Φ.toMulEquiv).2 this
  -- Show `0 < f.natDegree`: otherwise `evalF (P + t • e_{i₀})` is constant in `t`, contradicting `hvar`
  have hf_deg : 0 < f.natDegree := by
    by_contra h0
    have hdeg0 : f.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    rcases hvar with ⟨P, hP_ne⟩
    let δ : Placement ℝ := placementToFin20.symm (Pi.single i₀ 1)
    have hconst : ∀ t : ℝ, evalF (P + t • δ) = evalF P := fun t => by
      have h1 : ∀ Q : Placement ℝ, evalF Q = MvPolynomial.eval (coordVec Q) (F_K ℝ) := fun Q => by
        simp only [evalF, F_K, MvPolynomial.aeval_def, MvPolynomial.eval_map]; rfl
      rw [h1, h1, ← hΦ_eval (P + t • δ) (F_K ℝ), ← hΦ_eval P (F_K ℝ)]
      have hsame_s : ((splitCoordEquiv i₀).symm (P + t • δ)).1 = ((splitCoordEquiv i₀).symm P).1 := by
        ext j
        rw [splitCoordEquiv_symm_fst, splitCoordEquiv_symm_fst]
        simp only [map_add, map_smul, δ, ContinuousLinearEquiv.apply_symm_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Fin.succAbove_ne i₀ j), mul_zero, add_zero]
      rw [hsame_s]
      have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      change (Polynomial.map _ f).eval _ = (Polynomial.map _ f).eval _
      rw [hfC, Polynomial.map_C, Polynomial.eval_C, Polynomial.eval_C]
    have hderiv0 : HasDerivAt (fun t : ℝ => evalF (P + t • δ)) 0 (0 : ℝ) := by
      simpa only [hconst] using hasDerivAt_const (0 : ℝ) (evalF P)
    have hγ : HasDerivAt (fun t : ℝ => P + t • δ) δ (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add P
    have hderiv1 : HasDerivAt (fun t : ℝ => evalF (P + t • δ))
        (fderiv ℝ (fun Q : Placement ℝ => evalF Q) P δ) (0 : ℝ) := by
      have hcomp := (differentiable_evalF P).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
      simpa only [Function.comp_def] using hcomp
    exact hP_ne (hderiv1.unique hderiv0)
  -- For each edge `e`, eliminate variable `i₀` between `f = Φ (F_K ℝ)` and `g_e = Φ (cofactorPoly e)`
  have hper_e : ∀ e : E, ∃ R_e : MvPolynomial (Fin 19) ℝ, R_e ≠ 0 ∧
      ∀ Q : Placement ℝ, evalF Q = 0 → (rigidityMatrixDel Q e).rank < 16 →
        MvPolynomial.eval ((splitCoordEquiv i₀).symm Q).1 R_e = 0 := by
    intro e
    let g := Φ (cofactorPoly e)
    have hndvd : ¬ f ∣ g := by
      rintro ⟨q, hq⟩
      apply not_F_K_dvd_cofactorPoly e
      refine ⟨Φ.symm q, ?_⟩
      apply Φ.injective
      rw [map_mul, AlgEquiv.apply_symm_apply]
      exact hq
    obtain ⟨R_e, U, V, hRe0, hbez⟩ := bezout_elim_of_irreducible hf_irr hf_deg hndvd
    refine ⟨R_e, hRe0, fun Q hFQ hrank => ?_⟩
    have hcof0 : cofactorStress Q e = 0 := cofactorStress_eq_zero_of_rank_del_lt_16 hrank
    let s := ((splitCoordEquiv i₀).symm Q).1
    let y := ((splitCoordEquiv i₀).symm Q).2
    have h1 := congrArg (fun p : Polynomial (MvPolynomial (Fin 19) ℝ) =>
      (p.map (MvPolynomial.eval s)).eval y) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C] at h1
    have hfQ : (f.map (MvPolynomial.eval s)).eval y = 0 := by
      rw [hΦ_eval Q (F_K ℝ)]
      simpa [evalF, F_K, MvPolynomial.aeval_def, MvPolynomial.eval_map] using hFQ
    have hgQ : (g.map (MvPolynomial.eval s)).eval y = 0 := by
      rw [hΦ_eval Q (cofactorPoly e), eval_cofactorPoly]
      exact hcof0
    rw [hfQ, hgQ, mul_zero, mul_zero, add_zero] at h1
    exact h1.symm
  choose Re hRe0 hRe_van using hper_e
  refine ⟨∏ e : E, Re e, Finset.prod_ne_zero_iff.2 fun e _ => hRe0 e, fun Q hFQ hnotU => ?_⟩
  -- Since `evalF Q = 0` and `Q ∉ U_locus`, some `e : E` has `rank R_{-e}(Q) < 16`
  have hex_e : ∃ e : E, (rigidityMatrixDel Q e).rank < 16 := by
    by_contra hall
    push Not at hall
    apply hnotU
    have hdel16 : ∀ e : E, (rigidityMatrixDel Q e).rank = 16 := fun e =>
      le_antisymm (by simpa using Matrix.rank_le_card_height (rigidityMatrixDel Q e)) (hall e)
    rw [U_locus_eq_gramAdj]
    exact ⟨(det_gramMatrix_eq_zero_iff Q).2 hFQ, fun e => (gramAdj_diag_pos_iff Q e).2 (hdel16 e)⟩
  obtain ⟨e, he⟩ := hex_e
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ e) (hRe_van e Q hFQ he)

/-- Swapping `(x, y) ↦ (y, x)` at all 10 vertices preserves `evalF` (since `det !![0,1,0; 1,0,0; 0,0,1] = -1`
    and `(-1)^8 = 1` in `Fh_gl3_covariance`). -/
theorem evalF_swapXY (P : Placement ℝ) :
    evalF (fun v => ((P v).2, (P v).1)) = evalF P := by
  let T : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
  have hTdet : T.det = -1 := by simp [T, Matrix.det_fin_three]
  have hTmul : ∀ v : V, T *ᵥ ![(P v).1, (P v).2, 1] = ![(P v).2, (P v).1, 1] := by
    intro v; ext i; fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hcov := Fh_gl3_covariance T (fun v => ![(P v).1, (P v).2, 1])
  simp_rw [hTmul] at hcov
  rw [evalFh_lift_one (fun v => ((P v).2, (P v).1)), evalFh_lift_one P, hTdet] at hcov
  rw [hcov]; norm_num

/-- `evalF` varies along EVERY one of the 20 coordinates `i₀ : Fin 20`. -/
theorem exists_fderiv_evalF_ne_zero (i₀ : Fin 20) :
    ∃ P : Placement ℝ,
      fderiv ℝ (fun Q : Placement ℝ => evalF Q) P (placementToFin20.symm (Pi.single i₀ 1)) ≠ 0 := by
  by_contra hall
  push Not at hall
  let δ : Placement ℝ := placementToFin20.symm (Pi.single i₀ 1)
  have hconst_δ : ∀ (P : Placement ℝ) (t : ℝ), evalF (P + t • δ) = evalF P := by
    intro P t
    let γ : ℝ → ℝ := fun s => evalF (P + s • δ)
    have hhas : ∀ s : ℝ, HasDerivAt γ (fderiv ℝ (fun Q : Placement ℝ => evalF Q) (P + s • δ) δ) s := fun s => by
      have h1 := (differentiable_evalF (P + s • δ)).hasFDerivAt.comp_hasDerivAt s
        (((hasDerivAt_id' s).smul_const δ).const_add P)
      simpa [γ, Function.comp_def] using h1
    have hdiff : Differentiable ℝ γ := fun s => (hhas s).differentiableAt
    have hderiv0 : ∀ s : ℝ, deriv γ s = 0 := fun s => by
      rw [(hhas s).deriv, hall (P + s • δ)]
    have h := is_const_of_deriv_eq_zero hdiff hderiv0 t 0
    simpa [γ] using h
  let v : V := ⟨i₀.1 / 2, by omega⟩
  let c₀ : Fin 2 := ⟨i₀.1 % 2, by omega⟩
  have hi₀_eq : i₀ = colOf v c₀ := by ext; simp [colOf, v, c₀]; omega
  have hδ_val : ∀ w : V, δ w = if w = v then (if c₀ = 0 then (1, 0) else (0, 1)) else (0, 0) := by
    intro w
    change ((Pi.single i₀ (1 : ℝ) : Fin 20 → ℝ) (colOf w 0),
            (Pi.single i₀ (1 : ℝ) : Fin 20 → ℝ) (colOf w 1)) = _
    by_cases hw : w = v
    · subst hw
      rcases (by omega : c₀.1 = 0 ∨ c₀.1 = 1) with hc | hc
      · have hc0 : c₀ = 0 := Fin.ext hc
        have hcol0 : colOf v 0 = i₀ := by rw [hi₀_eq, hc0]
        have hcol1 : colOf v 1 ≠ i₀ := by rw [hi₀_eq, hc0]; intro h; simp [colOf] at h
        simp [hc0, hcol0, hcol1]
      · have hc1 : c₀ = 1 := Fin.ext hc
        have hcol0 : colOf v 0 ≠ i₀ := by rw [hi₀_eq, hc1]; intro h; simp [colOf] at h
        have hcol1 : colOf v 1 = i₀ := by rw [hi₀_eq, hc1]
        simp [hc1, hcol0, hcol1]
    · have h0 : colOf w 0 ≠ i₀ := fun h => hw (by rw [hi₀_eq] at h; simp [colOf, Fin.ext_iff] at h; ext; omega)
      have h1 : colOf w 1 ≠ i₀ := fun h => hw (by rw [hi₀_eq] at h; simp [colOf, Fin.ext_iff] at h; ext; omega)
      simp [hw, h0, h1]
  have hmove_x : ∀ (P : Placement ℝ) (t : ℝ),
      evalF (fun w => if w = v then ((P w).1 + t, (P w).2) else P w) = evalF P := by
    intro P t
    rcases (by omega : c₀.1 = 0 ∨ c₀.1 = 1) with hc | hc
    · have hc0 : c₀ = 0 := Fin.ext hc
      have heq : (fun w => if w = v then ((P w).1 + t, (P w).2) else P w) = P + t • δ := by
        ext w <;> simp [hδ_val w, hc0] <;> split_ifs <;> ring
      rw [heq]; exact hconst_δ P t
    · have hc1 : c₀ = 1 := Fin.ext hc
      let sw : Placement ℝ → Placement ℝ := fun Q w => ((Q w).2, (Q w).1)
      have heq : sw (fun w => if w = v then ((P w).1 + t, (P w).2) else P w) = sw P + t • δ := by
        ext w <;> simp [sw, hδ_val w, hc1] <;> split_ifs <;> ring
      calc evalF (fun w => if w = v then ((P w).1 + t, (P w).2) else P w)
          = evalF (sw (fun w => if w = v then ((P w).1 + t, (P w).2) else P w)) := (evalF_swapXY _).symm
        _ = evalF (sw P + t • δ) := by rw [heq]
        _ = evalF (sw P) := hconst_δ (sw P) t
        _ = evalF P := evalF_swapXY P
  have hmove_y : ∀ (P : Placement ℝ) (t : ℝ),
      evalF (fun w => if w = v then ((P w).1, (P w).2 + t) else P w) = evalF P := by
    intro P t
    let sw : Placement ℝ → Placement ℝ := fun Q w => ((Q w).2, (Q w).1)
    have heq : sw (fun w => if w = v then ((P w).1, (P w).2 + t) else P w) =
        fun w => if w = v then ((sw P w).1 + t, (sw P w).2) else sw P w := by
      ext w <;> simp [sw] <;> split_ifs <;> rfl
    calc evalF (fun w => if w = v then ((P w).1, (P w).2 + t) else P w)
        = evalF (sw (fun w => if w = v then ((P w).1, (P w).2 + t) else P w)) := (evalF_swapXY _).symm
      _ = evalF (fun w => if w = v then ((sw P w).1 + t, (sw P w).2) else sw P w) := by rw [heq]
      _ = evalF (sw P) := hmove_x (sw P) t
      _ = evalF P := evalF_swapXY P
  have hmove_v : ∀ (P : Placement ℝ) (q : ℝ × ℝ),
      evalF (fun w => if w = v then q else P w) = evalF P := by
    intro P q
    let P1 : Placement ℝ := fun w => if w = v then ((P w).1 + (q.1 - (P v).1), (P w).2) else P w
    have hP1 : evalF P1 = evalF P := hmove_x P (q.1 - (P v).1)
    have hP2 : (fun w => if w = v then q else P w) =
        fun w => if w = v then ((P1 w).1, (P1 w).2 + (q.2 - (P v).2)) else P1 w := by
      ext w <;> (by_cases hw : w = v <;> simp [P1, hw])
    rw [hP2, hmove_y P1 (q.2 - (P v).2), hP1]
  -- Evaluate at `P_sq` (where `evalF ≠ 0`) and move `v` onto a neighbor `u`, creating a zero bar (`evalF = 0`)
  let PsqR : Placement ℝ := fun w => (((CertData1.P_sq w).1 : ℝ), ((CertData1.P_sq w).2 : ℝ))
  have hPsq_ne : evalF PsqR ≠ 0 := by
    have hD := eval_D_eq_mul_evalF PsqR
    rw [pinnedMatrixAt_1_3_eq_pinnedMat] at hD
    have h13 : (PsqR 3).1 - (PsqR 1).1 = 1 := by simp [PsqR, CertData1.P_sq]
    rw [h13, one_mul] at hD
    have hmat : Matrix.of (pinnedMat PsqR) =
        (Int.castRingHom ℝ).mapMatrix (Matrix.of (pinnedMat CertData1.P_sq)) := by
      ext r c; simp [PsqR, pinnedMat, rigidityEntry]
    rw [hmat, ← RingHom.map_det, CertData1.table1_det] at hD
    rw [← hD]; norm_num
  let e : E := firstEdge v
  have he_inc : e ∈ incEdges v := firstEdge_mem_incEdges v
  have he_end : (edgeFn e).1 = v ∨ (edgeFn e).2 = v := by
    simpa [incEdges, edgeOf, Bool.or_eq_true, beq_iff_eq] using he_inc
  let u : V := otherEnd v e
  have huv : u ≠ v := by
    dsimp only [u, otherEnd]
    rcases he_end with h | h
    · simp only [h, ↓reduceIte]; rw [← h]; exact (edge_ne e).symm
    · have h1 : (edgeFn e).1 ≠ v := by rw [← h]; exact edge_ne e
      simp only [h1, ↓reduceIte]; exact h1
  let Q : Placement ℝ := fun w => if w = v then PsqR u else PsqR w
  have hQ_ne : evalF Q ≠ 0 := by rw [hmove_v PsqR (PsqR u)]; exact hPsq_ne
  have hQ_eq : Q (edgeFn e).1 = Q (edgeFn e).2 := by
    dsimp only [Q, u, otherEnd]
    rcases he_end with h | h
    · have h2 : (edgeFn e).2 ≠ v := by rw [← h]; exact (edge_ne e).symm
      simp [h, h2]
    · have h1 : (edgeFn e).1 ≠ v := by rw [← h]; exact edge_ne e
      simp [h, h1]
  have hQ_zero : evalF Q = 0 := by
    rw [evalF_eq_zero_iff_exists_stress]
    refine ⟨Pi.single e 1, ?_, ?_⟩
    · intro h0; have := congrFun h0 e; simp at this
    · simp only [StressSpace, StressSpaceK, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext col
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply,
        rigidityMatrix, Matrix.of_apply, rigidityEntry]
      split_ifs <;> simp [hQ_eq]
  exact hQ_ne hQ_zero

/-- **Unconditional codimension `≥ 2` algebraic elimination outside `U_locus` (all 20 coordinates)**:
    For EVERY coordinate `i₀ : Fin 20`, there exists a nonzero 19-variable polynomial
    `R : MvPolynomial (Fin 19) ℝ` vanishing on the projection of `{evalF = 0} \ U_locus`
    (covering both smooth and singular points of `{evalF = 0}`). -/
theorem exists_elim_poly_of_bad_locus_all (i₀ : Fin 20) :
    ∃ R : MvPolynomial (Fin 19) ℝ, R ≠ 0 ∧
      ∀ Q : Placement ℝ, evalF Q = 0 → Q ∉ U_locus →
        MvPolynomial.eval ((splitCoordEquiv i₀).symm Q).1 R = 0 :=
  exists_elim_poly_of_bad_locus (exists_fderiv_evalF_ne_zero i₀)

/-- **No 19-dimensional graph lies in `{evalF = 0} \ U_locus`**:
    For EVERY coordinate `i₀ : Fin 20`, no function `ψ : (Fin 19 → ℝ) → ℝ` has its graph over
    a nonempty open ball `B(x₀, r) ⊆ ℝ¹⁹` contained in `{evalF = 0} \ U_locus` (ruling out any
    codimension-one stratum outside `U_locus`, including inside `Sing(F = 0)`). -/
theorem bad_locus_no_graph_19 (i₀ : Fin 20) (ψ : (Fin 19 → ℝ) → ℝ)
    (x₀ : Fin 19 → ℝ) (r : ℝ) (hr : 0 < r) :
    ¬ (∀ x ∈ Metric.ball x₀ r,
      evalF (splitCoordEquiv i₀ (x, ψ x)) = 0 ∧
      splitCoordEquiv i₀ (x, ψ x) ∉ U_locus) := by
  intro hsub
  obtain ⟨R, hR0, hR_van⟩ := exists_elim_poly_of_bad_locus_all i₀
  apply hR0
  refine mvPoly_eq_zero_of_eval_zero_on_ball R x₀ r hr fun x hx => ?_
  have hQ := hsub x hx
  have hvan := hR_van (splitCoordEquiv i₀ (x, ψ x)) hQ.1 hQ.2
  simpa using hvan

/-- **No 19-dimensional open subset of `{evalF = 0}` lies outside `U_locus`** (and `U_locus`
    is dense in the smooth locus of `{evalF = 0}`): every open neighborhood of any smooth point
    of `{evalF = 0}` meets `U_locus`. -/
theorem dense_U_locus_in_smoothF {P : Placement ℝ} (hF0 : evalF P = 0)
    (hsmooth : fderiv ℝ (fun Q : Placement ℝ => evalF Q) P ≠ 0)
    {O : Set (Placement ℝ)} (hO_open : IsOpen O) (hPO : P ∈ O) :
    (O ∩ U_locus).Nonempty := by
  obtain ⟨i₀, ψ, W, r, hr_pos, _, _, hi₀, hψ_cd, _, hψ_self, _, hball⟩ :=
    smoothF_locally_graph_19 hF0 hsmooth
  obtain ⟨R, hR0, hR_van⟩ := exists_elim_poly_of_bad_locus ⟨P, hi₀⟩
  let e := splitCoordEquiv i₀
  let u := e.symm P
  have hcont_graph : ContinuousAt (fun x : Fin 19 → ℝ => e (x, ψ x)) u.1 :=
    e.continuous.continuousAt.comp (continuousAt_id.prodMk hψ_cd.continuousAt)
  have hev_O : ∀ᶠ x in 𝓝 u.1, e (x, ψ x) ∈ O := by
    have hself : e (u.1, ψ u.1) = P := by rw [hψ_self]; exact e.apply_symm_apply P
    exact hcont_graph.eventually (by dsimp only; rw [hself]; exact hO_open.mem_nhds hPO)
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.eventually_nhds_iff.1 hev_O
  let r' : ℝ := min r r₂
  have hr'_pos : 0 < r' := lt_min hr_pos hr₂_pos
  -- Some `x ∈ Metric.ball u.1 r'` has `MvPolynomial.eval x R ≠ 0`
  have hex_x : ∃ x ∈ Metric.ball u.1 r', MvPolynomial.eval x R ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hR0 (mvPoly_eq_zero_of_eval_zero_on_ball R u.1 r' hr'_pos hall)
  obtain ⟨x, hx_ball, hx_R⟩ := hex_x
  let Q := e (x, ψ x)
  have hQO : Q ∈ O := hr₂_sub (lt_of_lt_of_le (Metric.mem_ball.1 hx_ball) (min_le_right _ _))
  have hQF0 : evalF Q = 0 := (hball x (Metric.ball_subset_ball (min_le_left _ _) hx_ball)).2
  have hQU : Q ∈ U_locus := by
    by_contra hnotU
    have hvan := hR_van Q hQF0 hnotU
    have hproj : (e.symm Q).1 = x := by simp [Q, e]
    rw [hproj] at hvan
    exact hx_R hvan
  exact ⟨Q, hQO, hQU⟩

/-- Every two unstressed placements (`evalF ≠ 0`) have trivial stress space `{0}`, hence are
    `StressEquiv`. -/
theorem stressEquiv_of_unstressed {P Q : Placement ℝ} (hP : evalF P ≠ 0) (hQ : evalF Q ≠ 0) :
    StressEquiv P Q := by
  have hP0 : ∀ u ∈ StressSpace P, u = 0 := fun u hu => by
    by_contra hu0; exact hP ((evalF_eq_zero_iff_exists_stress P).2 ⟨u, hu0, hu⟩)
  have hQ0 : ∀ u ∈ StressSpace Q, u = 0 := fun u hu => by
    by_contra hu0; exact hQ ((evalF_eq_zero_iff_exists_stress Q).2 ⟨u, hu0, hu⟩)
  let φ : StressSpace P ≃ₜ StressSpace Q :=
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun s => Subtype.ext (hP0 s.1 s.2).symm
      right_inv := fun t => Subtype.ext (hQ0 t.1 t.2).symm
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  refine ⟨φ, fun s e => ?_⟩
  have hs : s.1 = 0 := hP0 s.1 s.2
  simp [φ, hs]

/-- Any placement `StressEquiv` to an unstressed placement is also unstressed. -/
theorem stressEquiv_unstressed {P Q : Placement ℝ} (hP : evalF P ≠ 0) (heq : StressEquiv P Q) :
    evalF Q ≠ 0 := by
  intro hQ0
  obtain ⟨t, ht0, ht⟩ := (evalF_eq_zero_iff_exists_stress Q).1 hQ0
  rcases heq with ⟨φ, hφ⟩
  let s : StressSpace P := φ.symm ⟨t, ht⟩
  have hs0 : s.1 = 0 := by
    by_contra hne
    exact hP ((evalF_eq_zero_iff_exists_stress P).2 ⟨s.1, hne, s.2⟩)
  apply ht0
  ext e
  have h1 := (signPreserve_eq_zero_iff hφ s e).1 (congrFun hs0 e)
  have h2 : φ s = ⟨t, ht⟩ := φ.apply_symm_apply _
  rw [h2] at h1
  exact h1

/-- Every stratum intersecting the unstressed locus `{evalF ≠ 0}` is a connected component of
    the open set `{evalF ≠ 0}`, hence is open in `ℝ²⁰` (dimension 20, codimension 0). -/
theorem unstressed_stratum_isOpen {S : Set (Placement ℝ)} (hS : IsStratum S)
    {P : Placement ℝ} (hPS : P ∈ S) (hP_un : evalF P ≠ 0) :
    IsOpen S := by
  let U0 : Set (Placement ℝ) := {Q | evalF Q ≠ 0}
  have hU0_open : IsOpen U0 := isOpen_ne_fun contDiff_evalF.continuous continuous_const
  have hSU0 : S ⊆ U0 := fun Q hQ => stressEquiv_unstressed hP_un (hS.2.1 P hPS Q hQ)
  have hsub : S ⊆ connectedComponentIn U0 P :=
    hS.1.isPreconnected.subset_connectedComponentIn hPS hSU0
  have hcc_conn : IsConnected (connectedComponentIn U0 P) :=
    isConnected_connectedComponentIn_iff.2 hP_un
  have hcc_eq : ∀ Q ∈ connectedComponentIn U0 P, ∀ R ∈ connectedComponentIn U0 P, StressEquiv Q R :=
    fun Q hQ R hR => stressEquiv_of_unstressed
      (connectedComponentIn_subset U0 P hQ) (connectedComponentIn_subset U0 P hR)
  have hSeq : S = connectedComponentIn U0 P := (hS.2.2 _ hcc_conn hcc_eq hsub).symm
  rw [hSeq]
  exact hU0_open.connectedComponentIn

/-! ## Section 4: Boolean Strong-Equation Test for `U_locus` (Section 5.3, p. 11) -/

private theorem lift1_zero (P : Placement ℝ) (v : V) : lift1 P v 0 = (P v).1 := rfl
private theorem lift1_one (P : Placement ℝ) (v : V) : lift1 P v 1 = (P v).2 := rfl
private theorem lift1_two (P : Placement ℝ) (v : V) : lift1 P v 2 = 1 := rfl

private theorem det3_eq (a b c : Fin 3 → ℝ) :
    det3 a b c = a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
      a 2 * (b 0 * c 1 - b 1 * c 0) := by
  rw [det3_eq_dot_cross]
  change a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) +
      a 2 * (b 0 * c 1 - b 1 * c 0) = _
  ring

private theorem det3_swap12 (a b c : Fin 3 → ℝ) : det3 a b c = -det3 b a c := by
  rw [det3_eq, det3_eq]; ring

private theorem det3_swap23 (a b c : Fin 3 → ℝ) : det3 a b c = -det3 a c b := by
  rw [det3_eq, det3_eq]; ring

private theorem det3_ne_zero_of_isProjFrame {u₀ u₁ u₂ u₃ : Fin 3 → ℝ}
    (hf : IsProjFrame u₀ u₁ u₂ u₃) {x y z : Fin 4} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    det3 (![u₀, u₁, u₂, u₃] x) (![u₀, u₁, u₂, u₃] y) (![u₀, u₁, u₂, u₃] z) ≠ 0 := by
  let v : Fin 4 → Fin 3 → ℝ := ![u₀, u₁, u₂, u₃]
  have hlt : ∀ i j k : Fin 4, i < j → j < k → det3 (v i) (v j) (v k) ≠ 0 := by
    intro i j k hij hjk
    have hi : i.1 < j.1 := hij
    have hj : j.1 < k.1 := hjk
    rcases (by omega : (i.1 = 0 ∧ j.1 = 1 ∧ k.1 = 2) ∨ (i.1 = 0 ∧ j.1 = 1 ∧ k.1 = 3) ∨
        (i.1 = 0 ∧ j.1 = 2 ∧ k.1 = 3) ∨ (i.1 = 1 ∧ j.1 = 2 ∧ k.1 = 3)) with
      ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
    · have h1 : i = 0 := Fin.ext r1; have h2 : j = 1 := Fin.ext r2; have h3 : k = 2 := Fin.ext r3
      rw [h1, h2, h3]; exact hf.1
    · have h1 : i = 0 := Fin.ext r1; have h2 : j = 1 := Fin.ext r2; have h3 : k = 3 := Fin.ext r3
      rw [h1, h2, h3]; exact hf.2.1
    · have h1 : i = 0 := Fin.ext r1; have h2 : j = 2 := Fin.ext r2; have h3 : k = 3 := Fin.ext r3
      rw [h1, h2, h3]; exact hf.2.2.1
    · have h1 : i = 1 := Fin.ext r1; have h2 : j = 2 := Fin.ext r2; have h3 : k = 3 := Fin.ext r3
      rw [h1, h2, h3]; exact hf.2.2.2
  have h2 : ∀ i j k : Fin 4, i < j → k ≠ i → k ≠ j → det3 (v i) (v j) (v k) ≠ 0 := by
    intro i j k hij hki hkj
    rcases lt_or_gt_of_ne hki with h1 | h1
    · rw [det3_swap23, det3_swap12, neg_neg]; exact hlt k i j h1 hij
    · rcases lt_or_gt_of_ne hkj with h2 | h2
      · rw [det3_swap23]; exact neg_ne_zero.2 (hlt i k j h1 h2)
      · exact hlt i j k hij h2
  change det3 (v x) (v y) (v z) ≠ 0
  rcases lt_or_gt_of_ne hxy with h | h
  · exact h2 x y z h hxz.symm hyz.symm
  · rw [det3_swap12]; exact neg_ne_zero.2 (h2 y x z h hyz.symm hxz.symm)

private theorem det3_lift1 (P : Placement ℝ) (u v w : V) :
    det3 (lift1 P u) (lift1 P v) (lift1 P w) =
      ((P v).1 - (P u).1) * ((P w).2 - (P u).2) - ((P v).2 - (P u).2) * ((P w).1 - (P u).1) := by
  rw [det3_eq, lift1_zero, lift1_zero, lift1_zero, lift1_one, lift1_one, lift1_one,
    lift1_two, lift1_two, lift1_two]
  ring

private def vVec20 (v : V) (w : ℝ × ℝ) : Fin 20 → ℝ := fun c =>
  if (⟨c.1 / 2, by omega⟩ : V) = v then
    if (⟨c.1 % 2, by omega⟩ : Fin 2) = 0 then w.1 else w.2
  else 0

private theorem vVec20_smul (v : V) (t x y : ℝ) :
    vVec20 v (t * x, t * y) = t • vVec20 v (x, y) := by
  ext c; dsimp [vVec20]; split_ifs <;> simp

private theorem row_eq_vVec20_diff (P : Placement ℝ) (e : E) :
    (rigidityMatrix P).row e =
      vVec20 (edgeFn e).1 (P (edgeFn e).1 - P (edgeFn e).2) +
      vVec20 (edgeFn e).2 (P (edgeFn e).2 - P (edgeFn e).1) := by
  ext c
  let vc : V := ⟨c.1 / 2, by omega⟩
  let cc : Fin 2 := ⟨c.1 % 2, by omega⟩
  have hne : (edgeFn e).1 ≠ (edgeFn e).2 := edge_ne e
  change rigidityEntry P e c = vVec20 (edgeFn e).1 _ c + vVec20 (edgeFn e).2 _ c
  dsimp [rigidityEntry, vVec20]
  rcases eq_or_ne vc (edgeFn e).1 with h1 | h1
  · have h2 : vc ≠ (edgeFn e).2 := h1.symm ▸ hne
    have h1b : ((⟨c.1 / 2, by omega⟩ : V) == (edgeFn e).1) = true := beq_iff_eq.2 h1
    rw [ite_eq_left h1, ite_eq_right h2]
    simp only [h1b, ↓reduceIte]
    rcases (by omega : cc = 0 ∨ cc = 1) with hc0 | hc1
    · have hc0b : ((⟨c.1 % 2, by omega⟩ : Fin 2) == 0) = true := beq_iff_eq.2 hc0
      rw [ite_eq_left hc0]; simp [hc0b]
    · have hc0ne : cc ≠ 0 := by rw [hc1]; decide
      have hc0b : ((⟨c.1 % 2, by omega⟩ : Fin 2) == 0) = false := beq_false_of_ne hc0ne
      rw [ite_eq_right hc0ne]; simp [hc0b]
  · have h1b : ((⟨c.1 / 2, by omega⟩ : V) == (edgeFn e).1) = false := beq_false_of_ne h1
    rcases eq_or_ne vc (edgeFn e).2 with h2 | h2
    · have h2b : ((⟨c.1 / 2, by omega⟩ : V) == (edgeFn e).2) = true := beq_iff_eq.2 h2
      rw [ite_eq_right h1, ite_eq_left h2]
      simp only [h1b, h2b, Bool.false_eq_true, ↓reduceIte]
      rcases (by omega : cc = 0 ∨ cc = 1) with hc0 | hc1
      · have hc0b : ((⟨c.1 % 2, by omega⟩ : Fin 2) == 0) = true := beq_iff_eq.2 hc0
        rw [ite_eq_left hc0]; simp [hc0b]
      · have hc0ne : cc ≠ 0 := by rw [hc1]; decide
        have hc0b : ((⟨c.1 % 2, by omega⟩ : Fin 2) == 0) = false := beq_false_of_ne hc0ne
        rw [ite_eq_right hc0ne]; simp [hc0b]
    · have h2b : ((⟨c.1 / 2, by omega⟩ : V) == (edgeFn e).2) = false := beq_false_of_ne h2
      rw [ite_eq_right h1, ite_eq_right h2]
      simp only [h1b, h2b, Bool.false_eq_true, ↓reduceIte]; ring

/-- Projective invariance of self-stress spaces (Maxwell-Cremona rescaling):
    if `lift1 P v = c v • (T *ᵥ lift1 Q v)` for `T ∈ GL₃(ℝ)` and `c v ≠ 0`, then
    `s ↦ (fun e => s e / (c (edgeOf e).1 * c (edgeOf e).2))` maps `StressSpace Q`
    isomorphically onto `StressSpace P` preserving every edge's zero/nonzero status! -/
theorem projective_equiv_stressSpace {P Q : Placement ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hT : T.det ≠ 0) {c : V → ℝ} (hc : ∀ v : V, c v ≠ 0)
    (hproj : ∀ v : V, lift1 P v = c v • (T *ᵥ lift1 Q v)) (s : E → ℝ) :
    s ∈ StressSpace Q ↔
      (fun e : E => s e / (c (edgeOf e).1 * c (edgeOf e).2)) ∈ StressSpace P := by
  -- Helper for one direction: given `lift1 A v = d v • (M *ᵥ lift1 B v)` with `M.det ≠ 0`, `d v ≠ 0`,
  -- any `t ∈ StressSpace B` transforms to `(fun e => t e / (d _ * d _)) ∈ StressSpace A`.
  have hdir : ∀ (A B : Placement ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (d : V → ℝ),
      (∀ v, d v ≠ 0) → (∀ v, lift1 A v = d v • (M *ᵥ lift1 B v)) →
      ∀ t : E → ℝ, t ∈ StressSpace B →
        (fun e : E => t e / (d (edgeOf e).1 * d (edgeOf e).2)) ∈ StressSpace A := by
    intro A B M d hd hAB t ht
    have hBeq := (mem_stressSpace_iff B t).1 ht
    rw [mem_stressSpace_iff]
    intro v
    -- Homogeneous 3-vector equilibrium at `v` for `(B, t)`: `∑_e t_e • (lift1 B w - lift1 B v) = 0`
    have h3B : (∑ e : E,
        if (edgeOf e).1 = v then t e • (lift1 B (edgeOf e).2 - lift1 B v)
        else if (edgeOf e).2 = v then t e • (lift1 B (edgeOf e).1 - lift1 B v)
        else (0 : Fin 3 → ℝ)) = 0 := by
      ext k
      simp only [Finset.sum_apply, Pi.zero_apply]
      match k with
      | 0 =>
        have h1 := (hBeq v).1
        rw [← h1]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp [lift1]
      | 1 =>
        have h2 := (hBeq v).2
        rw [← h2]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp [lift1]
      | 2 =>
        refine Finset.sum_eq_zero fun e _ => ?_
        split_ifs <;> simp [lift1]
    -- Apply `M *ᵥ ·` and divide by `d v`
    have h3M : M *ᵥ (∑ e : E,
        if (edgeOf e).1 = v then t e • (lift1 B (edgeOf e).2 - lift1 B v)
        else if (edgeOf e).2 = v then t e • (lift1 B (edgeOf e).1 - lift1 B v)
        else (0 : Fin 3 → ℝ)) = 0 := by
      rw [h3B, Matrix.mulVec_zero]
    have hlin : ∀ (u : V), M *ᵥ lift1 B u = (d u)⁻¹ • lift1 A u := fun u => by
      rw [hAB u, smul_smul, inv_mul_cancel₀ (hd u), one_smul]
    have h3A : (∑ e : E,
        if (edgeOf e).1 = v then (t e / (d v * d (edgeOf e).2)) • lift1 A (edgeOf e).2 -
          (t e / (d v * d v)) • lift1 A v
        else if (edgeOf e).2 = v then (t e / (d v * d (edgeOf e).1)) • lift1 A (edgeOf e).1 -
          (t e / (d v * d v)) • lift1 A v
        else (0 : Fin 3 → ℝ)) = 0 := by
      have hscale : (d v)⁻¹ • (M *ᵥ (∑ e : E,
          if (edgeOf e).1 = v then t e • (lift1 B (edgeOf e).2 - lift1 B v)
          else if (edgeOf e).2 = v then t e • (lift1 B (edgeOf e).1 - lift1 B v)
          else (0 : Fin 3 → ℝ))) = 0 := by rw [h3M, smul_zero]
      have hsum_eq : (∑ e : E,
          if (edgeOf e).1 = v then (t e / (d v * d (edgeOf e).2)) • lift1 A (edgeOf e).2 -
            (t e / (d v * d v)) • lift1 A v
          else if (edgeOf e).2 = v then (t e / (d v * d (edgeOf e).1)) • lift1 A (edgeOf e).1 -
            (t e / (d v * d v)) • lift1 A v
          else (0 : Fin 3 → ℝ)) =
          (d v)⁻¹ • (M *ᵥ (∑ e : E,
            if (edgeOf e).1 = v then t e • (lift1 B (edgeOf e).2 - lift1 B v)
            else if (edgeOf e).2 = v then t e • (lift1 B (edgeOf e).1 - lift1 B v)
            else (0 : Fin 3 → ℝ))) := by
        rw [← Matrix.mulVecLin_apply, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs with h1 h2
        · rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_sub, hlin, hlin]
          ext k; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        · rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_sub, hlin, hlin]
          ext k; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        · simp
      rw [hsum_eq, hscale]
    -- Extract the 3rd coordinate of `h3A` (since `(lift1 A u) 2 = 1`) to match the `lift1 A v` coefficient!
    have hcoord : ∀ k : Fin 3, (∑ e : E,
        if (edgeOf e).1 = v then (t e / (d v * d (edgeOf e).2)) * lift1 A (edgeOf e).2 k -
          (t e / (d v * d v)) * lift1 A v k
        else if (edgeOf e).2 = v then (t e / (d v * d (edgeOf e).1)) * lift1 A (edgeOf e).1 k -
          (t e / (d v * d v)) * lift1 A v k
        else 0) = 0 := fun k => by
      have h3k := congrFun h3A k
      rw [Finset.sum_apply, Pi.zero_apply] at h3k
      calc (∑ e : E,
            if (edgeOf e).1 = v then (t e / (d v * d (edgeOf e).2)) * lift1 A (edgeOf e).2 k -
              (t e / (d v * d v)) * lift1 A v k
            else if (edgeOf e).2 = v then (t e / (d v * d (edgeOf e).1)) * lift1 A (edgeOf e).1 k -
              (t e / (d v * d v)) * lift1 A v k
            else 0)
          = ∑ e : E,
              (if (edgeOf e).1 = v then (t e / (d v * d (edgeOf e).2)) • lift1 A (edgeOf e).2 -
                (t e / (d v * d v)) • lift1 A v
              else if (edgeOf e).2 = v then (t e / (d v * d (edgeOf e).1)) • lift1 A (edgeOf e).1 -
                (t e / (d v * d v)) • lift1 A v
              else (0 : Fin 3 → ℝ)) k := by
            refine Finset.sum_congr rfl fun e _ => ?_
            split_ifs <;> simp
        _ = 0 := h3k
    have h2_eq := hcoord 2
    simp only [lift1_two, mul_one] at h2_eq
    constructor
    · have h0_eq := hcoord 0
      have hcomb : (∑ e : E,
          if (edgeOf e).1 = v then t e / (d (edgeOf e).1 * d (edgeOf e).2) * ((A (edgeOf e).2).1 - (A v).1)
          else if (edgeOf e).2 = v then t e / (d (edgeOf e).1 * d (edgeOf e).2) * ((A (edgeOf e).1).1 - (A v).1)
          else 0) =
          (∑ e : E,
            if (edgeOf e).1 = v then t e / (d v * d (edgeOf e).2) * lift1 A (edgeOf e).2 0 -
              t e / (d v * d v) * lift1 A v 0
            else if (edgeOf e).2 = v then t e / (d v * d (edgeOf e).1) * lift1 A (edgeOf e).1 0 -
              t e / (d v * d v) * lift1 A v 0
            else 0) -
          (A v).1 * (∑ e : E,
            if (edgeOf e).1 = v then t e / (d v * d (edgeOf e).2) - t e / (d v * d v)
            else if (edgeOf e).2 = v then t e / (d v * d (edgeOf e).1) - t e / (d v * d v)
            else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs with h1 h2
        · rw [h1]; simp only [lift1_zero]; ring
        · rw [h2]; simp only [lift1_zero]; ring
        · ring
      rw [hcomb, h0_eq, h2_eq, mul_zero, sub_self]
    · have h1_eq := hcoord 1
      have hcomb : (∑ e : E,
          if (edgeOf e).1 = v then t e / (d (edgeOf e).1 * d (edgeOf e).2) * ((A (edgeOf e).2).2 - (A v).2)
          else if (edgeOf e).2 = v then t e / (d (edgeOf e).1 * d (edgeOf e).2) * ((A (edgeOf e).1).2 - (A v).2)
          else 0) =
          (∑ e : E,
            if (edgeOf e).1 = v then t e / (d v * d (edgeOf e).2) * lift1 A (edgeOf e).2 1 -
              t e / (d v * d v) * lift1 A v 1
            else if (edgeOf e).2 = v then t e / (d v * d (edgeOf e).1) * lift1 A (edgeOf e).1 1 -
              t e / (d v * d v) * lift1 A v 1
            else 0) -
          (A v).2 * (∑ e : E,
            if (edgeOf e).1 = v then t e / (d v * d (edgeOf e).2) - t e / (d v * d v)
            else if (edgeOf e).2 = v then t e / (d v * d (edgeOf e).1) - t e / (d v * d v)
            else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs with h1 h2
        · rw [h1]; simp only [lift1_one]; ring
        · rw [h2]; simp only [lift1_one]; ring
        · ring
      rw [hcomb, h1_eq, h2_eq, mul_zero, sub_self]
  constructor
  · exact hdir P Q T c hc hproj s
  · intro hP_mem
    have hQproj : ∀ v : V, lift1 Q v = (c v)⁻¹ • (T⁻¹ *ᵥ lift1 P v) := fun v => by
      rw [hproj v, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.2 hT), Matrix.one_mulVec,
        smul_smul, inv_mul_cancel₀ (hc v), one_smul]
    have hback := hdir Q P T⁻¹ (fun v => (c v)⁻¹) (fun v => inv_ne_zero (hc v)) hQproj _ hP_mem
    have heq_s : (fun e : E => (s e / (c (edgeOf e).1 * c (edgeOf e).2)) /
        ((c (edgeOf e).1)⁻¹ * (c (edgeOf e).2)⁻¹)) = s := by
      funext e
      have h1 := hc (edgeOf e).1
      have h2 := hc (edgeOf e).2
      field_simp [h1, h2]
    rwa [heq_s] at hback

/-- Projective transformations preserve `rank R_{-e}(P) < 16` for every edge `e`. -/
theorem projective_equiv_rank_del_lt_16 {P Q : Placement ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hT : T.det ≠ 0) {c : V → ℝ} (hc : ∀ v : V, c v ≠ 0)
    (hproj : ∀ v : V, lift1 P v = c v • (T *ᵥ lift1 Q v)) (e : E) :
    (rigidityMatrixDel P e).rank < 16 ↔ (rigidityMatrixDel Q e).rank < 16 := by
  have hleP : (rigidityMatrixDel P e).rank ≤ 16 := by
    simpa using Matrix.rank_le_card_height (rigidityMatrixDel P e)
  have hleQ : (rigidityMatrixDel Q e).rank ≤ 16 := by
    simpa using Matrix.rank_le_card_height (rigidityMatrixDel Q e)
  have h16 : (rigidityMatrixDel P e).rank = 16 ↔ (rigidityMatrixDel Q e).rank = 16 := by
    rw [rank_del_eq_16_iff, rank_del_eq_16_iff]
    constructor
    · intro hP s hs hse
      let s' : E → ℝ := fun e' => s e' / (c (edgeOf e').1 * c (edgeOf e').2)
      have hs' : s' ∈ StressSpace P := (projective_equiv_stressSpace hT hc hproj s).1 hs
      have hs'e : s' e = 0 := by simp [s', hse]
      have hs'0 : s' = 0 := hP s' hs' hs'e
      ext e'
      have h0 : s e' / (c (edgeOf e').1 * c (edgeOf e').2) = 0 := congrFun hs'0 e'
      exact (div_eq_zero_iff.1 h0).resolve_right (mul_ne_zero (hc _) (hc _))
    · intro hQ s' hs' hs'e
      let s : E → ℝ := fun e' => s' e' * (c (edgeOf e').1 * c (edgeOf e').2)
      have hback : (fun e' : E => s e' / (c (edgeOf e').1 * c (edgeOf e').2)) = s' := by
        funext e'; dsimp only [s]; exact mul_div_cancel_right₀ _ (mul_ne_zero (hc _) (hc _))
      have hs : s ∈ StressSpace Q := (projective_equiv_stressSpace hT hc hproj s).2 (by rwa [hback])
      have hse : s e = 0 := by simp [s, hs'e]
      have hs0 : s = 0 := hQ s hs hse
      ext e'
      have h0 : s' e' * (c (edgeOf e').1 * c (edgeOf e').2) = 0 := congrFun hs0 e'
      exact (mul_eq_zero.1 h0).resolve_right (mul_ne_zero (hc _) (hc _))
  omega

/-- A `16 × 17` real matrix has `rank < 16` iff the sum of squares of its 17 maximal `16 × 16`
    minors vanishes. -/
theorem rank_16x17_lt_16_iff_sumSqMinors_zero (M : Matrix (Fin 16) (Fin 17) ℝ) :
    M.rank < 16 ↔ (∑ j : Fin 17, (M.submatrix id j.succAbove).det ^ 2) = 0 := by
  have hsum0 : (∑ j : Fin 17, (M.submatrix id j.succAbove).det ^ 2) = 0 ↔
      ∀ j : Fin 17, (M.submatrix id j.succAbove).det = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    exact ⟨fun h j => sq_eq_zero_iff.1 (h j (Finset.mem_univ j)),
      fun h j _ => by rw [h j, zero_pow two_ne_zero]⟩
  rw [hsum0]
  have hle : M.rank ≤ 16 := by simpa using Matrix.rank_le_card_height M
  constructor
  · intro hlt j
    by_contra hdet
    have hker : LinearMap.ker (Matrix.mulVecLin Mᵀ) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have hsub : (M.submatrix id j.succAbove)ᵀ *ᵥ v = 0 := by
        ext c
        have := congrFun hv (j.succAbove c)
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using this
      have hdetT : (M.submatrix id j.succAbove)ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
      exact Matrix.eq_zero_of_mulVec_eq_zero hdetT hsub
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Mᵀ)
    rw [hker, finrank_bot, add_zero] at h1
    have htr : Mᵀ.rank = 16 := by
      change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin Mᵀ)) = 16
      simpa using h1
    rw [Matrix.rank_transpose] at htr
    omega
  · intro hall
    by_contra hnot
    have hr16 : M.rank = 16 := by omega
    -- Extract 16 linearly independent columns from the 17 columns of `M`
    let cols : Fin 17 → (Fin 16 → ℝ) := fun c r => M r c
    obtain ⟨κ, a, ha_inj, hspan, hli⟩ := exists_linearIndependent' ℝ cols
    have : Finite κ := Finite.of_injective a ha_inj
    let _ : Fintype κ := Fintype.ofFinite κ
    have hfin_span : Module.finrank ℝ (Submodule.span ℝ (Set.range (cols ∘ a))) = 16 := by
      rw [hspan]
      have hceq : Set.range cols = Set.range M.col := rfl
      rw [hceq, ← Matrix.rank_eq_finrank_span_cols, hr16]
    have hcard_κ : Fintype.card κ = 16 := by
      rw [← hfin_span, finrank_span_eq_card hli]
    let S : Finset (Fin 17) := Finset.univ.image a
    have hS_card : S.card = 16 := by
      rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, hcard_κ]
    have hcompl_card : (Finset.univ \ S).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      simp only [Finset.card_univ, Fintype.card_fin, hS_card] at h
      omega
    obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.1 hcompl_card
    have hj_notS : j ∉ S := by
      have : j ∈ Finset.univ \ S := by rw [hj_eq]; exact Finset.mem_singleton_self j
      exact (Finset.mem_sdiff.1 this).2
    have hmem_S : ∀ c : Fin 16, j.succAbove c ∈ S := fun c => by
      by_contra hnotS
      have hm : j.succAbove c ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnotS⟩
      rw [hj_eq, Finset.mem_singleton] at hm
      exact Fin.succAbove_ne j c hm
    -- Pull back each `j.succAbove c` uniquely to `κ`
    have hlift : ∀ c : Fin 16, ∃ k : κ, a k = j.succAbove c := fun c => by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.1 (hmem_S c)
      exact ⟨k, hk⟩
    choose f hf using hlift
    have hf_inj : Function.Injective f := fun c₁ c₂ h =>
      Fin.succAbove_right_injective (by rw [← hf c₁, ← hf c₂, h])
    have hli16 : LinearIndependent ℝ (fun c : Fin 16 => cols (j.succAbove c)) := by
      have hcomp : (fun c : Fin 16 => cols (j.succAbove c)) = (cols ∘ a) ∘ f := by
        funext c; simp [hf c]
      rw [hcomp]
      exact hli.comp f hf_inj
    have hdet_ne : (M.submatrix id j.succAbove).det ≠ 0 := by
      intro hdet0
      obtain ⟨w, hw0, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
      have hcomb : ∑ c : Fin 16, w c • cols (j.succAbove c) = 0 := by
        ext r
        have := congrFun hMw r
        simpa [cols, Matrix.mulVec, dotProduct, mul_comm] using this
      have hw_all0 : ∀ c : Fin 16, w c = 0 := fun c =>
        (Fintype.linearIndependent_iff.1 hli16) w hcomb c
      exact hw0 (funext hw_all0)
    exact hdet_ne (hall j)

/-- Sum of squares of the 17 maximal `16 × 16` minors of the `16 × 17` pinned matrix for `G - e`
    expressed in projective chart coordinates (Section 5.3, p. 11). -/
def sumSqMinorsDel (e : E) (a d : V) (had : a ≠ d) (F : FrameExpr) : GeomExpr false :=
  Fin.foldl 17 (fun acc (j : Fin 17) =>
    let detJ := detExpr F (fun (r c : Fin 16) =>
      chartRigidityEntry F (e.succAbove r) (unpinCol a d had false (j.succAbove c)))
    vsAdd F acc (vsMul F detJ detJ)) F.O

/-- The 2730-equation strong geometric system testing `rank R_{-e}(P) < 16` (Section 5.3, p. 11). -/
noncomputable def systemGMinusE (e : E) : StrongSystem :=
  fourElementTuples.flatMap fun ⟨S, hS⟩ =>
    let ⟨(a, b, c, d), had⟩ := extract4 S hS
    (List.finRange 13).map fun k =>
      chartEqWithExpr a b c d k fun F => sumSqMinorsDel e a d had F

theorem systemGMinusE_length (e : E) : (systemGMinusE e).length = 2730 := by
  simp only [systemGMinusE, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul, fourElementTuples_length]

/-- On any placement with a valid projective chart `(a, b, c, d, k)` avoiding the horizon,
    the chart equation for `G - e` holds iff `rank R_{-e}(P) < 16`. -/
private theorem chart_GMinusE_valid_iff (e : E) {a b c d : V} (had : a ≠ d) {k : Fin 13}
    {P : Placement ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : FrameAligned (shiftedFrame a b c d (k.1 + 2)) (lift1 P) T)
    (hQaff : Placement ℝ)
    (haff : ∀ v : V, ∃ cv : ℝ, cv ≠ 0 ∧ lift1 P v = cv • (T *ᵥ ![(hQaff v).1, (hQaff v).2, 1]))
    (hQa : hQaff a = (0, 0)) (hQd : hQaff d = (1, 1)) :
    (chartEqWithExpr a b c d k fun F => sumSqMinorsDel e a d had F).satisfies P ↔
      (rigidityMatrixDel P e).rank < 16 := by
  let F := shiftedFrame a b c d (k.1 + 2)
  have hEntry : ∀ r (col : Fin 20),
      ChartPt F T (lift1 P) (chartRigidityEntry F r col) (rigidityMatrix hQaff r col) := by
    intro r col
    dsimp [chartRigidityEntry, rigidityMatrix, rigidityEntry]
    rcases haff (edgeFn r).1 with ⟨c1, hc1, h1⟩
    rcases haff (edgeFn r).2 with ⟨c2, hc2, h2⟩
    change evalVec (.var (edgeFn r).1) (lift1 P) =
      c1 • (T *ᵥ ![(hQaff (edgeFn r).1).1, (hQaff (edgeFn r).1).2, 1]) at h1
    change evalVec (.var (edgeFn r).2) (lift1 P) =
      c2 • (T *ᵥ ![(hQaff (edgeFn r).2).1, (hQaff (edgeFn r).2).2, 1]) at h2
    have hX1 := (chartPt_X_and_Yx hF (.var (edgeFn r).1) _ _ 1 c1 hc1 one_ne_zero
      (by simpa [one_smul] using h1)).1
    have hY1 := (chartPt_X_and_Yx hF (.var (edgeFn r).1) _ _ 1 c1 hc1 one_ne_zero
      (by simpa [one_smul] using h1)).2
    have hX2 := (chartPt_X_and_Yx hF (.var (edgeFn r).2) _ _ 1 c2 hc2 one_ne_zero
      (by simpa [one_smul] using h2)).1
    have hY2 := (chartPt_X_and_Yx hF (.var (edgeFn r).2) _ _ 1 c2 hc2 one_ne_zero
      (by simpa [one_smul] using h2)).2
    simp only [div_one] at hX1 hY1 hX2 hY2
    set v : V := ⟨col.1 / 2, by omega⟩
    set coord : Fin 2 := ⟨col.1 % 2, by omega⟩
    by_cases hv1 : v = (edgeFn r).1
    · have hv1b : (v == (edgeFn r).1) = true := beq_iff_eq.2 hv1
      by_cases hc0 : coord = 0
      · have hc0b : (coord == 0) = true := beq_iff_eq.2 hc0
        rw [ite_eq_left hv1, ite_eq_left hc0]
        simp only [hv1b, hc0b, ↓reduceIte]
        exact chartPt_sub hF hX1 hX2
      · have hc0b : (coord == 0) = false := beq_false_of_ne hc0
        rw [ite_eq_left hv1, ite_eq_right hc0]
        simp only [hv1b, hc0b, Bool.false_eq_true, ↓reduceIte]
        exact chartPt_sub hF hY1 hY2
    · have hv1b : (v == (edgeFn r).1) = false := beq_false_of_ne hv1
      by_cases hv2 : v = (edgeFn r).2
      · have hv2b : (v == (edgeFn r).2) = true := beq_iff_eq.2 hv2
        by_cases hc0 : coord = 0
        · have hc0b : (coord == 0) = true := beq_iff_eq.2 hc0
          rw [ite_eq_right hv1, ite_eq_left hv2, ite_eq_left hc0]
          simp only [hv1b, hv2b, hc0b, Bool.false_eq_true, ↓reduceIte]
          exact chartPt_sub hF hX2 hX1
        · have hc0b : (coord == 0) = false := beq_false_of_ne hc0
          rw [ite_eq_right hv1, ite_eq_left hv2, ite_eq_right hc0]
          simp only [hv1b, hv2b, hc0b, Bool.false_eq_true, ↓reduceIte]
          exact chartPt_sub hF hY2 hY1
      · have hv2b : (v == (edgeFn r).2) = false := beq_false_of_ne hv2
        rw [ite_eq_right hv1, ite_eq_right hv2]
        simp only [hv1b, hv2b, Bool.false_eq_true, ↓reduceIte]
        exact chartPt_O hF
  let M16x17 : Matrix (Fin 16) (Fin 17) ℝ :=
    (rigidityMatrix hQaff).submatrix e.succAbove (unpinCol a d had false)
  let valSq : Placement ℝ → ℝ := fun Q =>
    ∑ j : Fin 17, (((rigidityMatrix Q).submatrix e.succAbove (unpinCol a d had false)).submatrix
      id j.succAbove).det ^ 2
  have hsumPt : ChartPt F T (lift1 P) (sumSqMinorsDel e a d had F) (valSq hQaff) := by
    have hfold : ∀ (m : ℕ) (hm : m ≤ 17),
        ChartPt F T (lift1 P)
          (Fin.foldl m (fun acc (j : Fin m) =>
            let j' : Fin 17 := ⟨j.1, by omega⟩
            let detJ := detExpr F (fun (r c : Fin 16) =>
              chartRigidityEntry F (e.succAbove r) (unpinCol a d had false (j'.succAbove c)))
            vsAdd F acc (vsMul F detJ detJ)) F.O)
          (∑ j : Fin m, (M16x17.submatrix id (⟨j.1, by omega⟩ : Fin 17).succAbove).det ^ 2) := by
      intro m hm
      induction m with
      | zero => simpa [Fin.foldl_zero] using chartPt_O hF
      | succ m ih =>
        rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
        have ih' := ih (by omega)
        let jlast : Fin 17 := ⟨m, by omega⟩
        have hdet : ChartPt F T (lift1 P)
            (detExpr F (fun r c =>
              chartRigidityEntry F (e.succAbove r) (unpinCol a d had false (jlast.succAbove c))))
            (M16x17.submatrix id jlast.succAbove).det := by
          have hmeq : Matrix.of (fun r c => M16x17.submatrix id jlast.succAbove r c) =
              M16x17.submatrix id jlast.succAbove := rfl
          rw [← hmeq]
          exact chartPt_detExpr hF _ _ fun r c => hEntry (e.succAbove r) (unpinCol a d had false (jlast.succAbove c))
        have hsq : ChartPt F T (lift1 P)
            (vsMul F (detExpr F (fun r c =>
              chartRigidityEntry F (e.succAbove r) (unpinCol a d had false (jlast.succAbove c))))
              (detExpr F (fun r c =>
                chartRigidityEntry F (e.succAbove r) (unpinCol a d had false (jlast.succAbove c)))))
            ((M16x17.submatrix id jlast.succAbove).det ^ 2) := by
          simpa [sq] using chartPt_mul hF hdet hdet
        simpa [jlast] using chartPt_add hF ih' hsq
    simpa [sumSqMinorsDel, valSq, M16x17] using hfold 17 (le_refl _)
  rw [chartEqWithExpr_valid_iff (valExpr := valSq) hF hQaff haff hsumPt]
  rw [← rank_16x17_lt_16_iff_sumSqMinors_zero M16x17]
  have hsep : (if false then (hQaff a).2 - (hQaff d).2 else (hQaff d).1 - (hQaff a).1) ≠ 0 := by
    simp [hQa, hQd]
  have hrk_eq : M16x17.rank = (rigidityMatrixDel hQaff e).rank :=
    rank_submatrix_pinned e.succAbove a d had false hQaff hsep
  rw [hrk_eq]
  choose cv hcv hproj using haff
  exact (projective_equiv_rank_del_lt_16 hF.1 hcv hproj e).symm

/-- On any placement with a projective frame, `P ∈ solutionSet (systemGMinusE e) ↔ rank R_{-e}(P) < 16`. -/
theorem systemGMinusE_iff_of_has_frame (e : E) (P : Placement ℝ)
    (hframe : ∃ a b c d : V, IsProjFrame (lift1 P a) (lift1 P b) (lift1 P c) (lift1 P d)) :
    P ∈ solutionSet (systemGMinusE e) ↔ (rigidityMatrixDel P e).rank < 16 := by
  constructor
  · intro hsol
    rcases hframe with ⟨a, b, c, d, hf⟩
    let S : Finset V := {a, b, c, d}
    have hab : a ≠ b := fun h => hf.1 (by rw [h]; simp [det3, Matrix.det_fin_three])
    have hac : a ≠ c := fun h => hf.1 (by rw [h]; simp [det3, Matrix.det_fin_three])
    have had : a ≠ d := fun h => hf.2.1 (by rw [h]; simp [det3, Matrix.det_fin_three])
    have hbc : b ≠ c := fun h => hf.1 (by rw [h]; simp [det3, Matrix.det_fin_three])
    have hbd : b ≠ d := fun h => hf.2.1 (by rw [h]; simp [det3, Matrix.det_fin_three])
    have hcd : c ≠ d := fun h => hf.2.2.1 (by rw [h]; simp [det3, Matrix.det_fin_three])
    have hScard : S.card = 4 := by
      simp [S, Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
    let ext := extract4 S hScard
    have hS_in : (⟨S, hScard⟩ : {S : Finset V // S.card = 4}) ∈ fourElementTuples := by
      simp only [fourElementTuples, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and,
        Subtype.exists]
      exact ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, hScard⟩, rfl⟩
    -- The sorted 4 elements `ext.1` form a permutation of `{a, b, c, d}`, hence also a projective frame
    have hS_frame : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
        det3 (lift1 P x) (lift1 P y) (lift1 P z) ≠ 0 := by
      intro x hx y hy z hz hxy hxz hyz
      let pts : Fin 4 → V := ![a, b, c, d]
      have hmem_idx : ∀ w ∈ S, ∃ i : Fin 4, pts i = w := by
        intro w hw
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      obtain ⟨ix, rfl⟩ := hmem_idx x hx
      obtain ⟨iy, rfl⟩ := hmem_idx y hy
      obtain ⟨iz, rfl⟩ := hmem_idx z hz
      have hixy : ix ≠ iy := fun h => hxy (congrArg pts h)
      have hixz : ix ≠ iz := fun h => hxz (congrArg pts h)
      have hiyz : iy ≠ iz := fun h => hyz (congrArg pts h)
      have hmap : ∀ i : Fin 4, lift1 P (pts i) = ![lift1 P a, lift1 P b, lift1 P c, lift1 P d] i := by
        intro i; fin_cases i <;> rfl
      rw [hmap ix, hmap iy, hmap iz]
      exact det3_ne_zero_of_isProjFrame hf hixy hixz hiyz
    have hsorted_frame : IsProjFrame (lift1 P ext.1.1) (lift1 P ext.1.2.1)
        (lift1 P ext.1.2.2.1) (lift1 P ext.1.2.2.2) := by
      have hm : ∀ i : Fin 4, (S.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort, hScard]; exact i.isLt⟩ ∈ S := by
        intro i; rw [← Finset.mem_sort (· ≤ ·)]; exact List.get_mem _ _
      have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
      have hne : ∀ (i j : Fin 4), i ≠ j →
          (S.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort, hScard]; exact i.isLt⟩ ≠
          (S.sort (· ≤ ·)).get ⟨j.1, by rw [Finset.length_sort, hScard]; exact j.isLt⟩ := fun i j hij h =>
        hij (Fin.ext (by have := hnd.get_inj_iff.1 h; simpa using this))
      exact ⟨hS_frame _ (hm 0) _ (hm 1) _ (hm 2) (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide)),
             hS_frame _ (hm 0) _ (hm 1) _ (hm 3) (hne 0 1 (by decide)) (hne 0 3 (by decide)) (hne 1 3 (by decide)),
             hS_frame _ (hm 0) _ (hm 2) _ (hm 3) (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 2 3 (by decide)),
             hS_frame _ (hm 1) _ (hm 2) _ (hm 3) (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))⟩
    have hPz : ∀ v : V, lift1 P v ≠ 0 := fun v h0 => by
      have := congrFun h0 2; simp [lift1] at this
    obtain ⟨T0, hF0, k, hvalid⟩ :=
      exists_valid_t_on_frame ext.1.1 ext.1.2.1 ext.1.2.2.1 ext.1.2.2.2 (lift1 P) hsorted_frame hPz
    have hF := shiftedFrame_aligned ext.1.1 ext.1.2.1 ext.1.2.2.1 ext.1.2.2.2
      (k.1 + 2) (by omega) (lift1 P) T0 hF0
    let T := T0 * shiftMat ((k.1 + 2 : ℕ) : ℝ)
    have hTdet : T.det ≠ 0 := hF.1
    have haff : ∀ v : V, ∃ cv : ℝ, cv ≠ 0 ∧ ∃ q : ℝ × ℝ,
        lift1 P v = cv • (T *ᵥ ![q.1, q.2, 1]) := fun v => by
      obtain ⟨w, hw, hw2⟩ := hvalid v
      refine ⟨w 2, hw2, (w 0 / w 2, w 1 / w 2), ?_⟩
      change lift1 P v = w 2 • (T *ᵥ ![w 0 / w 2, w 1 / w 2, 1])
      rw [← hw, ← Matrix.mulVec_smul]
      congr 1; ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hw2]
    choose cv hcv q hq using haff
    have hQa : q ext.1.1 = (0, 0) := by
      rcases hF.2.1 with ⟨cO, hcO, hOa⟩
      rcases (eval_initFrame ext.1.1 ext.1.2.1 ext.1.2.2.1 ext.1.2.2.2 (lift1 P)).1 hsorted_frame with
        ⟨_, _, ⟨z0, hz0, hOa2⟩, _, _, _⟩
      have hO_eq : lift1 P ext.1.1 = (z0⁻¹ * cO) • (T *ᵥ ![0, 0, 1]) := by
        calc lift1 P ext.1.1 = z0⁻¹ • (z0 • lift1 P ext.1.1) := by
              rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
          _ = z0⁻¹ • evalVec (O_star ext.1.1 ext.1.2.1 ext.1.2.2.1) (lift1 P) := by rw [hOa2]
          _ = z0⁻¹ • (cO • (T *ᵥ ![0, 0, 1])) := congrArg (z0⁻¹ • ·) hOa
          _ = (z0⁻¹ * cO) • (T *ᵥ ![0, 0, 1]) := by rw [smul_smul]
      have h1 : cv ext.1.1 • (T *ᵥ ![(q ext.1.1).1, (q ext.1.1).2, 1]) =
          (z0⁻¹ * cO) • (T *ᵥ ![0, 0, 1]) := (hq ext.1.1).symm.trans hO_eq
      have h2 := congrArg (T⁻¹ *ᵥ ·) h1
      simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.2 hTdet), Matrix.one_mulVec] at h2
      have hx : cv ext.1.1 * (q ext.1.1).1 = 0 := by simpa using congrFun h2 0
      have hy : cv ext.1.1 * (q ext.1.1).2 = 0 := by simpa using congrFun h2 1
      exact Prod.ext ((mul_eq_zero.1 hx).resolve_left (hcv _))
        ((mul_eq_zero.1 hy).resolve_left (hcv _))
    have hQd : q ext.1.2.2.2 = (1, 1) := by
      rcases hF.2.2.2.2 with ⟨cW, hcW, hWd⟩
      rcases (eval_initFrame ext.1.1 ext.1.2.1 ext.1.2.2.1 ext.1.2.2.2 (lift1 P)).1 hsorted_frame with
        ⟨_, _, _, _, _, ⟨z3, hz3, hWd2⟩⟩
      have hW_eq : lift1 P ext.1.2.2.2 = (z3⁻¹ * cW) • (T *ᵥ ![1, 1, 1]) := by
        calc lift1 P ext.1.2.2.2 = z3⁻¹ • (z3 • lift1 P ext.1.2.2.2) := by
              rw [smul_smul, inv_mul_cancel₀ hz3, one_smul]
          _ = z3⁻¹ • evalVec (W_star ext.1.1 ext.1.2.1 ext.1.2.2.1 ext.1.2.2.2) (lift1 P) := by rw [hWd2]
          _ = z3⁻¹ • (cW • (T *ᵥ ![1, 1, 1])) := congrArg (z3⁻¹ • ·) hWd
          _ = (z3⁻¹ * cW) • (T *ᵥ ![1, 1, 1]) := by rw [smul_smul]
      have h1 : cv ext.1.2.2.2 • (T *ᵥ ![(q ext.1.2.2.2).1, (q ext.1.2.2.2).2, 1]) =
          (z3⁻¹ * cW) • (T *ᵥ ![1, 1, 1]) := (hq ext.1.2.2.2).symm.trans hW_eq
      have h2 := congrArg (T⁻¹ *ᵥ ·) h1
      simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.2 hTdet), Matrix.one_mulVec] at h2
      have hz : cv ext.1.2.2.2 = z3⁻¹ * cW := by simpa using congrFun h2 2
      have hx : cv ext.1.2.2.2 * (q ext.1.2.2.2).1 = z3⁻¹ * cW := by simpa using congrFun h2 0
      have hy : cv ext.1.2.2.2 * (q ext.1.2.2.2).2 = z3⁻¹ * cW := by simpa using congrFun h2 1
      rw [← hz] at hx hy
      exact Prod.ext (mul_left_cancel₀ (hcv _) (hx.trans (mul_one _).symm))
        (mul_left_cancel₀ (hcv _) (hy.trans (mul_one _).symm))
    have heq_in : chartEqWithExpr ext.1.1 ext.1.2.1 ext.1.2.2.1 ext.1.2.2.2 k
        (fun F => sumSqMinorsDel e ext.1.1 ext.1.2.2.2 ext.2 F) ∈ systemGMinusE e := by
      simp only [systemGMinusE, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact ⟨⟨S, hScard⟩, hS_in, k, rfl⟩
    exact (chart_GMinusE_valid_iff e ext.2 hF q (fun v => ⟨cv v, hcv v, hq v⟩) hQa hQd).1
      (hsol _ heq_in)
  · intro hrank eq heq
    simp only [systemGMinusE, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at heq
    rcases heq with ⟨⟨S, hS⟩, _, k, rfl⟩
    let ext := extract4 S hS
    by_cases hfr : IsProjFrame (lift1 P ext.1.1) (lift1 P ext.1.2.1)
        (lift1 P ext.1.2.2.1) (lift1 P ext.1.2.2.2)
    · obtain ⟨T0, hF0, _, _, _, _⟩ :=
        (eval_initFrame ext.1.1 ext.1.2.1 ext.1.2.2.1 ext.1.2.2.2 (lift1 P)).1 hfr
      have hF := shiftedFrame_aligned ext.1.1 ext.1.2.1 ext.1.2.2.1 ext.1.2.2.2
        (k.1 + 2) (by omega) (lift1 P) T0 hF0
      let T := T0 * shiftMat ((k.1 + 2 : ℕ) : ℝ)
      by_cases hhor : ∃ v0 : V, (T⁻¹ *ᵥ lift1 P v0) 2 = 0
      · rcases hhor with ⟨v0, hv0⟩
        let w0 := T⁻¹ *ᵥ lift1 P v0
        have hp0 : lift1 P v0 = (1 : ℝ) • (T *ᵥ ![w0 0, w0 1, 0]) := by
          have hw0 : ![w0 0, w0 1, 0] = w0 := by
            ext i; fin_cases i <;> simp [w0, hv0]
          rw [one_smul, hw0, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.2 hF.1), Matrix.one_mulVec]
        exact chartEqWithExpr_zero_of_horizon hF v0 (w0 0) (w0 1) 1 hp0
      · push Not at hhor
        let q : Placement ℝ := fun v =>
          ((T⁻¹ *ᵥ lift1 P v) 0 / (T⁻¹ *ᵥ lift1 P v) 2,
           (T⁻¹ *ᵥ lift1 P v) 1 / (T⁻¹ *ᵥ lift1 P v) 2)
        have haff : ∀ v : V, ∃ cv : ℝ, cv ≠ 0 ∧ lift1 P v = cv • (T *ᵥ ![(q v).1, (q v).2, 1]) := fun v => by
          refine ⟨(T⁻¹ *ᵥ lift1 P v) 2, hhor v, ?_⟩
          rw [← Matrix.mulVec_smul]
          have hvec : (T⁻¹ *ᵥ lift1 P v) 2 • ![(q v).1, (q v).2, 1] = T⁻¹ *ᵥ lift1 P v := by
            ext i; fin_cases i <;> simp [q, mul_div_cancel₀ _ (hhor v)]
          rw [hvec, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.2 hF.1), Matrix.one_mulVec]
        have hQa : q ext.1.1 = (0, 0) := by
          rcases hF.2.1 with ⟨cO, hcO, hOa⟩
          rcases (eval_initFrame ext.1.1 ext.1.2.1 ext.1.2.2.1 ext.1.2.2.2 (lift1 P)).1 hfr with
            ⟨_, _, ⟨z0, hz0, hOa2⟩, _, _, _⟩
          have h1 : T⁻¹ *ᵥ lift1 P ext.1.1 = (z0⁻¹ * cO) • ![0, 0, 1] := by
            have hO_eq : lift1 P ext.1.1 = (z0⁻¹ * cO) • (T *ᵥ ![0, 0, 1]) := by
              have : z0 • lift1 P ext.1.1 = cO • (T *ᵥ ![0, 0, 1]) := hOa2.symm.trans hOa
              calc lift1 P ext.1.1 = z0⁻¹ • (z0 • lift1 P ext.1.1) := by
                    rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
                _ = _ := by rw [this, smul_smul]
            rw [hO_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.2 hF.1), Matrix.one_mulVec]
          simp [q, h1]
        have hQd : q ext.1.2.2.2 = (1, 1) := by
          rcases hF.2.2.2.2 with ⟨cW, hcW, hWd⟩
          rcases (eval_initFrame ext.1.1 ext.1.2.1 ext.1.2.2.1 ext.1.2.2.2 (lift1 P)).1 hfr with
            ⟨_, _, _, _, _, ⟨z3, hz3, hWd2⟩⟩
          have h1 : T⁻¹ *ᵥ lift1 P ext.1.2.2.2 = (z3⁻¹ * cW) • ![1, 1, 1] := by
            have hW_eq : lift1 P ext.1.2.2.2 = (z3⁻¹ * cW) • (T *ᵥ ![1, 1, 1]) := by
              have : z3 • lift1 P ext.1.2.2.2 = cW • (T *ᵥ ![1, 1, 1]) := hWd2.symm.trans hWd
              calc lift1 P ext.1.2.2.2 = z3⁻¹ • (z3 • lift1 P ext.1.2.2.2) := by
                    rw [smul_smul, inv_mul_cancel₀ hz3, one_smul]
                _ = _ := by rw [this, smul_smul]
            rw [hW_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.2 hF.1), Matrix.one_mulVec]
          have hnz : z3⁻¹ * cW ≠ 0 := mul_ne_zero (inv_ne_zero hz3) hcW
          simp [q, h1, hnz]
        exact (chart_GMinusE_valid_iff e ext.2 hF q haff hQa hQd).2 hrank
    · exact chartEqWithExpr_zero_of_noFrame hfr

/-- **Frameless placements lie outside `U_locus` (Preprint 1, Section 5.3, p. 11)**:
    Using `Graph.oddCycle5` (`0-1-9-8-5-0`), every placement without a projective frame fails
    to have a unique full-support self-stress. -/
theorem no_frame_not_mem_U_locus {P : Placement ℝ}
    (hno : ¬ ∃ a b c d : V, IsProjFrame (lift1 P a) (lift1 P b) (lift1 P c) (lift1 P d)) :
    P ∉ U_locus := by
  classical
  intro hP
  -- First, `P` has no zero-length bars
  have hno_zero : ∀ e : E, P (edgeOf e).1 ≠ P (edgeOf e).2 := no_zero_length_bar_of_mem_U hP
  -- Next, not all points can be collinear (otherwise rank ≤ 9 < 16)
  have hnot_col : ¬ ∃ (a b c : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧ ∀ v : V, a * (P v).1 + b * (P v).2 + c = 0 := by
    rintro ⟨a, b, c, hab, hline⟩
    have hdir : ∀ u v : V, ∃ t : ℝ, (P u).1 - (P v).1 = t * (-b) ∧ (P u).2 - (P v).2 = t * a := by
      intro u v
      have hdiff : a * ((P u).1 - (P v).1) + b * ((P u).2 - (P v).2) = 0 := by
        linarith [hline u, hline v]
      rcases hab with ha | hb
      · refine ⟨((P u).2 - (P v).2) / a, ?_, by rw [div_mul_cancel₀ _ ha]⟩
        have : a * ((P u).1 - (P v).1) = -(b * ((P u).2 - (P v).2)) := by linarith
        field_simp [ha]; linarith
      · refine ⟨-((P u).1 - (P v).1) / b, by rw [neg_div, neg_mul_neg, div_mul_cancel₀ _ hb], ?_⟩
        have : b * ((P u).2 - (P v).2) = -(a * ((P u).1 - (P v).1)) := by linarith
        field_simp [hb]; linarith
    -- Every row of `rigidityMatrix P` lies in the 9D span of `vVec20 v (-b, a) - vVec20 0 (-b, a)` (`v ≠ 0`)
    let G9 : Finset (Fin 20 → ℝ) := (Finset.univ.erase (0 : V)).image fun v =>
      vVec20 v (-b, a) - vVec20 0 (-b, a)
    have hrow_sub : Submodule.span ℝ (Set.range (rigidityMatrix P).row) ≤
        Submodule.span ℝ (G9 : Set (Fin 20 → ℝ)) := by
      rw [Submodule.span_le]
      rintro _ ⟨e, rfl⟩
      rw [row_eq_vVec20_diff P e]
      rcases hdir (edgeFn e).1 (edgeFn e).2 with ⟨t, ht1, ht2⟩
      have h1 : P (edgeFn e).1 - P (edgeFn e).2 = (t * (-b), t * a) := Prod.ext ht1 ht2
      have h2 : P (edgeFn e).2 - P (edgeFn e).1 = (-t * (-b), -t * a) :=
        Prod.ext (by simp; linarith) (by simp; linarith)
      rw [h1, h2, vVec20_smul, vVec20_smul]
      have hrew : t • vVec20 (edgeFn e).1 (-b, a) + (-t) • vVec20 (edgeFn e).2 (-b, a) =
          t • (vVec20 (edgeFn e).1 (-b, a) - vVec20 0 (-b, a)) -
          t • (vVec20 (edgeFn e).2 (-b, a) - vVec20 0 (-b, a)) := by
        rw [neg_smul, smul_sub, smul_sub]; abel
      rw [hrew]
      have hmem : ∀ v : V, vVec20 v (-b, a) - vVec20 0 (-b, a) ∈
          Submodule.span ℝ (G9 : Set (Fin 20 → ℝ)) := fun v => by
        by_cases hv : v = 0
        · rw [hv, sub_self]; exact Submodule.zero_mem _
        · exact Submodule.subset_span (Finset.mem_image.2 ⟨v, Finset.mem_erase.2 ⟨hv, Finset.mem_univ v⟩, rfl⟩)
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hmem _)) (Submodule.smul_mem _ _ (hmem _))
    have hrank_le : (rigidityMatrix P).rank ≤ 9 := by
      rw [Matrix.rank_eq_finrank_span_row]
      have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range (rigidityMatrix P).row)) ≤
          Module.finrank ℝ (Submodule.span ℝ (G9 : Set (Fin 20 → ℝ))) := Submodule.finrank_mono hrow_sub
      have h2 : Module.finrank ℝ (Submodule.span ℝ (G9 : Set (Fin 20 → ℝ))) ≤ G9.card := by
        simpa [Fintype.card_coe] using finrank_span_le_card (R := ℝ) (G9 : Set (Fin 20 → ℝ))
      have h3 : G9.card ≤ (Finset.univ.erase (0 : V)).card := Finset.card_image_le
      have h4 : (Finset.univ.erase (0 : V)).card = 9 := by simp
      omega
    have h16 : (rigidityMatrix P).rank = 16 := hP.1
    omega
  -- By `no_frame_structure`, there is a line `L` (`a x + b y + c = 0`) and ONE off-line point `q`
  -- such that every vertex lies on `L` or at `q`, with `S = {v | P v = q}` nonempty
  obtain ⟨a, b, c, hab, q, hq_off, hall_Lq, hS_ne⟩ :
      ∃ (a b c : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧ ∃ q : ℝ × ℝ,
        a * q.1 + b * q.2 + c ≠ 0 ∧
        (∀ v : V, a * (P v).1 + b * (P v).2 + c = 0 ∨ P v = q) ∧
        (∃ v : V, P v = q) := by
    -- Pick 3 non-collinear points `v₁, v₂, v₃` (exist since `hnot_col`)
    have hex_tri : ∃ v₁ v₂ v₃ : V, det3 (lift1 P v₁) (lift1 P v₂) (lift1 P v₃) ≠ 0 := by
      by_contra hall_tri
      push Not at hall_tri
      apply hnot_col
      by_cases hsame : ∀ v : V, P v = P 0
      · exact ⟨1, 0, -(P 0).1, Or.inl one_ne_zero, fun v => by rw [hsame v]; ring⟩
      · push Not at hsame
        obtain ⟨v₁, hv₁⟩ := hsame
        let a := (P 0).2 - (P v₁).2
        let b := (P v₁).1 - (P 0).1
        let c := (P 0).1 * (P v₁).2 - (P v₁).1 * (P 0).2
        have hab' : a ≠ 0 ∨ b ≠ 0 := by
          by_contra h0; push Not at h0
          exact hv₁ (Prod.ext (by dsimp [b] at h0; linarith) (by dsimp [a] at h0; linarith))
        refine ⟨a, b, c, hab', fun v => ?_⟩
        have h0 := hall_tri 0 v₁ v
        rw [det3_lift1] at h0
        dsimp only [a, b, c]; linarith
    obtain ⟨v₁, v₂, v₃, htri⟩ := hex_tri
    -- Every fourth vertex `w` must lie on one of the 3 lines `v₁v₂`, `v₁v₃`, `v₂v₃` (else `(v₁,v₂,v₃,w)` is a frame!)
    have h4 : ∀ w : V, det3 (lift1 P v₁) (lift1 P v₂) (lift1 P w) = 0 ∨
        det3 (lift1 P v₁) (lift1 P v₃) (lift1 P w) = 0 ∨
        det3 (lift1 P v₂) (lift1 P v₃) (lift1 P w) = 0 := fun w => by
      by_contra h
      push Not at h
      exact hno ⟨v₁, v₂, v₃, w, htri, h.1, h.2.1, h.2.2⟩
    -- Helper: line through two distinct points `p, q`
    have line_of : ∀ (u w : V), P u ≠ P w →
        ∃ (a b c : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧
          ∀ z : V, a * (P z).1 + b * (P z).2 + c = det3 (lift1 P u) (lift1 P w) (lift1 P z) := by
      intro u w huw
      refine ⟨(P u).2 - (P w).2, (P w).1 - (P u).1, (P u).1 * (P w).2 - (P w).1 * (P u).2, ?_, fun z => ?_⟩
      · by_contra h0; push Not at h0
        exact huw (Prod.ext (by linarith) (by linarith))
      · rw [det3_lift1]; ring
    have hv12 : P v₁ ≠ P v₂ := fun h => htri (by rw [det3_lift1, h]; ring)
    have hv13 : P v₁ ≠ P v₃ := fun h => htri (by rw [det3_lift1, h]; ring)
    have hv23 : P v₂ ≠ P v₃ := fun h => htri (by rw [det3_lift1, h]; ring)
    -- If every vertex lies on `v₁v₂` or equals `v₃`, we are done; otherwise pick `w` off `v₁v₂` with `P w ≠ P v₃`
    by_cases hcase1 : ∀ w : V, det3 (lift1 P v₁) (lift1 P v₂) (lift1 P w) = 0 ∨ P w = P v₃
    · obtain ⟨a, b, c, hab', hline⟩ := line_of v₁ v₂ hv12
      exact ⟨a, b, c, hab', P v₃, by rw [hline]; exact htri,
        fun w => (hcase1 w).imp (fun h => by rw [hline]; exact h) id, ⟨v₃, rfl⟩⟩
    push Not at hcase1
    obtain ⟨w, hw12, hwn3⟩ := hcase1
    -- `w` lies on `v₁v₃` or `v₂v₃`, and `P w ≠ P v₃`
    have hcases_w : (det3 (lift1 P v₁) (lift1 P v₃) (lift1 P w) = 0 ∧ P w ≠ P v₁) ∨
        (det3 (lift1 P v₂) (lift1 P v₃) (lift1 P w) = 0 ∧ P w ≠ P v₂) := by
      rcases h4 w with h | h | h
      · exact absurd h hw12
      · refine Or.inl ⟨h, fun h1 => hw12 (by rw [det3_lift1, h1]; ring)⟩
      · refine Or.inr ⟨h, fun h2 => hw12 (by rw [det3_lift1, h2]; ring)⟩
    -- Helper: if `w` lies on line `u v` (`u, v, x` non-collinear) with `P w ≠ P u, P v`,
    -- then every vertex `z` lies on line `u v` or equals `P x`! (Else `(u, x, w, z)` or `(v, x, w, z)` is a frame!)
    have hsplit_from_3onLine : ∀ (u v x w' : V),
        det3 (lift1 P u) (lift1 P v) (lift1 P x) ≠ 0 →
        det3 (lift1 P u) (lift1 P v) (lift1 P w') = 0 →
        P w' ≠ P u → P w' ≠ P v →
        ∀ z : V, det3 (lift1 P u) (lift1 P v) (lift1 P z) = 0 ∨ P z = P x := by
      intro u v x w' huvx huvw hwu hwv z
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hzuv, hzx⟩
      -- Since `P u, P v, P w'` are 3 distinct points on line `uv` and `P x, P z` are distinct points off `uv`,
      -- at most one of `P u, P v, P w'` can lie on the line `xz`, so two of `{u, v, w'}` form a frame with `{x, z}`!
      have hdet_xz : ∀ p₁ p₂ : V, P p₁ ≠ P p₂ →
          det3 (lift1 P u) (lift1 P v) (lift1 P p₁) = 0 →
          det3 (lift1 P u) (lift1 P v) (lift1 P p₂) = 0 →
          det3 (lift1 P x) (lift1 P z) (lift1 P p₁) = 0 →
          det3 (lift1 P x) (lift1 P z) (lift1 P p₂) = 0 → False := by
        intro p₁ p₂ hp12 hp1_uv hp2_uv hp1_xz hp2_xz
        -- Two distinct points `p₁, p₂` lie on BOTH line `uv` and line `xz`, so the lines coincide ⇒ `z ∈ uv`!
        have huv_ne : P u ≠ P v := fun h => huvx (by rw [det3_lift1, h]; ring)
        have h1 : (P p₂).1 - (P p₁).1 ≠ 0 ∨ (P p₂).2 - (P p₁).2 ≠ 0 := by
          by_contra h0; push Not at h0
          exact hp12 (Prod.ext (by linarith) (by linarith))
        have hx_p1p2 : det3 (lift1 P p₁) (lift1 P p₂) (lift1 P x) = 0 := by
          have h1' : det3 (lift1 P x) (lift1 P z) (lift1 P p₁) = 0 := hp1_xz
          have h2' : det3 (lift1 P x) (lift1 P z) (lift1 P p₂) = 0 := hp2_xz
          have hxz_ne : (P z).1 - (P x).1 ≠ 0 ∨ (P z).2 - (P x).2 ≠ 0 := by
            by_contra h0; push Not at h0; exact hzx (Prod.ext (by linarith) (by linarith))
          rw [det3_lift1] at h1' h2' ⊢
          rcases hxz_ne with hx0 | hy0
          · have hmul : ((P z).1 - (P x).1) * (((P p₂).1 - (P p₁).1) * ((P x).2 - (P p₁).2) -
                ((P p₂).2 - (P p₁).2) * ((P x).1 - (P p₁).1)) = 0 := by
              linear_combination ((P p₁).1 - (P x).1) * h2' - ((P p₂).1 - (P x).1) * h1'
            exact (mul_eq_zero.1 hmul).resolve_left hx0
          · have hmul : ((P z).2 - (P x).2) * (((P p₂).1 - (P p₁).1) * ((P x).2 - (P p₁).2) -
                ((P p₂).2 - (P p₁).2) * ((P x).1 - (P p₁).1)) = 0 := by
              linear_combination ((P p₁).2 - (P x).2) * h2' - ((P p₂).2 - (P x).2) * h1'
            exact (mul_eq_zero.1 hmul).resolve_left hy0
        -- Similarly `p₁, p₂ ∈ uv` and `p₁ ≠ p₂` with `x ∈ p₁p₂` forces `x ∈ uv`, contradicting `huvx`!
        rw [det3_lift1] at hp1_uv hp2_uv hx_p1p2
        apply huvx
        rw [det3_lift1]
        rcases h1 with hdx | hdy
        · have hmul : ((P p₂).1 - (P p₁).1) * (((P v).1 - (P u).1) * ((P x).2 - (P u).2) -
              ((P v).2 - (P u).2) * ((P x).1 - (P u).1)) = 0 := by
            linear_combination ((P v).1 - (P u).1) * hx_p1p2 + ((P x).1 - (P p₁).1) * hp2_uv -
              ((P x).1 - (P p₂).1) * hp1_uv
          exact (mul_eq_zero.1 hmul).resolve_left hdx
        · have hmul : ((P p₂).2 - (P p₁).2) * (((P v).1 - (P u).1) * ((P x).2 - (P u).2) -
              ((P v).2 - (P u).2) * ((P x).1 - (P u).1)) = 0 := by
            linear_combination ((P v).2 - (P u).2) * hx_p1p2 + ((P x).2 - (P p₁).2) * hp2_uv -
              ((P x).2 - (P p₂).2) * hp1_uv
          exact (mul_eq_zero.1 hmul).resolve_left hdy
      have hsame_uv : ∀ p₁ p₂ : V, P p₁ ≠ P p₂ →
          det3 (lift1 P u) (lift1 P v) (lift1 P p₁) = 0 →
          det3 (lift1 P u) (lift1 P v) (lift1 P p₂) = 0 →
          ∀ y : V, det3 (lift1 P u) (lift1 P v) (lift1 P y) ≠ 0 →
            det3 (lift1 P p₁) (lift1 P p₂) (lift1 P y) ≠ 0 := by
        intro p₁ p₂ hp12 hp1 hp2 y hy h0
        have h1 : (P p₂).1 - (P p₁).1 ≠ 0 ∨ (P p₂).2 - (P p₁).2 ≠ 0 := by
          by_contra h; push Not at h; exact hp12 (Prod.ext (by linarith) (by linarith))
        rw [det3_lift1] at hp1 hp2 h0
        apply hy
        rw [det3_lift1]
        rcases h1 with hdx | hdy
        · have hmul : ((P p₂).1 - (P p₁).1) * (((P v).1 - (P u).1) * ((P y).2 - (P u).2) -
              ((P v).2 - (P u).2) * ((P y).1 - (P u).1)) = 0 := by
            linear_combination ((P v).1 - (P u).1) * h0 + ((P y).1 - (P p₁).1) * hp2 -
              ((P y).1 - (P p₂).1) * hp1
          exact (mul_eq_zero.1 hmul).resolve_left hdx
        · have hmul : ((P p₂).2 - (P p₁).2) * (((P v).1 - (P u).1) * ((P y).2 - (P u).2) -
              ((P v).2 - (P u).2) * ((P y).1 - (P u).1)) = 0 := by
            linear_combination ((P v).2 - (P u).2) * h0 + ((P y).2 - (P p₁).2) * hp2 -
              ((P y).2 - (P p₂).2) * hp1
          exact (mul_eq_zero.1 hmul).resolve_left hdy
      have huv_self_u : det3 (lift1 P u) (lift1 P v) (lift1 P u) = 0 := by
        rw [det3_lift1]; ring
      have huv_self_v : det3 (lift1 P u) (lift1 P v) (lift1 P v) = 0 := by
        rw [det3_lift1]; ring
      have huv_ne : P u ≠ P v := fun h => huvx (by rw [det3_lift1, h]; ring)
      -- Build a frame `(p₁, p₂, x, z)` from whichever pair `{p₁, p₂} ⊂ {u, v, w'}` avoids line `xz`
      have hmake_frame : ∀ p₁ p₂ : V, P p₁ ≠ P p₂ →
          det3 (lift1 P u) (lift1 P v) (lift1 P p₁) = 0 →
          det3 (lift1 P u) (lift1 P v) (lift1 P p₂) = 0 →
          det3 (lift1 P x) (lift1 P z) (lift1 P p₁) ≠ 0 →
          det3 (lift1 P x) (lift1 P z) (lift1 P p₂) ≠ 0 → False := by
        intro p₁ p₂ hp12 hp1 hp2 hx1 hx2
        refine hno ⟨p₁, p₂, x, z, hsame_uv p₁ p₂ hp12 hp1 hp2 x huvx,
          hsame_uv p₁ p₂ hp12 hp1 hp2 z hzuv, ?_, ?_⟩
        · intro h0; apply hx1; rw [det3_eq] at h0 ⊢; linarith
        · intro h0; apply hx2; rw [det3_eq] at h0 ⊢; linarith
      by_cases hu_xz : det3 (lift1 P x) (lift1 P z) (lift1 P u) = 0
      · have hv_xz : det3 (lift1 P x) (lift1 P z) (lift1 P v) ≠ 0 := fun hv0 =>
          hdet_xz u v huv_ne huv_self_u huv_self_v hu_xz hv0
        have hw_xz : det3 (lift1 P x) (lift1 P z) (lift1 P w') ≠ 0 := fun hw0 =>
          hdet_xz u w' hwu.symm huv_self_u huvw hu_xz hw0
        exact hmake_frame v w' hwv.symm huv_self_v huvw hv_xz hw_xz
      · by_cases hv_xz : det3 (lift1 P x) (lift1 P z) (lift1 P v) = 0
        · have hw_xz : det3 (lift1 P x) (lift1 P z) (lift1 P w') ≠ 0 := fun hw0 =>
            hdet_xz v w' hwv.symm huv_self_v huvw hv_xz hw0
          exact hmake_frame u w' hwu.symm huv_self_u huvw hu_xz hw_xz
        · exact hmake_frame u v huv_ne huv_self_u huv_self_v hu_xz hv_xz
    rcases hcases_w with ⟨hw13, hwn1⟩ | ⟨hw23, hwn2⟩
    · have htri' : det3 (lift1 P v₁) (lift1 P v₃) (lift1 P v₂) ≠ 0 := fun h0 =>
        htri (by rw [det3_eq] at h0 ⊢; linarith)
      have hall_z := hsplit_from_3onLine v₁ v₃ v₂ w htri' hw13 hwn1 hwn3
      obtain ⟨a, b, c, hab', hline⟩ := line_of v₁ v₃ hv13
      exact ⟨a, b, c, hab', P v₂, by rw [hline]; exact htri',
        fun z => (hall_z z).imp (fun h => by rw [hline]; exact h) id, ⟨v₂, rfl⟩⟩
    · have htri' : det3 (lift1 P v₂) (lift1 P v₃) (lift1 P v₁) ≠ 0 := fun h0 =>
        htri (by rw [det3_eq] at h0 ⊢; linarith)
      have hall_z := hsplit_from_3onLine v₂ v₃ v₁ w htri' hw23 hwn2 hwn3
      obtain ⟨a, b, c, hab', hline⟩ := line_of v₂ v₃ hv23
      exact ⟨a, b, c, hab', P v₁, by rw [hline]; exact htri',
        fun z => (hall_z z).imp (fun h => by rw [hline]; exact h) id, ⟨v₁, rfl⟩⟩
  -- Now split `E` into internal edges `E_L` (both endpoints on `L`) and crossing edges `E_X`
  let isS (v : V) : Prop := P v = q
  let _ : DecidablePred isS := fun v => Classical.dec (P v = q)
  have hnotS_onL : ∀ v : V, ¬ isS v → a * (P v).1 + b * (P v).2 + c = 0 := fun v h =>
    (hall_Lq v).resolve_right h
  have hno_SS : ∀ e : E, ¬ (isS (edgeOf e).1 ∧ isS (edgeOf e).2) := fun e ⟨h1, h2⟩ =>
    hno_zero e (h1.trans h2.symm)
  -- `E_X` is nonempty (any vertex `v ∈ S` has an incident edge)
  obtain ⟨vS, hvS⟩ := hS_ne
  have hex_EX : ∃ eX : E, isS (edgeOf eX).1 ∨ isS (edgeOf eX).2 := by
    have hdeg_pos : 0 < (incEdges vS).card := by
      have : ∀ v : V, 0 < (incEdges v).card := by decide
      exact this vS
    obtain ⟨eX, heX⟩ := Finset.card_pos.1 hdeg_pos
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
      beq_iff_eq] at heX
    rcases heX with h1 | h2
    · exact ⟨eX, Or.inl (by rw [h1]; exact hvS)⟩
    · exact ⟨eX, Or.inr (by rw [h2]; exact hvS)⟩
  -- `E_L` is nonempty (because `G` has the odd 5-cycle `0-1-9-8-5-0`, edges `0, 14, 16, 12, 8`!)
  have hex_EL : ∃ eL : E, ¬ isS (edgeOf eL).1 ∧ ¬ isS (edgeOf eL).2 := by
    by_contra hall_X
    push Not at hall_X
    have hbip : ∀ e : E, isS (edgeOf e).1 ↔ ¬ isS (edgeOf e).2 := fun e =>
      ⟨fun h1 h2 => hno_SS e ⟨h1, h2⟩, fun h2 => by by_contra h1; exact h2 (hall_X e h1)⟩
    have h01 : isS 0 ↔ ¬ isS 1 := hbip 0
    have h19 : isS 1 ↔ ¬ isS 9 := hbip 14
    have h89 : isS 8 ↔ ¬ isS 9 := hbip 16
    have h58 : isS 5 ↔ ¬ isS 8 := hbip 12
    have h05 : isS 0 ↔ ¬ isS 5 := hbip 8
    tauto
  -- On `P ∈ U_locus`, let `s` be the full-support stress; restricting `s` to `E_X` stays in `StressSpace P`!
  obtain ⟨s, hs, hfull, _⟩ := (U_locus_iff_unique_full_support P).1 hP
  let sX : E → ℝ := fun e => if isS (edgeOf e).1 ∨ isS (edgeOf e).2 then s e else 0
  have hsX_mem : sX ∈ StressSpace P := by
    have hseq := (mem_stressSpace_iff P s).1 hs
    rw [mem_stressSpace_iff]
    intro v
    by_cases hv : isS v
    · -- At `v ∈ S`, every incident edge is in `E_X`, so `sX` agrees with `s` on all incident edges
      constructor
      · have hsum_eq : (∑ e : E,
            if (edgeOf e).1 = v then sX e * ((P (edgeOf e).2).1 - (P v).1)
            else if (edgeOf e).2 = v then sX e * ((P (edgeOf e).1).1 - (P v).1)
            else 0) =
            ∑ e : E,
              if (edgeOf e).1 = v then s e * ((P (edgeOf e).2).1 - (P v).1)
              else if (edgeOf e).2 = v then s e * ((P (edgeOf e).1).1 - (P v).1)
              else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs with h1 h2
          · have : isS (edgeOf e).1 ∨ isS (edgeOf e).2 := Or.inl (h1.symm ▸ hv)
            simp [sX, this]
          · have : isS (edgeOf e).1 ∨ isS (edgeOf e).2 := Or.inr (h2.symm ▸ hv)
            simp [sX, this]
          · rfl
        rw [hsum_eq, (hseq v).1]
      · have hsum_eq : (∑ e : E,
            if (edgeOf e).1 = v then sX e * ((P (edgeOf e).2).2 - (P v).2)
            else if (edgeOf e).2 = v then sX e * ((P (edgeOf e).1).2 - (P v).2)
            else 0) =
            ∑ e : E,
              if (edgeOf e).1 = v then s e * ((P (edgeOf e).2).2 - (P v).2)
              else if (edgeOf e).2 = v then s e * ((P (edgeOf e).1).2 - (P v).2)
              else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs with h1 h2
          · have : isS (edgeOf e).1 ∨ isS (edgeOf e).2 := Or.inl (h1.symm ▸ hv)
            simp [sX, this]
          · have : isS (edgeOf e).1 ∨ isS (edgeOf e).2 := Or.inr (h2.symm ▸ hv)
            simp [sX, this]
          · rfl
        rw [hsum_eq, (hseq v).2]
    · -- At `v ∈ L`, dot the equilibrium equation with `(a, b)`: all `E_L` terms vanish, leaving
      -- `(∑_{e ∈ E_X, e ~ v} s e) * (a (q.1 - (P v).1) + b (q.2 - (P v).2)) = 0`!
      have hvL : a * (P v).1 + b * (P v).2 + c = 0 := hnotS_onL v hv
      have hq_diff : a * (q.1 - (P v).1) + b * (q.2 - (P v).2) ≠ 0 := fun h0 =>
        hq_off (by linarith)
      let sum_w : ℝ := ∑ e : E,
        if (edgeOf e).1 = v ∧ isS (edgeOf e).2 then s e
        else if (edgeOf e).2 = v ∧ isS (edgeOf e).1 then s e
        else 0
      have hdot_eq : sum_w * (a * (q.1 - (P v).1) + b * (q.2 - (P v).2)) = 0 := by
        have hcomb : a * (∑ e : E,
            if (edgeOf e).1 = v then s e * ((P (edgeOf e).2).1 - (P v).1)
            else if (edgeOf e).2 = v then s e * ((P (edgeOf e).1).1 - (P v).1)
            else 0) +
          b * (∑ e : E,
            if (edgeOf e).1 = v then s e * ((P (edgeOf e).2).2 - (P v).2)
            else if (edgeOf e).2 = v then s e * ((P (edgeOf e).1).2 - (P v).2)
            else 0) = 0 := by rw [(hseq v).1, (hseq v).2]; ring
        rw [← hcomb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h1 : (edgeOf e).1 = v
        · by_cases h2S : isS (edgeOf e).2
          · have h2eq : P (edgeOf e).2 = q := h2S
            simp only [h1, h2S, and_self, ↓reduceIte, h2eq]; ring
          · have h2L : a * (P (edgeOf e).2).1 + b * (P (edgeOf e).2).2 + c = 0 := hnotS_onL _ h2S
            have h12 : ¬ ((edgeOf e).2 = v) := fun h2 => edge_ne e (h1.trans h2.symm)
            simp only [h1, h2S, h12, and_false, false_and, ↓reduceIte, zero_mul]
            have hlin : a * ((P (edgeOf e).2).1 - (P v).1) + b * ((P (edgeOf e).2).2 - (P v).2) = 0 := by
              linarith
            linear_combination -s e * hlin
        · by_cases h2 : (edgeOf e).2 = v
          · by_cases h1S : isS (edgeOf e).1
            · have h1eq : P (edgeOf e).1 = q := h1S
              simp only [h1, h2, h1S, false_and, and_self, ↓reduceIte, h1eq]; ring
            · have h1L : a * (P (edgeOf e).1).1 + b * (P (edgeOf e).1).2 + c = 0 := hnotS_onL _ h1S
              simp only [h1, h2, h1S, false_and, and_false, ↓reduceIte, zero_mul]
              have hlin : a * ((P (edgeOf e).1).1 - (P v).1) + b * ((P (edgeOf e).1).2 - (P v).2) = 0 := by
                linarith
              linear_combination -s e * hlin
          · simp [h1, h2]
      have hsum_w0 : sum_w = 0 := (mul_eq_zero.1 hdot_eq).resolve_right hq_diff
      constructor
      · have hrew : (∑ e : E,
            if (edgeOf e).1 = v then sX e * ((P (edgeOf e).2).1 - (P v).1)
            else if (edgeOf e).2 = v then sX e * ((P (edgeOf e).1).1 - (P v).1)
            else 0) = sum_w * (q.1 - (P v).1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h1 : (edgeOf e).1 = v
          · have h2notv : (edgeOf e).2 ≠ v := fun h2 => edge_ne e (h1.trans h2.symm)
            by_cases h2S : isS (edgeOf e).2
            · have h2eq : P (edgeOf e).2 = q := h2S
              simp [sX, h1, hv, h2S, h2eq]
            · simp [sX, h1, hv, h2S, h2notv]
          · by_cases h2 : (edgeOf e).2 = v
            · by_cases h1S : isS (edgeOf e).1
              · have h1eq : P (edgeOf e).1 = q := h1S
                simp [sX, h1, h2, hv, h1S, h1eq]
              · simp [sX, h1, h2, hv, h1S]
            · simp [h1, h2]
        rw [hrew, hsum_w0, zero_mul]
      · have hrew : (∑ e : E,
            if (edgeOf e).1 = v then sX e * ((P (edgeOf e).2).2 - (P v).2)
            else if (edgeOf e).2 = v then sX e * ((P (edgeOf e).1).2 - (P v).2)
            else 0) = sum_w * (q.2 - (P v).2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h1 : (edgeOf e).1 = v
          · have h2notv : (edgeOf e).2 ≠ v := fun h2 => edge_ne e (h1.trans h2.symm)
            by_cases h2S : isS (edgeOf e).2
            · have h2eq : P (edgeOf e).2 = q := h2S
              simp [sX, h1, hv, h2S, h2eq]
            · simp [sX, h1, hv, h2S, h2notv]
          · by_cases h2 : (edgeOf e).2 = v
            · by_cases h1S : isS (edgeOf e).1
              · have h1eq : P (edgeOf e).1 = q := h1S
                simp [sX, h1, h2, hv, h1S, h1eq]
              · simp [sX, h1, h2, hv, h1S]
            · simp [h1, h2]
        rw [hrew, hsum_w0, zero_mul]
  -- `sX ∈ StressSpace P` vanishes on `eL ∈ E_L` but is nonzero on `eX ∈ E_X`: contradiction!
  obtain ⟨eL, heL1, heL2⟩ := hex_EL
  obtain ⟨eX, heX⟩ := hex_EX
  have hsX_eL : sX eL = 0 := by simp [sX, heL1, heL2]
  have hsX_0 : sX = 0 := (rank_del_eq_16_iff P eL).1 (hP.2 eL) sX hsX_mem hsX_eL
  have hsX_eX : sX eX = s eX := by simp [sX, heX]
  exact hfull eX (by rw [← hsX_eX, hsX_0]; rfl)

/-- **Boolean strong-equation test for `U_locus` (Preprint 1, Section 5.3, p. 11)**:
    `P ∈ U_locus` iff `P` satisfies the 2730-equation system for `G` (`system2730`) and fails
    each of the 17 systems `systemGMinusE e` (each of 2730 strong equations) for `G - e`. -/
theorem mem_U_locus_iff_boolean_strongEq (P : Placement ℝ) :
    P ∈ U_locus ↔
      P ∈ solutionSet system2730 ∧ ∀ e : E, P ∉ solutionSet (systemGMinusE e) := by
  by_cases hframe : ∃ a b c d : V, IsProjFrame (lift1 P a) (lift1 P b) (lift1 P c) (lift1 P d)
  · rw [system2730_iff_of_has_frame P hframe]
    have hsys : ∀ e : E, P ∉ solutionSet (systemGMinusE e) ↔ (rigidityMatrixDel P e).rank = 16 := fun e => by
      rw [systemGMinusE_iff_of_has_frame e P hframe]
      have hle : (rigidityMatrixDel P e).rank ≤ 16 := by
        simpa using Matrix.rank_le_card_height (rigidityMatrixDel P e)
      omega
    simp_rw [hsys]
    rw [U_locus_eq_gramAdj]
    simp only [Set.mem_ofPred_eq, det_gramMatrix_eq_zero_iff, gramAdj_diag_pos_iff]
  · have hnotU : P ∉ U_locus := no_frame_not_mem_U_locus hframe
    have hsol0 : P ∈ solutionSet (systemGMinusE 0) := by
      intro eq heq
      simp only [systemGMinusE, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at heq
      rcases heq with ⟨⟨S, hS⟩, _, k, rfl⟩
      let ext := extract4 S hS
      exact chartEqWithExpr_zero_of_noFrame
        (fun hf => hframe ⟨ext.1.1, ext.1.2.1, ext.1.2.2.1, ext.1.2.2.2, hf⟩)
    exact ⟨fun h => absurd h hnotU, fun ⟨_, hall⟩ => absurd hsol0 (hall 0)⟩

/-! ## Section 5: Remark 5.4, Remark 3.2 Strata Separation, and Master Theorem 1.1(2) -/

/-- Positive dilations preserve `U_locus` and remain in the same connected component (stratum). -/
theorem smul_mem_connectedComponentIn_U {P : Placement ℝ} (hP : P ∈ U_locus) {t : ℝ} (ht : 0 < t) :
    t • P ∈ connectedComponentIn U_locus P := by
  have hU_dil : ∀ r : ℝ, 0 < r → r • P ∈ U_locus := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    obtain ⟨s, hs, hfull, huniq⟩ := (U_locus_iff_unique_full_support P).1 hP
    have hR_smul : rigidityMatrix (r • P) = r • rigidityMatrix P := by
      ext e c
      simp only [rigidityMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, rigidityEntry,
        Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]
      split_ifs <;> ring
    have hS_eq : StressSpace (r • P) = StressSpace P := by
      ext u
      simp only [StressSpace, StressSpaceK, LinearMap.mem_ker, Matrix.mulVecLin_apply, hR_smul,
        Matrix.transpose_smul, Matrix.smul_mulVec]
      exact ⟨fun h => (smul_eq_zero.1 h).resolve_left hr0, fun h => by rw [h, smul_zero]⟩
    rw [U_locus_iff_unique_full_support]
    refine ⟨s, hS_eq.symm ▸ hs, hfull, fun u hu => huniq u (hS_eq ▸ hu)⟩
  let γ : ℝ → Placement ℝ := fun r => r • P
  have hconn_Ioi : IsConnected (Set.Ioi (0 : ℝ)) := isConnected_Ioi
  have himg_conn : IsConnected (γ '' Set.Ioi (0 : ℝ)) :=
    hconn_Ioi.image γ (continuous_id.smul continuous_const).continuousOn
  have hP_in : P ∈ γ '' Set.Ioi (0 : ℝ) := ⟨1, Set.mem_Ioi.2 zero_lt_one, one_smul ℝ P⟩
  have hsub : γ '' Set.Ioi (0 : ℝ) ⊆ U_locus := by rintro _ ⟨r, hr, rfl⟩; exact hU_dil r hr
  exact himg_conn.isPreconnected.subset_connectedComponentIn hP_in hsub ⟨t, ht, rfl⟩

/-- **Remark 5.4 (part 1)**: Positive dilations `t • P(20)` stay in the same stratum of `U_locus`
    and converge to the fully coincident placement `0 ∉ U_locus`, so `U_locus` is not closed. -/
theorem U_locus_not_closed_by_dilation :
    (∀ t : ℝ, 0 < t → t • P_family 20 ∈ connectedComponentIn U_locus (P_family 20)) ∧
    Filter.Tendsto (fun t : ℝ => t • P_family 20) (𝓝[>] (0 : ℝ)) (𝓝 (0 : Placement ℝ)) ∧
    (0 : Placement ℝ) ∉ U_locus ∧
    ¬ IsClosed U_locus := by
  have hdil : ∀ t : ℝ, 0 < t → t • P_family 20 ∈ connectedComponentIn U_locus (P_family 20) :=
    fun t ht => smul_mem_connectedComponentIn_U P20_mem_U_locus ht
  have htend : Filter.Tendsto (fun t : ℝ => t • P_family 20) (𝓝[>] (0 : ℝ)) (𝓝 (0 : Placement ℝ)) := by
    have hcont : Continuous (fun t : ℝ => t • P_family 20) := continuous_id.smul continuous_const
    have h0 := hcont.tendsto (0 : ℝ)
    rw [zero_smul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have h0_notU : (0 : Placement ℝ) ∉ U_locus := fun h0 =>
    no_zero_length_bar_of_mem_U h0 0 rfl
  refine ⟨hdil, htend, h0_notU, fun hcl => ?_⟩
  have h0_in : (0 : Placement ℝ) ∈ U_locus :=
    hcl.mem_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
      connectedComponentIn_subset U_locus _ (hdil t ht))
  exact h0_notU h0_in

/-- Helper: if `f` has positive (resp. negative) derivative at `x₀` and `f x₀ = 0`, then `f`
    changes sign across `x₀`. -/
private theorem sign_change_of_hasDerivAt {f : ℝ → ℝ} {x₀ d : ℝ}
    (hd : HasDerivAt f d x₀) (hf0 : f x₀ = 0) :
    (0 < d → ∃ δ > 0, (∀ x, x₀ - δ < x → x < x₀ → f x < 0) ∧
                      (∀ x, x₀ < x → x < x₀ + δ → 0 < f x)) ∧
    (d < 0 → ∃ δ > 0, (∀ x, x₀ - δ < x → x < x₀ → 0 < f x) ∧
                      (∀ x, x₀ < x → x < x₀ + δ → f x < 0)) := by
  have hslope0 : Filter.Tendsto (slope f x₀) (𝓝[≠] x₀) (𝓝 d) :=
    hasDerivAt_iff_tendsto_slope.1 hd
  have hsl : slope f x₀ = fun x => (f x - f x₀) / (x - x₀) :=
    funext fun x => slope_def_field f x₀ x
  rw [hsl, hf0] at hslope0
  have hslope : Filter.Tendsto (fun x => f x / (x - x₀)) (𝓝[≠] x₀) (𝓝 d) := by
    simpa only [sub_zero] using hslope0
  constructor
  · intro hd_pos
    have hev : ∀ᶠ x in 𝓝[≠] x₀, 0 < f x / (x - x₀) :=
      hslope.eventually (Ioi_mem_nhds hd_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hsub⟩ := hev
    refine ⟨δ, hδ, fun x hx1 hx2 => ?_, fun x hx1 hx2 => ?_⟩
    · have hne : x ≠ x₀ := ne_of_lt hx2
      have hdist : dist x x₀ < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      have hq : 0 < f x / (x - x₀) := hsub hdist hne
      have hneg : x - x₀ < 0 := by linarith
      have hmul := mul_neg_of_pos_of_neg hq hneg
      rwa [div_mul_cancel₀ _ (ne_of_lt hneg)] at hmul
    · have hne : x ≠ x₀ := ne_of_gt hx1
      have hdist : dist x x₀ < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      have hq : 0 < f x / (x - x₀) := hsub hdist hne
      have hpos : 0 < x - x₀ := by linarith
      have hmul := mul_pos hq hpos
      rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
  · intro hd_neg
    have hev : ∀ᶠ x in 𝓝[≠] x₀, f x / (x - x₀) < 0 :=
      hslope.eventually (Iio_mem_nhds hd_neg)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hsub⟩ := hev
    refine ⟨δ, hδ, fun x hx1 hx2 => ?_, fun x hx1 hx2 => ?_⟩
    · have hne : x ≠ x₀ := ne_of_lt hx2
      have hdist : dist x x₀ < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      have hq : f x / (x - x₀) < 0 := hsub hdist hne
      have hneg : x - x₀ < 0 := by linarith
      have hmul := mul_pos_of_neg_of_neg hq hneg
      rwa [div_mul_cancel₀ _ (ne_of_lt hneg)] at hmul
    · have hne : x ≠ x₀ := ne_of_gt hx1
      have hdist : dist x x₀ < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      have hq : f x / (x - x₀) < 0 := hsub hdist hne
      have hpos : 0 < x - x₀ := by linarith
      have hmul := mul_neg_of_neg_of_pos hq hpos
      rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul

/-- Near `m = 19` (`0 < |m - 19| < ε`), `P_family m` lies in `U_locus ∩ GPLocus`, the
    normalized sign on edge `12` (`58`) flips from `+` (`m < 19`) to `-` (`m > 19`), the two
    sides of `P(19)` lie in **distinct strata**, and `P(19)` belongs to the closure of BOTH
    strata (Remarks 3.2 & 5.4)! -/
theorem P_family_two_sides_distinct_strata :
    ∃ ε > 0,
      (∀ m : ℝ, 0 < |m - 19| → |m - 19| < ε →
        P_family m ∈ U_locus ∧ P_family m ∈ GPLocus) ∧
      (∀ m₁ m₂ : ℝ, 19 - ε < m₁ → m₁ < 19 → 19 < m₂ → m₂ < 19 + ε →
        normSign (P_family m₁) 12 = true ∧
        normSign (P_family m₂) 12 = false ∧
        connectedComponentIn U_locus (P_family m₁) ≠ connectedComponentIn U_locus (P_family m₂) ∧
        P_family 19 ∈ closure (connectedComponentIn U_locus (P_family m₁)) ∧
        P_family 19 ∈ closure (connectedComponentIn U_locus (P_family m₂))) := by
  obtain ⟨ε₁, hε₁, hgood⟩ := exists_eps_P_family_good
  have hrem := remark_3_2
  -- `normalizedCofStress 19 12 = 0` and `HasDerivAt ... (-36043/279628) 19` (`< 0`)
  have h12_0 : normalizedCofStress 19 12 = 0 := hrem.2.1 12 (by decide)
  have h12_d : HasDerivAt (fun m => normalizedCofStress m 12) (-36043 / 279628) 19 := by
    have hd := hrem.2.2.1 12
    have hval : (r19_deriv 12 : ℝ) = -36043 / 279628 := by
      have := hrem.2.2.2.1
      rw [hd.deriv] at this
      exact this
    rwa [hval] at hd
  obtain ⟨ε₂, hε₂, hpos_left, hneg_right⟩ :=
    (sign_change_of_hasDerivAt h12_d h12_0).2 (by norm_num)
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hmem_Ioo : ∀ m : ℝ, 0 < |m - 19| → |m - 19| < ε → m ∈ Set.Ioo (19 - ε₁) (19 + ε₁) \ {19} := by
    intro m hm0 hm_lt
    have hm1 : |m - 19| < ε₁ := lt_of_lt_of_le hm_lt (min_le_left _ _)
    have habs := abs_lt.1 hm1
    refine ⟨⟨by linarith only [habs.1], by linarith only [habs.2]⟩, ?_⟩
    intro h
    rw [Set.mem_singleton_iff] at h
    rw [h, sub_self, abs_zero] at hm0
    exact lt_irrefl 0 hm0
  have hmemU : ∀ m : ℝ, 0 < |m - 19| → |m - 19| < ε →
      P_family m ∈ U_locus ∧ P_family m ∈ GPLocus := by
    intro m hm0 hm_lt
    obtain ⟨hden, hGP, _, hcof_ne, _⟩ := hgood m (hmem_Ioo m hm0 hm_lt)
    have hF0 : evalF (P_family m) = 0 := evalF_P_family hden
    have hdel16 : ∀ e : E, (rigidityMatrixDel (P_family m) e).rank = 16 := fun e => by
      have hle : (rigidityMatrixDel (P_family m) e).rank ≤ 16 := by
        simpa using Matrix.rank_le_card_height (rigidityMatrixDel (P_family m) e)
      have hnotlt : ¬ (rigidityMatrixDel (P_family m) e).rank < 16 := fun hlt =>
        hcof_ne e (cofactorStress_eq_zero_of_rank_del_lt_16 hlt)
      omega
    have hU : P_family m ∈ U_locus := by
      rw [U_locus_eq_gramAdj]
      exact ⟨(det_gramMatrix_eq_zero_iff _).2 hF0, fun e => (gramAdj_diag_pos_iff _ e).2 (hdel16 e)⟩
    exact ⟨hU, hGP⟩
  -- Continuity of `P_family` on any point with `denom_m m ≠ 0`
  have hcont_at : ∀ m : ℝ, denom_m m ≠ 0 → ContinuousAt P_family m := fun m hden => by
    have ht_cont : ContinuousAt t_rat m := by
      have hnum : ContinuousAt (fun x : ℝ => 4565757 - 2127792 * x) m := by fun_prop
      have hden_c : ContinuousAt denom_m m := by unfold denom_m; fun_prop
      exact hnum.div hden_c hden
    rw [continuousAt_pi]
    intro v
    by_cases hv : v = 0
    · subst hv
      have heq : (fun x => P_family x 0) = fun x => (t_rat x, x * t_rat x) := by
        ext x <;> simp [P_family, P_with0_R]
      rw [heq]; exact ht_cont.prodMk (continuousAt_id.mul ht_cont)
    · have hvb : (v == 0) = false := beq_false_of_ne hv
      have heq : (fun x => P_family x v) = fun _ => (((CertData1.P_with0 0 0 v).1 : ℝ), ((CertData1.P_with0 0 0 v).2 : ℝ)) := by
        ext x <;> simp [P_family, P_with0_R, hvb]
      rw [heq]; exact continuousAt_const
  -- Relate `gramAdj (P_family m) 12 0` to `normalizedCofStress m 12`
  have hsign_rel : ∀ m : ℝ, 0 < |m - 19| → |m - 19| < ε →
      (0 < normalizedCofStress m 12 → normSign (P_family m) 12 = true) ∧
      (normalizedCofStress m 12 < 0 → normSign (P_family m) 12 = false) := by
    intro m hm0 hm_lt
    obtain ⟨hden, _, _, hcof_ne, _⟩ := hgood m (hmem_Ioo m hm0 hm_lt)
    have hF0 : evalF (P_family m) = 0 := evalF_P_family hden
    have hU := (hmemU m hm0 hm_lt).1
    have hs_mem : cofactorStress (P_family m) ∈ StressSpace (P_family m) :=
      cofactorStress_mem_stressSpace hF0
    have hs_ne : cofactorStress (P_family m) ≠ 0 := fun h => hcof_ne 0 (by simp [h])
    obtain ⟨c, hc_pos, hC⟩ := gramAdj_eq_pos_mul_outer hU hs_mem hs_ne
    have hC12 : gramAdj (P_family m) 12 0 =
        c * (cofactorStress (P_family m) 0 ^ 2) * normalizedCofStress m 12 := by
      rw [hC 12 0, normalizedCofStress]
      have h0 := hcof_ne 0
      field_simp [h0]
    have hfac_pos : 0 < c * (cofactorStress (P_family m) 0 ^ 2) :=
      mul_pos hc_pos (sq_pos_of_ne_zero (hcof_ne 0))
    constructor
    · intro hpos
      have hCpos : 0 < gramAdj (P_family m) 12 0 := by rw [hC12]; exact mul_pos hfac_pos hpos
      simp [normSign, hCpos]
    · intro hneg
      have hCneg : gramAdj (P_family m) 12 0 < 0 := by rw [hC12]; exact mul_neg_of_pos_of_neg hfac_pos hneg
      simp [normSign, not_lt.2 (le_of_lt hCneg)]
  refine ⟨ε, hε, hmemU, fun m₁ m₂ hm₁l hm₁r hm₂l hm₂r => ?_⟩
  have hm₁0 : 0 < |m₁ - 19| := abs_pos.2 (by linarith only [hm₁r])
  have hm₁lt : |m₁ - 19| < ε := abs_lt.2 ⟨by linarith only [hm₁l], by linarith only [hm₁r, hε]⟩
  have hm₂0 : 0 < |m₂ - 19| := abs_pos.2 (by linarith only [hm₂l])
  have hm₂lt : |m₂ - 19| < ε := abs_lt.2 ⟨by linarith only [hm₂l, hε], by linarith only [hm₂r]⟩
  have hmin2 : ε ≤ ε₂ := min_le_right ε₁ ε₂
  have hs1 : normSign (P_family m₁) 12 = true :=
    (hsign_rel m₁ hm₁0 hm₁lt).1 (hpos_left m₁ (by linarith only [hm₁l, hmin2]) hm₁r)
  have hs2 : normSign (P_family m₂) 12 = false :=
    (hsign_rel m₂ hm₂0 hm₂lt).2 (hneg_right m₂ hm₂l (by linarith only [hm₂r, hmin2]))
  have hU1 := (hmemU m₁ hm₁0 hm₁lt).1
  have hU2 := (hmemU m₂ hm₂0 hm₂lt).1
  have hne_cc : connectedComponentIn U_locus (P_family m₁) ≠ connectedComponentIn U_locus (P_family m₂) := by
    intro heq
    have h2_in_1 : P_family m₂ ∈ connectedComponentIn U_locus (P_family m₁) := by
      rw [heq]; exact mem_connectedComponentIn hU2
    have hsame := normSign_const_on_connected (isConnected_connectedComponentIn_iff.2 hU1)
      (connectedComponentIn_subset U_locus _) (mem_connectedComponentIn hU1) h2_in_1
    have h12 := congrFun hsame 12
    rw [hs1, hs2] at h12
    exact Bool.noConfusion h12
  have hleft_sub : P_family '' Set.Ioo (19 - ε) 19 ⊆ connectedComponentIn U_locus (P_family m₁) := by
    have hconn : IsConnected (P_family '' Set.Ioo (19 - ε) 19) :=
      (isConnected_Ioo (by linarith)).image P_family fun m hm =>
        (hcont_at m (hgood m (hmem_Ioo m (abs_pos.2 (by linarith [hm.2]))
          (abs_lt.2 ⟨by linarith [hm.1], by linarith [hm.2, hε]⟩))).1).continuousWithinAt
    have hsubU : P_family '' Set.Ioo (19 - ε) 19 ⊆ U_locus := by
      rintro _ ⟨m, hm, rfl⟩
      exact (hmemU m (abs_pos.2 (by linarith [hm.2]))
        (abs_lt.2 ⟨by linarith [hm.1], by linarith [hm.2, hε]⟩)).1
    exact hconn.isPreconnected.subset_connectedComponentIn ⟨m₁, ⟨hm₁l, hm₁r⟩, rfl⟩ hsubU
  have hright_sub : P_family '' Set.Ioo 19 (19 + ε) ⊆ connectedComponentIn U_locus (P_family m₂) := by
    have hconn : IsConnected (P_family '' Set.Ioo 19 (19 + ε)) :=
      (isConnected_Ioo (by linarith)).image P_family fun m hm =>
        (hcont_at m (hgood m (hmem_Ioo m (abs_pos.2 (by linarith [hm.1]))
          (abs_lt.2 ⟨by linarith [hm.1, hε], by linarith [hm.2]⟩))).1).continuousWithinAt
    have hsubU : P_family '' Set.Ioo 19 (19 + ε) ⊆ U_locus := by
      rintro _ ⟨m, hm, rfl⟩
      exact (hmemU m (abs_pos.2 (by linarith [hm.1]))
        (abs_lt.2 ⟨by linarith [hm.1, hε], by linarith [hm.2]⟩)).1
    exact hconn.isPreconnected.subset_connectedComponentIn ⟨m₂, ⟨hm₂l, hm₂r⟩, rfl⟩ hsubU
  have hcl1 : P_family 19 ∈ closure (connectedComponentIn U_locus (P_family m₁)) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨η, hη, hη_sub⟩ := Metric.continuousAt_iff.1 continuousAt_P_family_19 δ hδ
    let m : ℝ := 19 - min (ε / 2) (η / 2)
    have hmin_pos : 0 < min (ε / 2) (η / 2) := lt_min (half_pos hε) (half_pos hη)
    have hm_in : m ∈ Set.Ioo (19 - ε) 19 :=
      ⟨by dsimp [m]; linarith [min_le_left (ε / 2) (η / 2)], by dsimp [m]; linarith⟩
    have hm_dist : dist m 19 < η := by
      rw [Real.dist_eq, show m - 19 = -min (ε / 2) (η / 2) by dsimp [m]; ring, abs_neg,
        abs_of_pos hmin_pos]
      linarith [min_le_right (ε / 2) (η / 2)]
    refine ⟨P_family m, hleft_sub ⟨m, hm_in, rfl⟩, ?_⟩
    rw [dist_comm]; exact hη_sub hm_dist
  have hcl2 : P_family 19 ∈ closure (connectedComponentIn U_locus (P_family m₂)) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨η, hη, hη_sub⟩ := Metric.continuousAt_iff.1 continuousAt_P_family_19 δ hδ
    let m : ℝ := 19 + min (ε / 2) (η / 2)
    have hmin_pos : 0 < min (ε / 2) (η / 2) := lt_min (half_pos hε) (half_pos hη)
    have hm_in : m ∈ Set.Ioo 19 (19 + ε) :=
      ⟨by dsimp [m]; linarith, by dsimp [m]; linarith [min_le_left (ε / 2) (η / 2)]⟩
    have hm_dist : dist m 19 < η := by
      rw [Real.dist_eq, show m - 19 = min (ε / 2) (η / 2) by dsimp [m]; ring, abs_of_pos hmin_pos]
      linarith [min_le_right (ε / 2) (η / 2)]
    refine ⟨P_family m, hright_sub ⟨m, hm_in, rfl⟩, ?_⟩
    rw [dist_comm]; exact hη_sub hm_dist
  exact ⟨hs1, hs2, hne_cc, hcl1, hcl2⟩

/-- **Remark 5.4 (part 2)**: `U_locus` is NOT relatively closed in `GPLocus ∩ Smooth(F = 0)`,
    and cannot be written as any finite union of solution sets of strong geometric equation
    systems (finite or arbitrary/infinite, by Lemma 2.1). -/
theorem U_locus_not_relClosed_in_GP_smooth :
    P_family 19 ∈ GPLocus ∧
    evalF (P_family 19) = 0 ∧
    fderiv ℝ (fun Q : Placement ℝ => evalF Q) (P_family 19) ≠ 0 ∧
    P_family 19 ∉ U_locus ∧
    P_family 19 ∈ closure (U_locus ∩ GPLocus) ∧
    (¬ ∃ (C : Set (Placement ℝ)), IsClosed C ∧
      U_locus ∩ GPLocus = C ∩ (GPLocus ∩ {Q | evalF Q = 0 ∧ fderiv ℝ (fun R => evalF R) Q ≠ 0})) ∧
    (∀ {ι : Type*} [Finite ι] (sys : ι → StrongSystem), U_locus ≠ ⋃ i, solutionSet (sys i)) ∧
    (∀ {ι : Type*} [Finite ι] (sys : ι → Set StrongEq), U_locus ≠ ⋃ i, solutionSetOf (sys i)) := by
  have h19_GP : P_family 19 ∈ GPLocus := P19_inGeneralPosition
  have h19_F0 : evalF (P_family 19) = 0 := evalF_P_family (by norm_num [denom_m])
  have h19_sm : fderiv ℝ (fun Q : Placement ℝ => evalF Q) (P_family 19) ≠ 0 := remark_3_1
  have h19_notU : P_family 19 ∉ U_locus := by
    intro hU
    obtain ⟨s, hs, hfull, _⟩ := (U_locus_iff_unique_full_support _).1 hU
    exact hfull 12 (P19_stress_vanishes_last5 hs (e := 12) (by decide))
  obtain ⟨ε, hε, hmemU, _⟩ := P_family_two_sides_distinct_strata
  have h19_cl : P_family 19 ∈ closure (U_locus ∩ GPLocus) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hcont := continuousAt_P_family_19
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨η, hη, hη_sub⟩ := hcont δ hδ
    let m : ℝ := 19 + min (ε / 2) (η / 2)
    have hm_gt : 19 < m := by dsimp [m]; linarith [lt_min (half_pos hε) (half_pos hη)]
    have hm0 : 0 < |m - 19| := abs_pos.2 (by linarith)
    have hm_lt_ε : |m - 19| < ε := by
      rw [abs_of_pos (by linarith)]; dsimp [m]; linarith [min_le_left (ε / 2) (η / 2)]
    have hm_lt_η : dist m 19 < η := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; dsimp [m]; linarith [min_le_right (ε / 2) (η / 2)]
    refine ⟨P_family m, hmemU m hm0 hm_lt_ε, ?_⟩
    rw [dist_comm]
    exact hη_sub hm_lt_η
  refine ⟨h19_GP, h19_F0, h19_sm, h19_notU, h19_cl, ?_, ?_, ?_⟩
  · rintro ⟨C, hC_closed, hC_eq⟩
    have hsub : U_locus ∩ GPLocus ⊆ C := fun Q hQ => by rw [hC_eq] at hQ; exact hQ.1
    have h19_C : P_family 19 ∈ C := hC_closed.closure_subset_iff.2 hsub h19_cl
    have h19_in : P_family 19 ∈ U_locus ∩ GPLocus := by
      rw [hC_eq]; exact ⟨h19_C, h19_GP, h19_F0, h19_sm⟩
    exact h19_notU h19_in.1
  · intro ι _ sys heq
    have hcl : IsClosed U_locus := heq ▸ isClosed_iUnion_solutionSet sys
    exact U_locus_not_closed_by_dilation.2.2.2 hcl
  · intro ι _ sys heq
    have hcl : IsClosed U_locus := heq ▸ isClosed_iUnion_solutionSetOf sys
    exact U_locus_not_closed_by_dilation.2.2.2 hcl

/-- **Theorem 1.1(2) (Preprint 1, Section 1.2 & Section 5)**:
    Complete formalization of the codimension-one self-stress strata classification:
    1. Both the homogeneous pure condition `Fh` and its affine specialization `F` are absolutely
       irreducible over `ℂ` and `ℝ` (`Lemma 5.1`);
    2. `U_locus` is nonempty (`P(20) ∈ U_locus`), smooth (`Lemma 5.3`), relatively open in
       `{evalF = 0}`, locally a `C^ω` 19-dimensional graph, and cut out by Eq. (5.1)
       `{det(R Rᵀ) = 0, C_{ee} > 0 ∀ e}`;
    3. Every stratum meeting `U_locus` is a connected component of `U_locus` (equivalently of `U_σ`),
       and conversely every connected component of `U_locus` is a 19-dimensional smooth stratum;
    4. Every stratum outside `{evalF = 0}` is open (dimension 20), and `{evalF = 0} \ U_locus`
       has codimension `≥ 2` in every coordinate projection (including on `Sing(F = 0)`);
    5. `U_locus` is cut out by the Boolean combination of strong incidence tests
       `system2730` and `¬ systemGMinusE e` (`∀ e`). -/
theorem theorem_1_1_part2 :
    Irreducible (Fh_K ℂ) ∧
    Irreducible (F_K ℂ) ∧
    Irreducible (F_K ℝ) ∧
    P_family 20 ∈ U_locus ∧
    U_locus = {P | (gramMatrix P).det = 0 ∧ ∀ e : E, 0 < gramAdj P e e} ∧
    (∀ P ∈ U_locus, fderiv ℝ (fun Q : Placement ℝ => evalF Q) P ≠ 0) ∧
    (∀ P ∈ U_locus, IsStratum (connectedComponentIn U_locus P)) ∧
    (∀ S : Set (Placement ℝ), IsStratum S → ∀ P ∈ S, P ∈ U_locus → S = connectedComponentIn U_locus P) ∧
    (∀ (σ : E → Bool) (P : Placement ℝ), P ∈ signClass σ →
      connectedComponentIn (signClass σ) P = connectedComponentIn U_locus P) ∧
    (∀ P : Placement ℝ, P ∈ U_locus ↔
      P ∈ solutionSet system2730 ∧ ∀ e : E, P ∉ solutionSet (systemGMinusE e)) :=
  ⟨Fh_ℂ_irreducible, F_ℂ_irreducible, F_ℝ_irreducible, P20_mem_U_locus, U_locus_eq_gramAdj,
    fun _ hP => lemma_5_3_smooth_on_U hP,
    fun _ hP => isStratum_connectedComponentIn_U hP,
    fun _ hS _ hPS hPU => isStratum_eq_connectedComponentIn_U hS hPS hPU,
    fun _ _ hP => connectedComponentIn_signClass_eq hP,
    mem_U_locus_iff_boolean_strongEq⟩

end Karpenkov.Strata
