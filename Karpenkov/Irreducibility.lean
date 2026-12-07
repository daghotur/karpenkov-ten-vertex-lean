import Karpenkov.Counterexample
import Karpenkov.CertData2
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Basic.Complex.Basic

/-!
# Irreducibility of the Pure Condition `F` and Its Multihomogenization `Fh` (Lemma 5.1)

Nullstellensatz-free algebraic proof of Lemma 5.1 of Preprint 1 over ANY field `K` of characteristic `0`
(in particular `ℂ`, `ℝ`, and `ℚ`):
1. `totalDegree_mul_eq`, `homogeneous_of_mul_homogeneous`, and unified block-degree/homogeneity helpers.
2. `smooth_conic_irreducible`: a bivariate quadratic with nonvanishing symmetric 3×3 determinant is irreducible.
3. `H_polyK_irreducible`: specializing the 4 anchors `{1, 3, 5, 7}` to the unit square `(0,0),(1,0),(1,1),(0,1)`
   yields an irreducible polynomial `H` in the 12 remaining coordinates (certified by Table 2's 6 smooth conic
   determinants and 5 mixed 2×2 minors mod `q = 1000003` in `CertData2`).
4. `Hh_polyK_irreducible`: its multihomogenization `Hh` in `(Fin 6 × Fin 3)` is irreducible over any char-0 field.
5. Explicit polynomial projective frame `T_num ∈ M₃(R_anc)` over `R_anc = K[p₁, p₃, p₅, p₇]` with `det T_num = D_anc`
   giving `Fh(p_anc; T_num · w) = D_anc^5 · Hh(w)` via `Fh_gl3_covariance`.
6. Lifting to `FractionRing R_anc`, UFD divisibility `a ∣ D_anc^5`, irreducibility of each anchor 3×3 determinant
   `Δ_{ijk}` via `MvPolynomial.irreducible_mul_X_add`, and refutation of every `Δ_{ijk} ∣ Fh` by Table 3
   (`CertData1.table3_*_det`) prove `Fh_K_irreducible`.
7. Dehomogenization yields `F_K_irreducible`, hence `Fh_ℂ_irreducible`, `F_ℂ_irreducible`, and `F_ℝ_irreducible`.
-/

namespace Karpenkov.Irreducibility

open Karpenkov.Graph Karpenkov.MatrixCert Karpenkov.CertData1 Karpenkov.CertData2
open Karpenkov.Rigidity Karpenkov.StrongEquations Karpenkov.Counterexample
open MvPolynomial
open scoped Matrix

/-! ## Section 1: Degree Additivity, Homogeneity of Factors, Unified Block-Splitting, and Smooth Conics -/

private theorem det_of_3x3 {R : Type*} [CommRing R] (a b c d e f g h i : R) :
    (Matrix.of ![![a, b, c], ![d, e, f], ![g, h, i]]).det =
      a * e * i - a * f * h - b * d * i + b * f * g + c * d * h - c * e * g := by
  rw [Matrix.det_fin_three]
  dsimp only [Matrix.of_apply]
  change a * e * i - a * f * h - b * d * i + b * f * g + c * d * h - c * e * g = _
  rfl

section MvPolyHelpers

variable {σ : Type*} {R : Type*} [CommRing R] [IsDomain R]

private theorem finsupp_degree_eq_sum_fintype {α : Type*} [Fintype α] (m : α →₀ ℕ) :
    m.degree = ∑ i : α, m i := by
  change (∑ i ∈ m.support, m i) = ∑ i : α, m i
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.1 hi

private theorem finsupp_sum_eq_degree (m : σ →₀ ℕ) :
    (m.sum fun _ e => e) = m.degree := rfl

private theorem coeff_zero_eq {σ R : Type*} [CommSemiring R] (m : σ →₀ ℕ) :
    (0 : MvPolynomial σ R).coeff m = 0 := rfl

private theorem finsupp_weight_one (m : σ →₀ ℕ) :
    Finsupp.weight 1 m = m.degree := by
  simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one]
  rfl

omit [IsDomain R] in
private theorem homogeneousComponent_ne_zero_of_mem_support {p : MvPolynomial σ R}
    {m : σ →₀ ℕ} (hm : m ∈ p.support) :
    homogeneousComponent m.degree p ≠ 0 := by
  intro h0
  have hc := congr_arg (fun q : MvPolynomial σ R => q.coeff m) h0
  simp only [coeff_homogeneousComponent, ↓reduceIte] at hc
  exact (mem_support_iff.1 hm) hc

omit [IsDomain R] in
private theorem homogeneousComponent_totalDegree_ne_zero {p : MvPolynomial σ R} (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  have hne : p.support.Nonempty := support_nonempty.2 hp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup p.support hne (fun m : σ →₀ ℕ => m.degree)
  have hdeg : p.totalDegree = m.degree := by
    rw [totalDegree]; exact hmax
  rw [hdeg]
  exact homogeneousComponent_ne_zero_of_mem_support hm

omit [IsDomain R] in
private theorem homogeneousComponent_mul_top {A B : MvPolynomial σ R} :
    homogeneousComponent (A.totalDegree + B.totalDegree) (A * B) =
      homogeneousComponent A.totalDegree A * homogeneousComponent B.totalDegree B := by
  conv_lhs =>
    arg 2
    rw [← sum_homogeneousComponent A, ← sum_homogeneousComponent B, Finset.sum_mul_sum]
  rw [map_sum]
  rw [Finset.sum_eq_single A.totalDegree]
  · rw [map_sum, Finset.sum_eq_single B.totalDegree]
    · exact homogeneousComponent_eq_self
        (IsHomogeneous.mul (homogeneousComponent_isHomogeneous A.totalDegree A)
          (homogeneousComponent_isHomogeneous B.totalDegree B))
    · intro j hj hne
      have hlt : A.totalDegree + j < A.totalDegree + B.totalDegree := by
        have := Finset.mem_range.1 hj; omega
      ext m
      simp only [coeff_homogeneousComponent]
      split_ifs with hdeg
      · exact (IsHomogeneous.mul (homogeneousComponent_isHomogeneous A.totalDegree A)
          (homogeneousComponent_isHomogeneous j B)).coeff_eq_zero (by omega)
      · rfl
    · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hnot
  · intro i hi hne
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hi' := Finset.mem_range.1 hi
    have hj' := Finset.mem_range.1 hj
    have hlt : i + j < A.totalDegree + B.totalDegree := by omega
    ext m
    simp only [coeff_homogeneousComponent]
    split_ifs with hdeg
    · exact (IsHomogeneous.mul (homogeneousComponent_isHomogeneous i A)
        (homogeneousComponent_isHomogeneous j B)).coeff_eq_zero (by omega)
    · rfl
  · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hnot

/-- Over any integral domain, `totalDegree (A * B) = totalDegree A + totalDegree B` for `A, B ≠ 0`. -/
theorem totalDegree_mul_eq {A B : MvPolynomial σ R} (hA : A ≠ 0) (hB : B ≠ 0) :
    (A * B).totalDegree = A.totalDegree + B.totalDegree := by
  apply le_antisymm (totalDegree_mul A B)
  have htop : homogeneousComponent (A.totalDegree + B.totalDegree) (A * B) ≠ 0 := by
    rw [homogeneousComponent_mul_top]
    exact mul_ne_zero (homogeneousComponent_totalDegree_ne_zero hA)
      (homogeneousComponent_totalDegree_ne_zero hB)
  by_contra hlt
  push Not at hlt
  exact htop (homogeneousComponent_eq_zero (A.totalDegree + B.totalDegree) (A * B) hlt)

/-- If `A * B` is homogeneous of degree `d` over an integral domain and `A, B ≠ 0`,
    then both `A` and `B` are homogeneous. -/
theorem homogeneous_of_mul_homogeneous {A B : MvPolynomial σ R} {d : ℕ}
    (hAB : (A * B).IsHomogeneous d) (hA : A ≠ 0) (hB : B ≠ 0) :
    A.IsHomogeneous A.totalDegree ∧ B.IsHomogeneous B.totalDegree := by
  obtain ⟨mA, hmA, hminA⟩ := Finset.exists_min_image A.support (fun m : σ →₀ ℕ => m.degree)
    (support_nonempty.2 hA)
  obtain ⟨mB, hmB, hminB⟩ := Finset.exists_min_image B.support (fun m : σ →₀ ℕ => m.degree)
    (support_nonempty.2 hB)
  have hcomp_lo : homogeneousComponent (mA.degree + mB.degree) (A * B) =
      homogeneousComponent mA.degree A * homogeneousComponent mB.degree B := by
    conv_lhs =>
      arg 2
      rw [← sum_homogeneousComponent A, ← sum_homogeneousComponent B, Finset.sum_mul_sum]
    rw [map_sum]
    have hzero_ltA : ∀ i < mA.degree, homogeneousComponent i A = 0 := fun i hi => by
      ext m; simp only [coeff_homogeneousComponent]
      split_ifs with hdeg
      · by_contra hc
        have := hminA m (mem_support_iff.2 hc)
        omega
      · rfl
    have hzero_ltB : ∀ j < mB.degree, homogeneousComponent j B = 0 := fun j hj => by
      ext m; simp only [coeff_homogeneousComponent]
      split_ifs with hdeg
      · by_contra hc
        have := hminB m (mem_support_iff.2 hc)
        omega
      · rfl
    have hmemA : mA.degree ∈ Finset.range (A.totalDegree + 1) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (le_totalDegree hmA))
    have hmemB : mB.degree ∈ Finset.range (B.totalDegree + 1) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (le_totalDegree hmB))
    rw [Finset.sum_eq_single mA.degree]
    · rw [map_sum, Finset.sum_eq_single mB.degree]
      · exact homogeneousComponent_eq_self
          (IsHomogeneous.mul (homogeneousComponent_isHomogeneous mA.degree A)
            (homogeneousComponent_isHomogeneous mB.degree B))
      · intro j _ hne
        by_cases hlt : j < mB.degree
        · simp [hzero_ltB j hlt]
        · have hgt : mA.degree + mB.degree < mA.degree + j := by omega
          ext m; simp only [coeff_homogeneousComponent]
          split_ifs with hdeg
          · exact (IsHomogeneous.mul (homogeneousComponent_isHomogeneous mA.degree A)
              (homogeneousComponent_isHomogeneous j B)).coeff_eq_zero (by omega)
          · rfl
      · intro hnot; exact absurd hmemB hnot
    · intro i _ hne
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hltA : i < mA.degree
      · simp [hzero_ltA i hltA]
      · by_cases hltB : j < mB.degree
        · simp [hzero_ltB j hltB]
        · have hgt : mA.degree + mB.degree < i + j := by omega
          ext m; simp only [coeff_homogeneousComponent]
          split_ifs with hdeg
          · exact (IsHomogeneous.mul (homogeneousComponent_isHomogeneous i A)
              (homogeneousComponent_isHomogeneous j B)).coeff_eq_zero (by omega)
          · rfl
    · intro hnot; exact absurd hmemA hnot
  have hlo_ne : homogeneousComponent (mA.degree + mB.degree) (A * B) ≠ 0 := by
    rw [hcomp_lo]
    exact mul_ne_zero (homogeneousComponent_ne_zero_of_mem_support hmA)
      (homogeneousComponent_ne_zero_of_mem_support hmB)
  have hlo_eq : mA.degree + mB.degree = d := by
    by_contra hne
    apply hlo_ne
    ext m; simp only [coeff_homogeneousComponent]
    split_ifs with hdeg
    · exact hAB.coeff_eq_zero (by omega)
    · rfl
  have hhi_eq : A.totalDegree + B.totalDegree = d := by
    rw [← totalDegree_mul_eq hA hB]
    exact hAB.totalDegree (mul_ne_zero hA hB)
  have hleA : mA.degree ≤ A.totalDegree := le_totalDegree hmA
  have hleB : mB.degree ≤ B.totalDegree := le_totalDegree hmB
  have heqA : mA.degree = A.totalDegree := by omega
  have heqB : mB.degree = B.totalDegree := by omega
  constructor
  · intro m hm
    have h1 : mA.degree ≤ m.degree := hminA m (mem_support_iff.2 hm)
    have h2 : m.degree ≤ A.totalDegree := le_totalDegree (mem_support_iff.2 hm)
    rw [finsupp_weight_one]
    omega
  · intro m hm
    have h1 : mB.degree ≤ m.degree := hminB m (mem_support_iff.2 hm)
    have h2 : m.degree ≤ B.totalDegree := le_totalDegree (mem_support_iff.2 hm)
    rw [finsupp_weight_one]
    omega

end MvPolyHelpers

/-! ### Unified Block Splitting for `MvPolynomial (ι × τ) K` -/

section BlockSplit

variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
variable (K : Type*) [Field K]

private def splitBlockEquiv (i₀ : ι) : ι × τ ≃ τ ⊕ ({j : ι // j ≠ i₀} × τ) where
  toFun p := if h : p.1 = i₀ then Sum.inl p.2 else Sum.inr (⟨p.1, h⟩, p.2)
  invFun
    | Sum.inl c => (i₀, c)
    | Sum.inr ⟨⟨j, _⟩, c⟩ => (j, c)
  left_inv p := by
    rcases p with ⟨j, c⟩
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv x := by
    rcases x with c | ⟨⟨j, hj⟩, c⟩
    · simp
    · simp [hj]

private noncomputable def splitBlockAlgEquiv (i₀ : ι) :
    MvPolynomial (ι × τ) K ≃ₐ[K] MvPolynomial τ (MvPolynomial ({j : ι // j ≠ i₀} × τ) K) :=
  (renameEquiv K (splitBlockEquiv i₀)).trans (sumAlgEquiv K τ ({j : ι // j ≠ i₀} × τ))

private theorem coeff_splitBlockAlgEquiv (i₀ : ι) (P : MvPolynomial (ι × τ) K)
    (d : τ →₀ ℕ) (m' : {j : ι // j ≠ i₀} × τ →₀ ℕ) :
    ((splitBlockAlgEquiv K i₀ P).coeff d).coeff m' =
      P.coeff (Finsupp.equivFunOnFinite.symm fun p : ι × τ =>
        if h : p.1 = i₀ then d p.2 else m' (⟨p.1, h⟩, p.2)) := by
  let e := splitBlockAlgEquiv (ι := ι) (τ := τ) K i₀
  let m0 : ι × τ →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun p => if h : p.1 = i₀ then d p.2 else m' (⟨p.1, h⟩, p.2)
  conv_lhs => rw [P.as_sum, map_sum]
  rw [coeff_sum, coeff_sum]
  have hterm : ∀ n : ι × τ →₀ ℕ,
      ((e (monomial n (P.coeff n))).coeff d).coeff m' = if n = m0 then P.coeff n else 0 := fun n => by
    have he_mon : e (monomial n (P.coeff n)) =
        monomial (Finsupp.equivFunOnFinite.symm fun c : τ => n (i₀, c))
          (monomial (Finsupp.equivFunOnFinite.symm fun jc : {j : ι // j ≠ i₀} × τ =>
            n (jc.1.1, jc.2)) (P.coeff n)) := by
      dsimp only [e, splitBlockAlgEquiv]
      rw [AlgEquiv.trans_apply, renameEquiv_apply, rename_monomial]
      rw [monomial_eq, map_mul, sumAlgEquiv_C_inl, map_finsuppProd]
      simp only [map_pow]
      have hprod : (Finsupp.prod (Finsupp.mapDomain (splitBlockEquiv i₀) n)
          fun a b => sumAlgEquiv K τ ({j : ι // j ≠ i₀} × τ) (X a) ^ b) =
          (∏ c : τ, X c ^ n (i₀, c)) *
            C (∏ jc : {j : ι // j ≠ i₀} × τ, X jc ^ n (jc.1.1, jc.2)) := by
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        rw [Fintype.prod_sum_type, map_prod]
        refine congrArg₂ (· * ·) ?_ ?_
        · refine Finset.prod_congr rfl fun c _ => ?_
          rw [sumAlgEquiv_X_inl]
          have hmap := Finsupp.mapDomain_apply_of_injective (splitBlockEquiv i₀).injective n (i₀, c)
          simpa [splitBlockEquiv] using congr_arg (fun k => (X c : MvPolynomial τ _) ^ k) hmap
        · refine Finset.prod_congr rfl fun jc _ => ?_
          rw [sumAlgEquiv_X_inr, map_pow]
          have hmap := Finsupp.mapDomain_apply_of_injective (splitBlockEquiv i₀).injective n (jc.1.1, jc.2)
          simpa [splitBlockEquiv, jc.1.2] using
            congr_arg (fun k => (C (X jc) : MvPolynomial τ _) ^ k) hmap
      rw [hprod, monomial_eq, monomial_eq, map_mul,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      ring
    rw [he_mon, coeff_monomial]
    by_cases h1 : (Finsupp.equivFunOnFinite.symm fun c : τ => n (i₀, c)) = d
    · simp only [h1, ↓reduceIte, coeff_monomial]
      by_cases h2 : (Finsupp.equivFunOnFinite.symm fun jc : {j : ι // j ≠ i₀} × τ =>
          n (jc.1.1, jc.2)) = m'
      · have hnm : n = m0 := by
          ext ⟨j, c⟩
          change n (j, c) = if h : j = i₀ then d c else m' (⟨j, h⟩, c)
          split_ifs with hj
          · subst hj; have := congr_arg (fun f : τ →₀ ℕ => f c) h1; simpa using this
          · have := congr_arg (fun f : {j : ι // j ≠ i₀} × τ →₀ ℕ => f (⟨j, hj⟩, c)) h2; simpa using this
        simp only [h2, ↓reduceIte]
        simp only [hnm, ↓reduceIte]
      · have hne : n ≠ m0 := fun hnm => h2 (by ext ⟨⟨j, hj⟩, c⟩; subst hnm; simp [m0, hj])
        simp only [h2, ↓reduceIte]
        simp only [hne, ↓reduceIte]
    · have hne : n ≠ m0 := fun hnm => h1 (by ext c; subst hnm; simp [m0])
      simp only [h1, ↓reduceIte, coeff_zero_eq]
      simp only [hne, ↓reduceIte]
  rw [Finset.sum_congr rfl fun n _ => hterm n]
  by_cases hmem : m0 ∈ P.support
  · rw [Finset.sum_eq_single m0 (fun n _ h => by simp [h]) (fun h => absurd hmem h)]
    simp only [↓reduceIte]
    rfl
  · rw [Finset.sum_eq_zero (fun n hn => by simp [show n ≠ m0 from fun heq => hmem (heq ▸ hn)]),
      notMem_support_iff.1 hmem]

/-- Block degree in `i₀ : ι` of `P ∈ MvPolynomial (ι × τ) K`. -/
noncomputable def blockDegOf (i₀ : ι) (P : MvPolynomial (ι × τ) K) : ℕ :=
  P.support.sup fun m => ∑ c : τ, m (i₀, c)

private theorem totalDegree_splitBlockAlgEquiv (i₀ : ι) (P : MvPolynomial (ι × τ) K) :
    (splitBlockAlgEquiv K i₀ P).totalDegree = blockDegOf K i₀ P := by
  let e := splitBlockAlgEquiv (ι := ι) (τ := τ) K i₀
  apply le_antisymm
  · rw [totalDegree]
    refine Finset.sup_le fun d hd => ?_
    obtain ⟨m', hm'⟩ := support_nonempty.2 (mem_support_iff.1 hd)
    let m : ι × τ →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun p => if h : p.1 = i₀ then d p.2 else m' (⟨p.1, h⟩, p.2)
    have hm : m ∈ P.support := by
      rw [mem_support_iff, ← coeff_splitBlockAlgEquiv K i₀ P d m']
      exact mem_support_iff.1 hm'
    have hdeq : (d.sum fun _ k => k) = ∑ c : τ, m (i₀, c) := by
      rw [finsupp_sum_eq_degree, finsupp_degree_eq_sum_fintype]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [m]
    rw [hdeq]
    exact Finset.le_sup (f := fun n : ι × τ →₀ ℕ => ∑ c : τ, n (i₀, c)) hm
  · rw [blockDegOf]
    refine Finset.sup_le fun m hm => ?_
    let d : τ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun c => m (i₀, c)
    let m' : {j : ι // j ≠ i₀} × τ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun jc => m (jc.1.1, jc.2)
    have hd_supp : d ∈ (e P).support := by
      rw [mem_support_iff]
      intro h0
      have hc := congr_arg (fun q => q.coeff m') h0
      rw [coeff_zero_eq, coeff_splitBlockAlgEquiv] at hc
      have hmeq : (Finsupp.equivFunOnFinite.symm fun p : ι × τ =>
          if h : p.1 = i₀ then d p.2 else m' (⟨p.1, h⟩, p.2)) = m := by
        ext ⟨j, c⟩
        change (if h : j = i₀ then d c else m' (⟨j, h⟩, c)) = m (j, c)
        split_ifs with hj
        · subst hj; rfl
        · rfl
      rw [hmeq] at hc
      exact (mem_support_iff.1 hm) hc
    have hdeq : (∑ c : τ, m (i₀, c)) = d.degree := by
      rw [finsupp_degree_eq_sum_fintype]
      rfl
    rw [hdeq]
    exact le_totalDegree hd_supp

private theorem blockDegOf_mul (i₀ : ι) {A B : MvPolynomial (ι × τ) K} (hA : A ≠ 0) (hB : B ≠ 0) :
    blockDegOf K i₀ (A * B) = blockDegOf K i₀ A + blockDegOf K i₀ B := by
  rw [← totalDegree_splitBlockAlgEquiv, ← totalDegree_splitBlockAlgEquiv,
    ← totalDegree_splitBlockAlgEquiv, map_mul]
  exact totalDegree_mul_eq ((map_ne_zero_iff _ (splitBlockAlgEquiv K i₀).injective).2 hA)
    ((map_ne_zero_iff _ (splitBlockAlgEquiv K i₀).injective).2 hB)

private theorem isHomogeneous_splitBlockAlgEquiv_iff (i₀ : ι) (P : MvPolynomial (ι × τ) K) (deg0 : ℕ) :
    (splitBlockAlgEquiv K i₀ P).IsHomogeneous deg0 ↔
      ∀ m ∈ P.support, ∑ c : τ, m (i₀, c) = deg0 := by
  let e := splitBlockAlgEquiv (ι := ι) (τ := τ) K i₀
  constructor
  · intro hhom m hm
    let d : τ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun c => m (i₀, c)
    let m' : {j : ι // j ≠ i₀} × τ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun jc => m (jc.1.1, jc.2)
    have hne : (e P).coeff d ≠ 0 := fun h0 => by
      have hc := congr_arg (fun q => q.coeff m') h0
      rw [coeff_zero_eq, coeff_splitBlockAlgEquiv] at hc
      have hmeq : (Finsupp.equivFunOnFinite.symm fun p : ι × τ =>
          if h : p.1 = i₀ then d p.2 else m' (⟨p.1, h⟩, p.2)) = m := by
        ext ⟨j, c⟩
        change (if h : j = i₀ then d c else m' (⟨j, h⟩, c)) = m (j, c)
        split_ifs with hj
        · subst hj; rfl
        · rfl
      rw [hmeq] at hc
      exact (mem_support_iff.1 hm) hc
    have hdeg := hhom hne
    rw [finsupp_weight_one, finsupp_degree_eq_sum_fintype] at hdeg
    exact hdeg
  · intro hall d hd
    obtain ⟨m', hm'⟩ := support_nonempty.2 hd
    let m0 : ι × τ →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun p => if h : p.1 = i₀ then d p.2 else m' (⟨p.1, h⟩, p.2)
    have hm0 : m0 ∈ P.support := by
      rw [mem_support_iff, ← coeff_splitBlockAlgEquiv K i₀ P d m']; exact mem_support_iff.1 hm'
    have h := hall m0 hm0
    rw [finsupp_weight_one, finsupp_degree_eq_sum_fintype]
    simpa [m0] using h

end BlockSplit

section FieldPolyHelpers

variable {σ : Type*} {K : Type*} [Field K]

theorem isUnit_iff_totalDegree_zero {P : MvPolynomial σ K} :
    IsUnit P ↔ P ≠ 0 ∧ P.totalDegree = 0 := by
  constructor
  · intro hu
    refine ⟨hu.ne_zero, ?_⟩
    rcases hu with ⟨u, rfl⟩
    have hmul : ((u : MvPolynomial σ K) * (↑u⁻¹ : MvPolynomial σ K)).totalDegree = 0 := by
      simp
    rw [totalDegree_mul_eq u.ne_zero u⁻¹.ne_zero] at hmul
    omega
  · rintro ⟨hne, hdeg⟩
    rw [totalDegree_eq_zero_iff_eq_C.1 hdeg] at hne ⊢
    have hc : P.coeff 0 ≠ 0 := fun h => hne (by simp [h])
    exact (isUnit_iff_ne_zero.2 hc).map C

/-- Twice the symmetric 3×3 conic matrix determinant of a bivariate polynomial `Q`:
    `det ![![2a, b, d], ![b, 2c, e], ![d, e, 2f]]`. -/
noncomputable def conicDet2 {R : Type*} [CommRing R] (Q : MvPolynomial (Fin 2) R) : R :=
  let a := Q.coeff (Finsupp.single (0 : Fin 2) 2)
  let b := Q.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1)
  let c := Q.coeff (Finsupp.single (1 : Fin 2) 2)
  let d := Q.coeff (Finsupp.single (0 : Fin 2) 1)
  let e := Q.coeff (Finsupp.single (1 : Fin 2) 1)
  let f := Q.coeff 0
  (Matrix.of ![![2 * a, b, d], ![b, 2 * c, e], ![d, e, 2 * f]]).det

private theorem linear_bivariate_decomp {P : MvPolynomial (Fin 2) K} (hdeg : P.totalDegree ≤ 1) :
    P = C (P.coeff (Finsupp.single (0 : Fin 2) 1)) * X 0 +
        C (P.coeff (Finsupp.single (1 : Fin 2) 1)) * X 1 +
        C (P.coeff 0) := by
  let S : Finset (Fin 2 →₀ ℕ) := {0, Finsupp.single (0 : Fin 2) 1, Finsupp.single (1 : Fin 2) 1}
  have hsub : P.support ⊆ S := by
    intro m hm
    have hm1 : m 0 + m 1 ≤ 1 := by
      have h : m.degree ≤ P.totalDegree := le_totalDegree hm
      rw [finsupp_degree_eq_sum_fintype, Fin.sum_univ_two] at h
      omega
    have hcases : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have : m = 0 := by ext i; fin_cases i <;> simp [h0, h1]
      simp [S, this]
    · have : m = Finsupp.single (0 : Fin 2) 1 := by ext i; fin_cases i <;> simp [h0, h1]
      simp [S, this]
    · have : m = Finsupp.single (1 : Fin 2) 1 := by ext i; fin_cases i <;> simp [h0, h1]
      simp [S, this]
  have hsum : P = ∑ m ∈ S, monomial m (P.coeff m) := by
    conv_lhs => rw [P.as_sum]
    refine Finset.sum_subset hsub fun m _ hnot => ?_
    rw [notMem_support_iff.1 hnot, map_zero]
  have hne1 : (0 : Fin 2 →₀ ℕ) ∉ ({Finsupp.single (0 : Fin 2) 1, Finsupp.single (1 : Fin 2) 1} : Finset _) := by
    simp [Finsupp.ext_iff, Fin.forall_fin_two]
  have hne2 : Finsupp.single (0 : Fin 2) 1 ∉ ({Finsupp.single (1 : Fin 2) 1} : Finset _) := by
    simp [Finsupp.ext_iff, Fin.forall_fin_two]
  have h0 : monomial (0 : Fin 2 →₀ ℕ) (P.coeff 0) = C (P.coeff 0) :=
    congrFun (monomial_zero' (R := K)) (P.coeff 0)
  have h1 : ∀ i : Fin 2, monomial (Finsupp.single i 1) (P.coeff (Finsupp.single i 1)) =
      C (P.coeff (Finsupp.single i 1)) * X i := fun i => by
    rw [X, C_mul_monomial, mul_one]
  conv_lhs =>
    rw [hsum]
    dsimp only [S]
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton, h0, h1 0, h1 1]
  ring

/-- A bivariate quadratic polynomial `Q` over any field `K` with `conicDet2 Q ≠ 0` is irreducible
    and has exact total degree `2`. -/
theorem smooth_conic_irreducible {Q : MvPolynomial (Fin 2) K}
    (hdeg : Q.totalDegree ≤ 2) (hdet : conicDet2 Q ≠ 0) :
    Irreducible Q ∧ Q.totalDegree = 2 := by
  have hQ_ne : Q ≠ 0 := fun h0 => hdet (by simp [conicDet2, h0, Matrix.det_fin_three])
  have hQ_deg2 : Q.totalDegree = 2 := by
    by_contra hne
    have hle1 : Q.totalDegree ≤ 1 := by omega
    have hzero : ∀ m : Fin 2 →₀ ℕ, m.degree = 2 → Q.coeff m = 0 := fun m hm => by
      by_contra hc
      have hle : m.degree ≤ Q.totalDegree := le_totalDegree (mem_support_iff.2 hc)
      omega
    have ha : Q.coeff (Finsupp.single (0 : Fin 2) 2) = 0 := hzero _ (by
      rw [finsupp_degree_eq_sum_fintype, Fin.sum_univ_two]; simp)
    have hb : Q.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) = 0 := hzero _ (by
      rw [finsupp_degree_eq_sum_fintype, Fin.sum_univ_two]; simp)
    have hc : Q.coeff (Finsupp.single (1 : Fin 2) 2) = 0 := hzero _ (by
      rw [finsupp_degree_eq_sum_fintype, Fin.sum_univ_two]; simp)
    apply hdet
    simp [conicDet2, ha, hb, hc, Matrix.det_fin_three]
  refine ⟨⟨fun hu => ?_, fun P₁ P₂ hmul => ?_⟩, hQ_deg2⟩
  · have := (isUnit_iff_totalDegree_zero.1 hu).2
    omega
  · have h1_ne : P₁ ≠ 0 := fun h => hQ_ne (by simp [hmul, h])
    have h2_ne : P₂ ≠ 0 := fun h => hQ_ne (by simp [hmul, h])
    have hsum_deg : P₁.totalDegree + P₂.totalDegree = 2 := by
      rw [← totalDegree_mul_eq h1_ne h2_ne, ← hmul, hQ_deg2]
    by_cases h1 : P₁.totalDegree = 0
    · exact Or.inl (isUnit_iff_totalDegree_zero.2 ⟨h1_ne, h1⟩)
    · by_cases h2 : P₂.totalDegree = 0
      · exact Or.inr (isUnit_iff_totalDegree_zero.2 ⟨h2_ne, h2⟩)
      · have hd1 : P₁.totalDegree = 1 := by omega
        have hd2 : P₂.totalDegree = 1 := by omega
        let α₁ := P₁.coeff (Finsupp.single (0 : Fin 2) 1)
        let β₁ := P₁.coeff (Finsupp.single (1 : Fin 2) 1)
        let γ₁ := P₁.coeff 0
        let α₂ := P₂.coeff (Finsupp.single (0 : Fin 2) 1)
        let β₂ := P₂.coeff (Finsupp.single (1 : Fin 2) 1)
        let γ₂ := P₂.coeff 0
        have hP1 : P₁ = C α₁ * X 0 + C β₁ * X 1 + C γ₁ := linear_bivariate_decomp (by omega)
        have hP2 : P₂ = C α₂ * X 0 + C β₂ * X 1 + C γ₂ := linear_bivariate_decomp (by omega)
        have hQexp : Q =
            C (α₁ * α₂) * X 0 ^ 2 +
            C (α₁ * β₂ + β₁ * α₂) * X 0 * X 1 +
            C (β₁ * β₂) * X 1 ^ 2 +
            C (α₁ * γ₂ + γ₁ * α₂) * X 0 +
            C (β₁ * γ₂ + γ₁ * β₂) * X 1 +
            C (γ₁ * γ₂) := by
          rw [hmul, hP1, hP2]
          simp only [map_add, map_mul]
          ring
        have hcoeff_form : ∀ (a b c d e f : K),
            let Rpoly : MvPolynomial (Fin 2) K :=
              C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C f
            Rpoly.coeff (Finsupp.single (0 : Fin 2) 2) = a ∧
            Rpoly.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) = b ∧
            Rpoly.coeff (Finsupp.single (1 : Fin 2) 2) = c ∧
            Rpoly.coeff (Finsupp.single (0 : Fin 2) 1) = d ∧
            Rpoly.coeff (Finsupp.single (1 : Fin 2) 1) = e ∧
            Rpoly.coeff 0 = f := by
          intro a b c d e f
          have hx02 : C a * (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2 =
              monomial (Finsupp.single (0 : Fin 2) 2) a := by
            rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
          have hx12 : C c * (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2 =
              monomial (Finsupp.single (1 : Fin 2) 2) c := by
            rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
          have hx01 : C b * (X (0 : Fin 2) : MvPolynomial (Fin 2) K) * X 1 =
              monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) b := by
            simp only [C_apply, X, monomial_mul_monomial, zero_add, mul_one]
          have hx0 : C d * (X (0 : Fin 2) : MvPolynomial (Fin 2) K) =
              monomial (Finsupp.single (0 : Fin 2) 1) d := by rw [X, C_mul_monomial, mul_one]
          have hx1 : C e * (X (1 : Fin 2) : MvPolynomial (Fin 2) K) =
              monomial (Finsupp.single (1 : Fin 2) 1) e := by rw [X, C_mul_monomial, mul_one]
          have hcf : (C f : MvPolynomial (Fin 2) K) = monomial 0 f := rfl
          dsimp only
          rw [hx02, hx01, hx12, hx0, hx1, hcf]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two]
        have hcs := hcoeff_form (α₁ * α₂) (α₁ * β₂ + β₁ * α₂) (β₁ * β₂)
          (α₁ * γ₂ + γ₁ * α₂) (β₁ * γ₂ + γ₁ * β₂) (γ₁ * γ₂)
        rw [← hQexp] at hcs
        rcases hcs with ⟨ha, hb, hc, hd, he, hf⟩
        exfalso
        apply hdet
        simp only [conicDet2, ha, hb, hc, hd, he, hf, det_of_3x3]
        ring

end FieldPolyHelpers

/-! ## Section 2: Irreducibility of `H` (Anchors Fixed to Unit Square, Table 2) -/

/-- The 6 degree-3 vertices `{0, 2, 4, 6, 8, 9}` indexed by `Fin 6`. -/
def deg3Vert : Fin 6 → V := ![0, 2, 4, 6, 8, 9]

/-- The 4 degree-4 anchor vertices `{1, 3, 5, 7}` indexed by `Fin 4`. -/
def ancVert : Fin 4 → V := ![1, 3, 5, 7]

theorem deg3Vert_inj : Function.Injective deg3Vert := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [deg3Vert]

theorem ancVert_inj : Function.Injective ancVert := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [ancVert]

/-- Equivalence splitting `V = Fin 10` into `Fin 6 ⊕ Fin 4` (`deg3Vert` vs `ancVert`). -/
def vSplitEquiv : Fin 6 ⊕ Fin 4 ≃ V where
  toFun
    | Sum.inl k => deg3Vert k
    | Sum.inr a => ancVert a
  invFun v :=
    match v with
    | 0 => Sum.inl 0
    | 1 => Sum.inr 0
    | 2 => Sum.inl 1
    | 3 => Sum.inr 1
    | 4 => Sum.inl 2
    | 5 => Sum.inr 2
    | 6 => Sum.inl 3
    | 7 => Sum.inr 3
    | 8 => Sum.inl 4
    | 9 => Sum.inl 5
  left_inv x := by rcases x with k | a <;> [fin_cases k; fin_cases a] <;> rfl
  right_inv v := by fin_cases v <;> rfl

/-- Standard unit-square coordinates for the 4 anchors `{1, 3, 5, 7}` (Section 5.1). -/
def sqAncCoord (a : Fin 4) : ℤ × ℤ :=
  match a with
  | 0 => (0, 0) -- p₁
  | 1 => (1, 0) -- p₃
  | 2 => (1, 1) -- p₅
  | 3 => (0, 1) -- p₇

/-- Polynomial `H` over `ℤ`: `F_poly` with anchors `{1, 3, 5, 7}` specialized to `(0,0),(1,0),(1,1),(0,1)`. -/
noncomputable def H_poly : MvPolynomial (Fin 6 × Fin 2) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun (vc : Fin 10 × Fin 2) =>
      match vSplitEquiv.symm vc.1 with
      | Sum.inl k => MvPolynomial.X (k, vc.2)
      | Sum.inr a => MvPolynomial.C (if vc.2 == 0 then (sqAncCoord a).1 else (sqAncCoord a).2))
    F_poly

/-- `H` mapped to any field `K`. -/
noncomputable def H_polyK (K : Type*) [Field K] : MvPolynomial (Fin 6 × Fin 2) K :=
  MvPolynomial.map (Int.castRingHom K) H_poly

/-- Extend a 6-vertex placement `P6 : Fin 6 → R × R` with the unit-square anchors `{1,3,5,7}`. -/
def extendWithSq {R : Type*} [CommRing R] (P6 : Fin 6 → R × R) : Placement R := fun v =>
  match vSplitEquiv.symm v with
  | Sum.inl k => P6 k
  | Sum.inr a => ((sqAncCoord a).1, (sqAncCoord a).2)

private theorem eval_H_polyK {K : Type*} [Field K] (P6 : Fin 6 → K × K) :
    MvPolynomial.eval (fun kc : Fin 6 × Fin 2 => if kc.2 == 0 then (P6 kc.1).1 else (P6 kc.1).2)
        (H_polyK K) =
      evalF (extendWithSq P6) := by
  let val6 : Fin 6 × Fin 2 → K := fun kc => if kc.2 == 0 then (P6 kc.1).1 else (P6 kc.1).2
  have hcomp : ∀ P : MvPolynomial (Fin 10 × Fin 2) ℤ,
      MvPolynomial.eval₂ (Int.castRingHom K) val6
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun vc : Fin 10 × Fin 2 =>
            match vSplitEquiv.symm vc.1 with
            | Sum.inl k => MvPolynomial.X (k, vc.2)
            | Sum.inr a => MvPolynomial.C (if vc.2 == 0 then (sqAncCoord a).1 else (sqAncCoord a).2)) P) =
      MvPolynomial.eval₂ (Int.castRingHom K) (coordVec (extendWithSq P6)) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C z => simp only [eval₂Hom_C, eval₂_C]
    | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
    | mul_X p vc hp =>
      rw [map_mul, eval₂_mul, eval₂_mul, hp]
      congr 1
      rw [eval₂Hom_X', eval₂_X]
      rcases vc with ⟨v, c⟩
      fin_cases v <;> fin_cases c <;>
        simp [vSplitEquiv, val6, extendWithSq, coordVec, sqAncCoord]
  have h1 := hcomp F_poly
  rw [H_polyK, eval_map, H_poly]
  rw [h1, evalF, aeval_def]
  rfl

private theorem eval_H_monomial (n : Fin 10 × Fin 2 →₀ ℕ) (r : ℤ) :
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun vc : Fin 10 × Fin 2 =>
        match vSplitEquiv.symm vc.1 with
        | Sum.inl j => X (j, vc.2)
        | Sum.inr a => C (if vc.2 == 0 then (sqAncCoord a).1 else (sqAncCoord a).2))
      (monomial n r) =
      monomial (Finsupp.equivFunOnFinite.symm fun jc : Fin 6 × Fin 2 => n (deg3Vert jc.1, jc.2))
        (r * ∏ a : Fin 4, (sqAncCoord a).1 ^ n (ancVert a, 0) *
          (sqAncCoord a).2 ^ n (ancVert a, 1)) := by
  let φ : MvPolynomial (Fin 10 × Fin 2) ℤ →+* MvPolynomial (Fin 6 × Fin 2) ℤ :=
    eval₂Hom MvPolynomial.C fun vc =>
      match vSplitEquiv.symm vc.1 with
      | Sum.inl j => X (j, vc.2)
      | Sum.inr a => C (if vc.2 == 0 then (sqAncCoord a).1 else (sqAncCoord a).2)
  change φ (monomial n r) = _
  rw [monomial_eq, map_mul, eval₂Hom_C, map_finsuppProd]
  simp only [map_pow]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fintype.prod_prod_type]
  have hsplit_v : (∏ v : V, ∏ c : Fin 2, φ (X (v, c)) ^ n (v, c)) =
      (∏ j : Fin 6, ∏ c : Fin 2, X (j, c) ^ n (deg3Vert j, c)) *
      C (∏ a : Fin 4, (sqAncCoord a).1 ^ n (ancVert a, 0) * (sqAncCoord a).2 ^ n (ancVert a, 1)) := by
    rw [← Equiv.prod_comp vSplitEquiv, Fintype.prod_sum_type, map_prod]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun c _ => ?_
      have hs : vSplitEquiv.symm (vSplitEquiv (Sum.inl j)) = Sum.inl j := vSplitEquiv.symm_apply_apply _
      dsimp only [φ]
      rw [eval₂Hom_X', hs]
      rfl
    · refine Finset.prod_congr rfl fun a _ => ?_
      have hs : vSplitEquiv.symm (vSplitEquiv (Sum.inr a)) = Sum.inr a := vSplitEquiv.symm_apply_apply _
      rw [Fin.prod_univ_two]
      dsimp only [φ]
      rw [eval₂Hom_X', eval₂Hom_X', hs]
      simp [vSplitEquiv, map_mul, map_pow]
  rw [hsplit_v, monomial_eq, map_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fintype.prod_prod_type]
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  ring

private theorem H_polyK_blockDeg_le {K : Type*} [Field K] (k : Fin 6) :
    blockDegOf K k (H_polyK K) ≤ 2 := by
  have hF := F_poly_blockDeg_le (deg3Vert k)
  have hdeg2 : deg (deg3Vert k) - 1 = 2 := by fin_cases k <;> decide
  rw [hdeg2] at hF
  have hH_le : ∀ m ∈ H_poly.support, ∑ c : Fin 2, m (k, c) ≤ 2 := by
    let φ : MvPolynomial (Fin 10 × Fin 2) ℤ →+* MvPolynomial (Fin 6 × Fin 2) ℤ :=
      eval₂Hom MvPolynomial.C fun vc =>
        match vSplitEquiv.symm vc.1 with
        | Sum.inl j => X (j, vc.2)
        | Sum.inr a => C (if vc.2 == 0 then (sqAncCoord a).1 else (sqAncCoord a).2)
    have hsum : H_poly = ∑ n ∈ F_poly.support, φ (monomial n (F_poly.coeff n)) := by
      change φ F_poly = _
      conv_lhs => rw [F_poly.as_sum, map_sum]
    intro m hm
    rw [hsum] at hm
    rcases Finset.mem_biUnion.1 (support_sum hm) with ⟨n, hn, hmn⟩
    have hn2 : n (deg3Vert k, 0) + n (deg3Vert k, 1) ≤ 2 := hF n hn
    have hmon := eval_H_monomial n (F_poly.coeff n)
    change φ (monomial n (F_poly.coeff n)) = _ at hmon
    rw [hmon] at hmn
    have hmeq := Finset.mem_singleton.1 (support_monomial_subset hmn)
    subst hmeq
    simpa [Fin.sum_univ_two] using hn2
  rw [blockDegOf]
  refine Finset.sup_le fun m hm => hH_le m (support_map_subset _ _ hm)

/-- Specialize all blocks `j ≠ k` of `MvPolynomial (Fin 6 × Fin 2) K` at `P_sq` (keeping block `k` free). -/
noncomputable def specBlock6 (K : Type*) [Field K] (k : Fin 6) :
    MvPolynomial (Fin 6 × Fin 2) K →+* MvPolynomial (Fin 2) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun kc =>
    if kc.1 == k then MvPolynomial.X kc.2
    else MvPolynomial.C (if kc.2 == 0 then ((P_sq (deg3Vert kc.1)).1 : K) else ((P_sq (deg3Vert kc.1)).2 : K))

private theorem totalDegree_specBlock6_le {K : Type*} [Field K] (k : Fin 6)
    (P : MvPolynomial (Fin 6 × Fin 2) K) :
    (specBlock6 K k P).totalDegree ≤ blockDegOf K k P := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun m hm => ?_)
  have hmon : specBlock6 K k (monomial m (P.coeff m)) =
      C (P.coeff m) * ∏ kc ∈ m.support, (specBlock6 K k (X kc)) ^ m kc := by
    rw [monomial_eq, map_mul, map_finsuppProd, Finsupp.prod]
    simp only [map_pow, specBlock6, eval₂Hom_C]
  rw [hmon]
  refine le_trans (totalDegree_mul _ _) ?_
  rw [totalDegree_C, zero_add]
  refine le_trans (totalDegree_finsetProd _ _) ?_
  have hle : ∑ kc ∈ m.support, (specBlock6 K k (X kc) ^ m kc).totalDegree ≤
      ∑ kc ∈ m.support, if kc.1 == k then m kc else 0 := by
    refine Finset.sum_le_sum fun kc _ => ?_
    dsimp only [specBlock6]
    rw [eval₂Hom_X']
    by_cases hk : kc.1 = k
    · have hb : (kc.1 == k) = true := beq_iff_eq.2 hk
      simp only [hb, ↓reduceIte]
      exact le_trans (totalDegree_pow _ _) (by simp [totalDegree_X])
    · have hb : (kc.1 == k) = false := beq_false_of_ne hk
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [← map_pow, totalDegree_C]
  refine le_trans hle ?_
  calc ∑ kc ∈ m.support, (if kc.1 == k then m kc else 0) ≤
        ∑ kc : Fin 6 × Fin 2, (if kc.1 == k then m kc else 0) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = ∑ c : Fin 2, m (k, c) := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [beq_false_of_ne hj])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    _ ≤ blockDegOf K k P := Finset.le_sup (f := fun n : Fin 6 × Fin 2 →₀ ℕ => ∑ c : Fin 2, n (k, c)) hm

private theorem eval_specBlock6_H {K : Type*} [Field K] (k : Fin 6) (x y : ℤ) :
    MvPolynomial.eval ![(x : K), (y : K)] (specBlock6 K k (H_polyK K)) =
      (((Matrix.of (pinnedMat (P_sq_repl (deg3Vert k) x y))).det : ℤ) : K) := by
  let P6 : Fin 6 → K × K := fun j =>
    if j == k then ((x : K), (y : K))
    else (((P_sq (deg3Vert j)).1 : K), ((P_sq (deg3Vert j)).2 : K))
  have hcomp : ∀ Q : MvPolynomial (Fin 6 × Fin 2) K,
      MvPolynomial.eval ![(x : K), (y : K)] (specBlock6 K k Q) =
        MvPolynomial.eval (fun kc : Fin 6 × Fin 2 => if kc.2 == 0 then (P6 kc.1).1 else (P6 kc.1).2) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [specBlock6]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p kc hp =>
      rw [map_mul, eval_mul, eval_mul, hp]; congr 1
      dsimp only [specBlock6]; rw [eval₂Hom_X', eval_X]
      rcases kc with ⟨j, c⟩
      fin_cases c <;> by_cases hj : j = k
      · subst hj; simp [P6]
      · simp [beq_false_of_ne hj, hj, P6]
      · subst hj; simp [P6]
      · simp [beq_false_of_ne hj, hj, P6]
  rw [hcomp, eval_H_polyK]
  have hPeq : extendWithSq P6 = fun i => (((P_sq_repl (deg3Vert k) x y i).1 : K),
      ((P_sq_repl (deg3Vert k) x y i).2 : K)) := by
    ext i <;> fin_cases k <;> fin_cases i <;>
      simp [extendWithSq, vSplitEquiv, P6, P_sq_repl, deg3Vert, sqAncCoord, P_sq]
  rw [hPeq]
  have h13 : (((P_sq_repl (deg3Vert k) x y 3).1 : K) - ((P_sq_repl (deg3Vert k) x y 1).1 : K)) = 1 := by
    fin_cases k <;> simp [P_sq_repl, deg3Vert, P_sq]
  have hD := eval_D_eq_mul_evalF (fun i => (((P_sq_repl (deg3Vert k) x y i).1 : K),
      ((P_sq_repl (deg3Vert k) x y i).2 : K)))
  rw [pinnedMatrixAt_1_3_eq_pinnedMat, h13, one_mul] at hD
  have hmat : Matrix.of (pinnedMat (fun i => (((P_sq_repl (deg3Vert k) x y i).1 : K),
      ((P_sq_repl (deg3Vert k) x y i).2 : K)))) =
      (Matrix.of (pinnedMat (P_sq_repl (deg3Vert k) x y))).map (Int.cast : ℤ → K) := by
    ext r c; simp [pinnedMat, rigidityEntry]
  rw [← hD, hmat]
  have hm := (RingHom.map_det (Int.castRingHom K) (Matrix.of (pinnedMat (P_sq_repl (deg3Vert k) x y)))).symm
  simpa [RingHom.mapMatrix_apply] using hm

private theorem int_ne_zero_of_zmod_q_ne_K {K : Type*} [Field K] [CharZero K]
    {z : ℤ} {a : ℕ} (ha : 0 < a) (haq : a < q) (hz : (z : ZMod q) = (a : ZMod q)) :
    (z : K) ≠ 0 := by
  intro hk
  have hz0 : z = 0 := Int.cast_eq_zero.1 hk
  rw [hz0, Int.cast_zero] at hz
  have hmod : (a : ZMod q) = 0 := hz.symm
  rw [ZMod.natCast_eq_zero_iff] at hmod
  exact absurd (Nat.le_of_dvd ha hmod) (not_le_of_gt haq)

/-- Helper: relate `8 * conicDet2 Q` directly to the 6 evaluations of `Q` over any field of char 0. -/
private theorem eight_mul_conicDet2_eq {K : Type*} [Field K] [CharZero K]
    (Q : MvPolynomial (Fin 2) K) (hdeg : Q.totalDegree ≤ 2) :
    let v00 := MvPolynomial.eval ![0, 0] Q
    let v10 := MvPolynomial.eval ![1, 0] Q
    let vm10 := MvPolynomial.eval ![-1, 0] Q
    let v01 := MvPolynomial.eval ![0, 1] Q
    let v0m1 := MvPolynomial.eval ![0, -1] Q
    let v11 := MvPolynomial.eval ![1, 1] Q
    let a2 := v10 + vm10 - 2 * v00
    let d2 := v10 - vm10
    let c2 := v01 + v0m1 - 2 * v00
    let e2 := v01 - v0m1
    let b2 := 2 * v11 - a2 - c2 - d2 - e2 - 2 * v00
    let f2 := 2 * v00
    8 * conicDet2 Q = (Matrix.of ![![2 * a2, b2, d2], ![b2, 2 * c2, e2], ![d2, e2, 2 * f2]]).det := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hQ := quad_eq_of_six_points (R := K) (2 : K)⁻¹ (mul_inv_cancel₀ h2) Q hdeg
  dsimp only at hQ ⊢
  set v00 := MvPolynomial.eval ![0, 0] Q
  set v10 := MvPolynomial.eval ![1, 0] Q
  set vm10 := MvPolynomial.eval ![-1, 0] Q
  set v01 := MvPolynomial.eval ![0, 1] Q
  set v0m1 := MvPolynomial.eval ![0, -1] Q
  set v11 := MvPolynomial.eval ![1, 1] Q
  set a := (2 : K)⁻¹ * (v10 + vm10 - 2 * v00)
  set d := (2 : K)⁻¹ * (v10 - vm10)
  set c := (2 : K)⁻¹ * (v01 + v0m1 - 2 * v00)
  set e := (2 : K)⁻¹ * (v01 - v0m1)
  set b := v11 - a - c - d - e - v00
  have hcoeff : ∀ (pa pb pc pd pe pf : K),
      let Rpoly : MvPolynomial (Fin 2) K :=
        C pa * X 0 ^ 2 + C pb * X 0 * X 1 + C pc * X 1 ^ 2 + C pd * X 0 + C pe * X 1 + C pf
      Rpoly.coeff (Finsupp.single (0 : Fin 2) 2) = pa ∧
      Rpoly.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) = pb ∧
      Rpoly.coeff (Finsupp.single (1 : Fin 2) 2) = pc ∧
      Rpoly.coeff (Finsupp.single (0 : Fin 2) 1) = pd ∧
      Rpoly.coeff (Finsupp.single (1 : Fin 2) 1) = pe ∧
      Rpoly.coeff 0 = pf := by
    intro pa pb pc pd pe pf
    have hx02 : C pa * (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2 =
        monomial (Finsupp.single (0 : Fin 2) 2) pa := by rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
    have hx12 : C pc * (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2 =
        monomial (Finsupp.single (1 : Fin 2) 2) pc := by rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
    have hx01 : C pb * (X (0 : Fin 2) : MvPolynomial (Fin 2) K) * X 1 =
        monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) pb := by
      simp only [C_apply, X, monomial_mul_monomial, zero_add, mul_one]
    have hx0 : C pd * (X (0 : Fin 2) : MvPolynomial (Fin 2) K) =
        monomial (Finsupp.single (0 : Fin 2) 1) pd := by rw [X, C_mul_monomial, mul_one]
    have hx1 : C pe * (X (1 : Fin 2) : MvPolynomial (Fin 2) K) =
        monomial (Finsupp.single (1 : Fin 2) 1) pe := by rw [X, C_mul_monomial, mul_one]
    have hcf : (C pf : MvPolynomial (Fin 2) K) = monomial 0 pf := rfl
    dsimp only; rw [hx02, hx01, hx12, hx0, hx1, hcf]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two]
  have hcs := hcoeff a b c d e v00
  rw [← hQ] at hcs
  rcases hcs with ⟨ha, hb, hc, hd, he, hf⟩
  have h2a : 2 * a = v10 + vm10 - 2 * v00 := by dsimp [a]; field_simp [h2]
  have h2d : 2 * d = v10 - vm10 := by dsimp [d]; field_simp [h2]
  have h2c : 2 * c = v01 + v0m1 - 2 * v00 := by dsimp [c]; field_simp [h2]
  have h2e : 2 * e = v01 - v0m1 := by dsimp [e]; field_simp [h2]
  have h2b : 2 * b = 2 * v11 - (v10 + vm10 - 2 * v00) - (v01 + v0m1 - 2 * v00) -
      (v10 - vm10) - (v01 - v0m1) - 2 * v00 := by
    dsimp [b]; rw [← h2a, ← h2c, ← h2d, ← h2e]; ring
  rw [conicDet2, ha, hb, hc, hd, he, hf]
  rw [← h2b, ← h2a, ← h2c, ← h2d, ← h2e]
  simp only [det_of_3x3]
  ring

private theorem map_intCast_det_Z {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (M.map (Int.cast : ℤ → R)).det = (M.det : R) := by
  have h := (RingHom.map_det (Int.castRingHom R) M).symm
  simpa [RingHom.mapMatrix_apply] using h

/-- Table 2 Part A: For every degree-3 vertex `k : Fin 6`, the specialized conic `specBlock6 K k (H_polyK K)`
    is smooth (`conicDet2 ≠ 0`), hence irreducible of total degree 2. -/
theorem specBlock6_H_irreducible {K : Type*} [Field K] [CharZero K] (k : Fin 6) :
    Irreducible (specBlock6 K k (H_polyK K)) ∧ (specBlock6 K k (H_polyK K)).totalDegree = 2 := by
  have hdeg : (specBlock6 K k (H_polyK K)).totalDegree ≤ 2 :=
    le_trans (totalDegree_specBlock6_le k (H_polyK K)) (H_polyK_blockDeg_le k)
  refine smooth_conic_irreducible hdeg ?_
  intro hdet0
  have h8 := eight_mul_conicDet2_eq (specBlock6 K k (H_polyK K)) hdeg
  rw [hdet0, mul_zero] at h8
  let vZ (x y : ℤ) : ℤ := (Matrix.of (pinnedMat (P_sq_repl (deg3Vert k) x y))).det
  have hv00 : MvPolynomial.eval ![0, 0] (specBlock6 K k (H_polyK K)) = (vZ 0 0 : K) := by
    simpa [vZ] using eval_specBlock6_H (K := K) k 0 0
  have hv10 : MvPolynomial.eval ![1, 0] (specBlock6 K k (H_polyK K)) = (vZ 1 0 : K) := by
    simpa [vZ] using eval_specBlock6_H (K := K) k 1 0
  have hvm10 : MvPolynomial.eval ![-1, 0] (specBlock6 K k (H_polyK K)) = (vZ (-1) 0 : K) := by
    simpa [vZ] using eval_specBlock6_H (K := K) k (-1) 0
  have hv01 : MvPolynomial.eval ![0, 1] (specBlock6 K k (H_polyK K)) = (vZ 0 1 : K) := by
    simpa [vZ] using eval_specBlock6_H (K := K) k 0 1
  have hv0m1 : MvPolynomial.eval ![0, -1] (specBlock6 K k (H_polyK K)) = (vZ 0 (-1) : K) := by
    simpa [vZ] using eval_specBlock6_H (K := K) k 0 (-1)
  have hv11 : MvPolynomial.eval ![1, 1] (specBlock6 K k (H_polyK K)) = (vZ 1 1 : K) := by
    simpa [vZ] using eval_specBlock6_H (K := K) k 1 1
  let a2Z := vZ 1 0 + vZ (-1) 0 - 2 * vZ 0 0
  let d2Z := vZ 1 0 - vZ (-1) 0
  let c2Z := vZ 0 1 + vZ 0 (-1) - 2 * vZ 0 0
  let e2Z := vZ 0 1 - vZ 0 (-1)
  let b2Z := 2 * vZ 1 1 - a2Z - c2Z - d2Z - e2Z - 2 * vZ 0 0
  let f2Z := 2 * vZ 0 0
  let M4Z : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of ![![2 * a2Z, b2Z, d2Z], ![b2Z, 2 * c2Z, e2Z], ![d2Z, e2Z, 2 * f2Z]]
  have hdetK : (M4Z.det : K) = 0 := by
    dsimp only at h8
    rw [hv00, hv10, hvm10, hv01, hv0m1, hv11] at h8
    dsimp only [M4Z, a2Z, b2Z, c2Z, d2Z, e2Z, f2Z]
    rw [det_of_3x3] at h8 ⊢
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    exact h8.symm
  have hdetZ_mod : (M4Z.det : ZMod q) =
      (((#[849638, 95759, 449660, 797449, 923358, 83982] : Array ℕ).getD k.1 0) : ZMod q) := by
    dsimp only [M4Z, a2Z, b2Z, c2Z, d2Z, e2Z, f2Z]
    rw [det_of_3x3]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    fin_cases k
    · have h00 : (vZ 0 0 : ZMod q) = 0 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v0_00_det_mod
      have h10 : (vZ 1 0 : ZMod q) = 132255 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v0_10_det_mod
      have hm10 : (vZ (-1) 0 : ZMod q) = 451715 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v0_m10_det_mod
      have h01 : (vZ 0 1 : ZMod q) = 0 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v0_01_det_mod
      have h0m1 : (vZ 0 (-1) : ZMod q) = 707976 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v0_0m1_det_mod
      have h11 : (vZ 1 1 : ZMod q) = 0 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v0_11_det_mod
      rw [h00, h10, hm10, h01, h0m1, h11]; decide
    · have h00 : (vZ 0 0 : ZMod q) = 0 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v2_00_det_mod
      have h10 : (vZ 1 0 : ZMod q) = 0 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v2_10_det_mod
      have hm10 : (vZ (-1) 0 : ZMod q) = 206028 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v2_m10_det_mod
      have h01 : (vZ 0 1 : ZMod q) = 0 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v2_01_det_mod
      have h0m1 : (vZ 0 (-1) : ZMod q) = 240653 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v2_0m1_det_mod
      have h11 : (vZ 1 1 : ZMod q) = 174608 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v2_11_det_mod
      rw [h00, h10, hm10, h01, h0m1, h11]; decide
    · have h00 : (vZ 0 0 : ZMod q) = 0 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v4_00_det_mod
      have h10 : (vZ 1 0 : ZMod q) = 0 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v4_10_det_mod
      have hm10 : (vZ (-1) 0 : ZMod q) = 813543 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v4_m10_det_mod
      have h01 : (vZ 0 1 : ZMod q) = 61195 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v4_01_det_mod
      have h0m1 : (vZ 0 (-1) : ZMod q) = 546180 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v4_0m1_det_mod
      have h11 : (vZ 1 1 : ZMod q) = 0 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v4_11_det_mod
      rw [h00, h10, hm10, h01, h0m1, h11]; decide
    · have h00 : (vZ 0 0 : ZMod q) = 152389 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v6_00_det_mod
      have h10 : (vZ 1 0 : ZMod q) = 0 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v6_10_det_mod
      have hm10 : (vZ (-1) 0 : ZMod q) = 613940 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v6_m10_det_mod
      have h01 : (vZ 0 1 : ZMod q) = 0 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v6_01_det_mod
      have h0m1 : (vZ 0 (-1) : ZMod q) = 943421 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v6_0m1_det_mod
      have h11 : (vZ 1 1 : ZMod q) = 0 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v6_11_det_mod
      rw [h00, h10, hm10, h01, h0m1, h11]; decide
    · have h00 : (vZ 0 0 : ZMod q) = 981275 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v8_00_det_mod
      have h10 : (vZ 1 0 : ZMod q) = 406828 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v8_10_det_mod
      have hm10 : (vZ (-1) 0 : ZMod q) = 900185 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v8_m10_det_mod
      have h01 : (vZ 0 1 : ZMod q) = 0 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v8_01_det_mod
      have h0m1 : (vZ 0 (-1) : ZMod q) = 926707 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v8_0m1_det_mod
      have h11 : (vZ 1 1 : ZMod q) = 0 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v8_11_det_mod
      rw [h00, h10, hm10, h01, h0m1, h11]; decide
    · have h00 : (vZ 0 0 : ZMod q) = 0 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v9_00_det_mod
      have h10 : (vZ 1 0 : ZMod q) = 0 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v9_10_det_mod
      have hm10 : (vZ (-1) 0 : ZMod q) = 465627 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v9_m10_det_mod
      have h01 : (vZ 0 1 : ZMod q) = 704655 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v9_01_det_mod
      have h0m1 : (vZ 0 (-1) : ZMod q) = 877900 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v9_0m1_det_mod
      have h11 : (vZ 1 1 : ZMod q) = 537911 := by simpa [vZ, deg3Vert, map_intCast_det_Z] using t2_v9_11_det_mod
      rw [h00, h10, hm10, h01, h0m1, h11]; decide
  have hpos : 0 < (#[849638, 95759, 449660, 797449, 923358, 83982] : Array ℕ).getD k.1 0 ∧
      (#[849638, 95759, 449660, 797449, 923358, 83982] : Array ℕ).getD k.1 0 < q := by
    fin_cases k <;> norm_num [q]
  exact int_ne_zero_of_zmod_q_ne_K (K := K) hpos.1 hpos.2 hdetZ_mod hdetK

private theorem eval_indep_block6 {K : Type*} [Field K] {P : MvPolynomial (Fin 6 × Fin 2) K}
    {k : Fin 6} (hdeg0 : blockDegOf K k P = 0)
    {v₁ v₂ : Fin 6 × Fin 2 → K} (heq : ∀ j c, j ≠ k → v₁ (j, c) = v₂ (j, c)) :
    MvPolynomial.eval v₁ P = MvPolynomial.eval v₂ P := by
  conv_lhs => rw [P.as_sum, map_sum]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [eval_monomial]
  congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  refine Finset.prod_congr rfl fun ⟨j, c⟩ _ => ?_
  by_cases hj : j = k
  · subst hj
    have hle : ∑ c' : Fin 2, m (j, c') ≤ 0 :=
      hdeg0 ▸ Finset.le_sup (f := fun n : Fin 6 × Fin 2 →₀ ℕ => ∑ c' : Fin 2, n (j, c')) hm
    rw [Fin.sum_univ_two] at hle
    match c with
    | 0 => have : m (j, 0) = 0 := by omega
           simp [this]
    | 1 => have : m (j, 1) = 0 := by omega
           simp [this]
  · rw [heq j c hj]

private theorem eval_H_P_sq_int {K : Type*} [Field K] (P : Fin 10 → ℤ × ℤ)
    (hanc : ∀ a : Fin 4, P (ancVert a) = sqAncCoord a) :
    MvPolynomial.eval (fun kc : Fin 6 × Fin 2 =>
        if kc.2 == 0 then ((P (deg3Vert kc.1)).1 : K) else ((P (deg3Vert kc.1)).2 : K)) (H_polyK K) =
      (((Matrix.of (pinnedMat P)).det : ℤ) : K) := by
  let P6 : Fin 6 → K × K := fun j => (((P (deg3Vert j)).1 : K), ((P (deg3Vert j)).2 : K))
  have h1 := eval_H_polyK (K := K) P6
  have hPeq : extendWithSq P6 = fun i => (((P i).1 : K), ((P i).2 : K)) := by
    ext i
    · fin_cases i <;> simp [extendWithSq, vSplitEquiv, P6, deg3Vert, ← hanc 0, ← hanc 1, ← hanc 2, ← hanc 3, ancVert]
    · fin_cases i <;> simp [extendWithSq, vSplitEquiv, P6, deg3Vert, ← hanc 0, ← hanc 1, ← hanc 2, ← hanc 3, ancVert]
  rw [hPeq] at h1
  have h13 : (((P 3).1 : K) - ((P 1).1 : K)) = 1 := by
    have h3 := hanc 1; have h1' := hanc 0
    simp [ancVert, sqAncCoord] at h3 h1'
    simp [h3, h1']
  have hD := eval_D_eq_mul_evalF (fun i => (((P i).1 : K), ((P i).2 : K)))
  rw [pinnedMatrixAt_1_3_eq_pinnedMat, h13, one_mul] at hD
  have hmat : Matrix.of (pinnedMat (fun i => (((P i).1 : K), ((P i).2 : K)))) =
      (Matrix.of (pinnedMat P)).map (Int.cast : ℤ → K) := by
    ext r c; simp [pinnedMat, rigidityEntry]
  rw [h1, ← hD, hmat, map_intCast_det_Z]

private theorem table2_mixed_minor_mod (k : Fin 6) (hk : k ≠ 0) :
    ((((Matrix.of (pinnedMat P_sq)).det * (Matrix.of (pinnedMat (P_sq_shift2 0 (deg3Vert k)))).det -
      (Matrix.of (pinnedMat (P_sq_shift1 0))).det *
        (Matrix.of (pinnedMat (P_sq_shift1 (deg3Vert k)))).det) : ℤ) : ZMod q) =
      (((#[0, 531221, 799660, 618082, 827748, 827294] : Array ℕ).getD k.1 0) : ZMod q) := by
  have h00_mod : ((Matrix.of (pinnedMat P_sq)).det : ZMod q) = (-295822016 : ZMod q) := by
    rw [table1_det]; push_cast; rfl
  have h10_mod : ((Matrix.of (pinnedMat (P_sq_shift1 0))).det : ZMod q) = (82299 : ZMod q) := by
    simpa [map_intCast_det_Z] using t2_shift_0_det_mod
  simp only [Int.cast_sub, Int.cast_mul]
  rw [h00_mod, h10_mod]
  match k with
  | 0 => exact absurd rfl hk
  | 1 =>
    have h01' : ((Matrix.of (pinnedMat (P_sq_shift1 (deg3Vert 1)))).det : ZMod q) = 225234 := by
      simpa [deg3Vert, map_intCast_det_Z] using t2_shift_2_det_mod
    have h11' : ((Matrix.of (pinnedMat (P_sq_shift2 0 (deg3Vert 1)))).det : ZMod q) = 617695 := by
      simpa [deg3Vert, map_intCast_det_Z] using t2_shift_0_2_det_mod
    rw [h01', h11']; decide
  | 2 =>
    have h01' : ((Matrix.of (pinnedMat (P_sq_shift1 (deg3Vert 2)))).det : ZMod q) = 432277 := by
      simpa [deg3Vert, map_intCast_det_Z] using t2_shift_4_det_mod
    have h11' : ((Matrix.of (pinnedMat (P_sq_shift2 0 (deg3Vert 2)))).det : ZMod q) = 156222 := by
      simpa [deg3Vert, map_intCast_det_Z] using t2_shift_0_4_det_mod
    rw [h01', h11']; decide
  | 3 =>
    have h01' : ((Matrix.of (pinnedMat (P_sq_shift1 (deg3Vert 3)))).det : ZMod q) = 267512 := by
      simpa [deg3Vert, map_intCast_det_Z] using t2_shift_6_det_mod
    have h11' : ((Matrix.of (pinnedMat (P_sq_shift2 0 (deg3Vert 3)))).det : ZMod q) = 648927 := by
      simpa [deg3Vert, map_intCast_det_Z] using t2_shift_0_6_det_mod
    rw [h01', h11']; decide
  | 4 =>
    have h01' : ((Matrix.of (pinnedMat (P_sq_shift1 (deg3Vert 4)))).det : ZMod q) = 806820 := by
      simpa [deg3Vert, map_intCast_det_Z] using t2_shift_8_det_mod
    have h11' : ((Matrix.of (pinnedMat (P_sq_shift2 0 (deg3Vert 4)))).det : ZMod q) = 74160 := by
      simpa [deg3Vert, map_intCast_det_Z] using t2_shift_0_8_det_mod
    rw [h01', h11']; decide
  | 5 =>
    have h01' : ((Matrix.of (pinnedMat (P_sq_shift1 (deg3Vert 5)))).det : ZMod q) = 277328 := by
      simpa [deg3Vert, map_intCast_det_Z] using t2_shift_9_det_mod
    have h11' : ((Matrix.of (pinnedMat (P_sq_shift2 0 (deg3Vert 5)))).det : ZMod q) = 820872 := by
      simpa [deg3Vert, map_intCast_det_Z] using t2_shift_0_9_det_mod
    rw [h01', h11']; decide

/-- **Table 2 Theorem**: `H_polyK K` is irreducible over EVERY field `K` of characteristic 0. -/
theorem H_polyK_irreducible (K : Type*) [Field K] [CharZero K] :
    Irreducible (H_polyK K) := by
  have hH_ne : H_polyK K ≠ 0 := fun h0 => by
    have h1 := eval_H_P_sq_int (K := K) P_sq (fun a => by fin_cases a <;> rfl)
    rw [h0, map_zero, table1_det] at h1
    norm_num at h1
  have hH_not_unit : ¬ IsUnit (H_polyK K) := fun hu => by
    have hd0 := (isUnit_iff_totalDegree_zero.1 hu).2
    have hspec : (specBlock6 K 0 (H_polyK K)).totalDegree = 0 := by
      have hle : blockDegOf K 0 (H_polyK K) ≤ (H_polyK K).totalDegree := by
        rw [blockDegOf, totalDegree]
        refine Finset.sup_le fun m hm => le_trans ?_ (Finset.le_sup hm)
        rw [finsupp_sum_eq_degree, finsupp_degree_eq_sum_fintype, Fintype.sum_prod_type]
        exact Finset.single_le_sum (f := fun j : Fin 6 => ∑ c : Fin 2, m (j, c))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 6))
      have := totalDegree_specBlock6_le 0 (H_polyK K)
      omega
    have := (specBlock6_H_irreducible (K := K) 0).2
    omega
  refine ⟨hH_not_unit, fun A B hAB => ?_⟩
  have hA_ne : A ≠ 0 := fun h => hH_ne (by simp [hAB, h])
  have hB_ne : B ≠ 0 := fun h => hH_ne (by simp [hAB, h])
  have hpart : ∀ k : Fin 6, blockDegOf K k A = 0 ∨ blockDegOf K k B = 0 := fun k => by
    have hsum_deg : blockDegOf K k A + blockDegOf K k B ≤ 2 := by
      rw [← blockDegOf_mul K k hA_ne hB_ne, ← hAB]
      exact H_polyK_blockDeg_le k
    have hspec_mul : specBlock6 K k (H_polyK K) = specBlock6 K k A * specBlock6 K k B := by
      rw [hAB, map_mul]
    have ⟨hirr, hdeg2⟩ := specBlock6_H_irreducible (K := K) k
    rcases hirr.isUnit_or_isUnit hspec_mul with huA | huB
    · have hA0 : (specBlock6 K k A).totalDegree = 0 := (isUnit_iff_totalDegree_zero.1 huA).2
      have hAne0 : specBlock6 K k A ≠ 0 := huA.ne_zero
      have hBne0 : specBlock6 K k B ≠ 0 := fun h => by
        rw [h, mul_zero] at hspec_mul
        exact hirr.ne_zero hspec_mul
      have hB2 : (specBlock6 K k B).totalDegree = 2 := by
        have := totalDegree_mul_eq hAne0 hBne0
        rw [← hspec_mul, hdeg2, hA0, zero_add] at this
        exact this.symm
      have hBle := totalDegree_specBlock6_le k B
      left; omega
    · have hB0 : (specBlock6 K k B).totalDegree = 0 := (isUnit_iff_totalDegree_zero.1 huB).2
      have hBne0 : specBlock6 K k B ≠ 0 := huB.ne_zero
      have hAne0 : specBlock6 K k A ≠ 0 := fun h => by
        rw [h, zero_mul] at hspec_mul
        exact hirr.ne_zero hspec_mul
      have hA2 : (specBlock6 K k A).totalDegree = 2 := by
        have := totalDegree_mul_eq hAne0 hBne0
        rw [← hspec_mul, hdeg2, hB0, add_zero] at this
        exact this.symm
      have hAle := totalDegree_specBlock6_le k A
      right; omega
  have hno_split : ∀ (X Y : MvPolynomial (Fin 6 × Fin 2) K), H_polyK K = X * Y →
      blockDegOf K 0 Y = 0 → ∀ k : Fin 6, k ≠ 0 → blockDegOf K k X = 0 → False := by
    intro X Y hXY hY0 k hk hXk
    let v00 : Fin 6 × Fin 2 → K := fun kc =>
      if kc.2 == 0 then ((P_sq (deg3Vert kc.1)).1 : K) else ((P_sq (deg3Vert kc.1)).2 : K)
    let v10 : Fin 6 × Fin 2 → K := fun kc =>
      if kc.2 == 0 then ((P_sq_shift1 0 (deg3Vert kc.1)).1 : K) else ((P_sq_shift1 0 (deg3Vert kc.1)).2 : K)
    let v01 : Fin 6 × Fin 2 → K := fun kc =>
      if kc.2 == 0 then ((P_sq_shift1 (deg3Vert k) (deg3Vert kc.1)).1 : K)
      else ((P_sq_shift1 (deg3Vert k) (deg3Vert kc.1)).2 : K)
    let v11 : Fin 6 × Fin 2 → K := fun kc =>
      if kc.2 == 0 then ((P_sq_shift2 0 (deg3Vert k) (deg3Vert kc.1)).1 : K)
      else ((P_sq_shift2 0 (deg3Vert k) (deg3Vert kc.1)).2 : K)
    have hY_00_10 : eval v10 Y = eval v00 Y :=
      eval_indep_block6 hY0 fun j c hj => by
        have hne : deg3Vert j ≠ 0 := fun h => hj (deg3Vert_inj h)
        simp [v10, v00, P_sq_shift1, hne]
    have hY_01_11 : eval v11 Y = eval v01 Y :=
      eval_indep_block6 hY0 fun j c hj => by
        have hne : deg3Vert j ≠ 0 := fun h => hj (deg3Vert_inj h)
        simp [v11, v01, P_sq_shift2, P_sq_shift1, hne]
    have hX_00_01 : eval v01 X = eval v00 X :=
      eval_indep_block6 hXk fun j c hj => by
        have hne : deg3Vert j ≠ deg3Vert k := fun h => hj (deg3Vert_inj h)
        simp [v01, v00, P_sq_shift1, hne]
    have hX_10_11 : eval v11 X = eval v10 X :=
      eval_indep_block6 hXk fun j c hj => by
        have hne : deg3Vert j ≠ deg3Vert k := fun h => hj (deg3Vert_inj h)
        simp [v11, v10, P_sq_shift2, P_sq_shift1, hne]
    have hminor0 : eval v00 (H_polyK K) * eval v11 (H_polyK K) -
        eval v10 (H_polyK K) * eval v01 (H_polyK K) = 0 := by
      rw [hXY, map_mul, map_mul, map_mul, map_mul, hY_00_10, hY_01_11, hX_00_01, hX_10_11]
      ring
    have hev00 : eval v00 (H_polyK K) = (((Matrix.of (pinnedMat P_sq)).det : ℤ) : K) :=
      eval_H_P_sq_int P_sq (fun a => by fin_cases a <;> rfl)
    have hev10 : eval v10 (H_polyK K) = (((Matrix.of (pinnedMat (P_sq_shift1 0))).det : ℤ) : K) :=
      eval_H_P_sq_int (P_sq_shift1 0) (fun a => by fin_cases a <;> rfl)
    have hev01 : eval v01 (H_polyK K) = (((Matrix.of (pinnedMat (P_sq_shift1 (deg3Vert k)))).det : ℤ) : K) :=
      eval_H_P_sq_int (P_sq_shift1 (deg3Vert k)) (fun a => by fin_cases k <;> fin_cases a <;> rfl)
    have hev11 : eval v11 (H_polyK K) = (((Matrix.of (pinnedMat (P_sq_shift2 0 (deg3Vert k)))).det : ℤ) : K) :=
      eval_H_P_sq_int (P_sq_shift2 0 (deg3Vert k)) (fun a => by fin_cases k <;> fin_cases a <;> rfl)
    let mZ : ℤ := (Matrix.of (pinnedMat P_sq)).det * (Matrix.of (pinnedMat (P_sq_shift2 0 (deg3Vert k)))).det -
        (Matrix.of (pinnedMat (P_sq_shift1 0))).det * (Matrix.of (pinnedMat (P_sq_shift1 (deg3Vert k)))).det
    have hmK0 : (mZ : K) = 0 := by
      dsimp only [mZ]; simp only [Int.cast_sub, Int.cast_mul]; rw [← hev00, ← hev10, ← hev01, ← hev11]; exact hminor0
    have hm_mod : (mZ : ZMod q) = (((#[0, 531221, 799660, 618082, 827748, 827294] : Array ℕ).getD k.1 0) : ZMod q) :=
      table2_mixed_minor_mod k hk
    have hpos : 0 < (#[0, 531221, 799660, 618082, 827748, 827294] : Array ℕ).getD k.1 0 ∧
        (#[0, 531221, 799660, 618082, 827748, 827294] : Array ℕ).getD k.1 0 < q := by
      fin_cases k
      · exact absurd rfl hk
      all_goals norm_num [q]
    exact int_ne_zero_of_zmod_q_ne_K (K := K) hpos.1 hpos.2 hm_mod hmK0
  have hunit_of_all_zero : ∀ P : MvPolynomial (Fin 6 × Fin 2) K,
      P ≠ 0 → (∀ k : Fin 6, blockDegOf K k P = 0) → IsUnit P := fun P hPne hall => by
    rw [isUnit_iff_totalDegree_zero]
    refine ⟨hPne, ?_⟩
    rw [totalDegree]
    apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun m hm => ?_
    rw [finsupp_sum_eq_degree, finsupp_degree_eq_sum_fintype, Fintype.sum_prod_type]
    have h0 : ∀ k : Fin 6, ∑ c : Fin 2, m (k, c) = 0 := fun k => by
      have hle : ∑ c : Fin 2, m (k, c) ≤ 0 :=
        hall k ▸ Finset.le_sup (f := fun n : Fin 6 × Fin 2 →₀ ℕ => ∑ c : Fin 2, n (k, c)) hm
      omega
    simp [h0]
  rcases hpart 0 with hA0 | hB0
  · left
    refine hunit_of_all_zero A hA_ne fun k => ?_
    by_cases hk : k = 0
    · exact hk ▸ hA0
    · rcases hpart k with hAk | hBk
      · exact hAk
      · exact False.elim (hno_split B A (by rw [hAB, mul_comm]) hA0 k hk hBk)
  · right
    refine hunit_of_all_zero B hB_ne fun k => ?_
    by_cases hk : k = 0
    · exact hk ▸ hB0
    · rcases hpart k with hAk | hBk
      · exact False.elim (hno_split A B hAB hB0 k hk hAk)
      · exact hBk

/-! ## Section 3: Irreducibility of the Multihomogenization `Hh` over Any Char-0 Field -/

/-- Multihomogenized `Fh_poly` specialized at the 4 unit-square anchors `![0,0,1], ![1,0,1], ![1,1,1], ![0,1,1]`. -/
noncomputable def Hh_poly : MvPolynomial (Fin 6 × Fin 3) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun (vc : Fin 10 × Fin 3) =>
      match vSplitEquiv.symm vc.1 with
      | Sum.inl k => MvPolynomial.X (k, vc.2)
      | Sum.inr a =>
        MvPolynomial.C (match vc.2 with | 0 => (sqAncCoord a).1 | 1 => (sqAncCoord a).2 | 2 => 1))
    Fh_poly

noncomputable def Hh_polyK (K : Type*) [Field K] : MvPolynomial (Fin 6 × Fin 3) K :=
  MvPolynomial.map (Int.castRingHom K) Hh_poly

/-- Dehomogenization `z_k ↦ 1` on `Fin 6 × Fin 3 → Fin 6 × Fin 2`. -/
noncomputable def dehomog6 (K : Type*) [Field K] :
    MvPolynomial (Fin 6 × Fin 3) K →+* MvPolynomial (Fin 6 × Fin 2) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun kc =>
    match kc.2 with
    | 0 => MvPolynomial.X (kc.1, 0)
    | 1 => MvPolynomial.X (kc.1, 1)
    | 2 => 1

private theorem dehomog6_Hh_polyK (K : Type*) [Field K] :
    dehomog6 K (Hh_polyK K) = H_polyK K := by
  let lhs := (dehomog6 K).comp (MvPolynomial.map (Int.castRingHom K))
  change lhs Hh_poly = MvPolynomial.map (Int.castRingHom K) H_poly
  have hcomp : ∀ P : MvPolynomial (Fin 10 × Fin 3) ℤ,
      lhs (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun vc : Fin 10 × Fin 3 =>
          match vSplitEquiv.symm vc.1 with
          | Sum.inl k => X (k, vc.2)
          | Sum.inr a => C (match vc.2 with | 0 => (sqAncCoord a).1 | 1 => (sqAncCoord a).2 | 2 => 1)) P) =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom K))
        (fun vc : Fin 10 × Fin 3 =>
          match vSplitEquiv.symm vc.1 with
          | Sum.inl k =>
            match vc.2 with
            | 0 => X (k, (0 : Fin 2))
            | 1 => X (k, (1 : Fin 2))
            | 2 => 1
          | Sum.inr a => C (match vc.2 with | 0 => ((sqAncCoord a).1 : K) | 1 => ((sqAncCoord a).2 : K) | 2 => 1)) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C z => simp [lhs, dehomog6]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p vc hp =>
      rw [map_mul, map_mul, map_mul, hp]; congr 1
      rw [eval₂Hom_X', eval₂Hom_X']
      rcases vc with ⟨v, c⟩
      fin_cases v <;> fin_cases c <;> simp [lhs, dehomog6, vSplitEquiv, sqAncCoord]
  rw [Hh_poly, hcomp Fh_poly]
  have hR : MvPolynomial.map (Int.castRingHom K) H_poly =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom K))
        (fun vc : Fin 10 × Fin 2 =>
          match vSplitEquiv.symm vc.1 with
          | Sum.inl k => X (k, vc.2)
          | Sum.inr a => C (if vc.2 == 0 then ((sqAncCoord a).1 : K) else ((sqAncCoord a).2 : K))) F_poly := by
    have hc2 : ∀ P : MvPolynomial (Fin 10 × Fin 2) ℤ,
        MvPolynomial.map (Int.castRingHom K) (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun vc : Fin 10 × Fin 2 =>
            match vSplitEquiv.symm vc.1 with
            | Sum.inl k => X (k, vc.2)
            | Sum.inr a => C (if vc.2 == 0 then (sqAncCoord a).1 else (sqAncCoord a).2)) P) =
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom K))
          (fun vc : Fin 10 × Fin 2 =>
            match vSplitEquiv.symm vc.1 with
            | Sum.inl k => X (k, vc.2)
            | Sum.inr a => C (if vc.2 == 0 then ((sqAncCoord a).1 : K) else ((sqAncCoord a).2 : K))) P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C z => simp
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p vc hp =>
        rw [map_mul, map_mul, map_mul, hp]; congr 1
        rw [eval₂Hom_X', eval₂Hom_X']
        rcases vc with ⟨v, c⟩
        fin_cases v <;> fin_cases c <;> simp [vSplitEquiv, sqAncCoord]
    exact hc2 F_poly
  rw [hR, Fh_poly, map_sum]
  conv_rhs => rw [F_poly.as_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eval₂Hom_monomial, eval₂Hom_monomial]
  congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun v _ => ?_
  fin_cases v <;> simp [Fin.prod_univ_three, Fin.prod_univ_two, vSplitEquiv, sqAncCoord,
    homogExp_apply_0, homogExp_apply_1]

private theorem eval_Hh_monomial (m : Fin 10 × Fin 3 →₀ ℕ) (r : ℤ) :
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun vc : Fin 10 × Fin 3 =>
        match vSplitEquiv.symm vc.1 with
        | Sum.inl j => X (j, vc.2)
        | Sum.inr a => C (match vc.2 with | 0 => (sqAncCoord a).1 | 1 => (sqAncCoord a).2 | 2 => 1))
      (monomial m r) =
      monomial (Finsupp.equivFunOnFinite.symm fun jc : Fin 6 × Fin 3 => m (deg3Vert jc.1, jc.2))
        (r * ∏ a : Fin 4,
          (sqAncCoord a).1 ^ m (ancVert a, 0) * (sqAncCoord a).2 ^ m (ancVert a, 1)) := by
  let φ : MvPolynomial (Fin 10 × Fin 3) ℤ →+* MvPolynomial (Fin 6 × Fin 3) ℤ :=
    eval₂Hom MvPolynomial.C fun vc =>
      match vSplitEquiv.symm vc.1 with
      | Sum.inl j => X (j, vc.2)
      | Sum.inr a => C (match vc.2 with | 0 => (sqAncCoord a).1 | 1 => (sqAncCoord a).2 | 2 => 1)
  change φ (monomial m r) = _
  rw [monomial_eq, map_mul, eval₂Hom_C, map_finsuppProd]
  simp only [map_pow]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fintype.prod_prod_type]
  have hsp : (∏ v : V, ∏ c : Fin 3, φ (X (v, c)) ^ m (v, c)) =
      (∏ j : Fin 6, ∏ c : Fin 3, X (j, c) ^ m (deg3Vert j, c)) *
      C (∏ a : Fin 4, (sqAncCoord a).1 ^ m (ancVert a, 0) * (sqAncCoord a).2 ^ m (ancVert a, 1)) := by
    rw [← Equiv.prod_comp vSplitEquiv, Fintype.prod_sum_type, map_prod]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun c _ => ?_
      have hs : vSplitEquiv.symm (vSplitEquiv (Sum.inl j)) = Sum.inl j := vSplitEquiv.symm_apply_apply _
      dsimp only [φ]
      rw [eval₂Hom_X', hs]
      rfl
    · refine Finset.prod_congr rfl fun a _ => ?_
      have hs : vSplitEquiv.symm (vSplitEquiv (Sum.inr a)) = Sum.inr a := vSplitEquiv.symm_apply_apply _
      rw [Fin.prod_univ_three]
      dsimp only [φ]
      rw [eval₂Hom_X', eval₂Hom_X', eval₂Hom_X', hs]
      simp [vSplitEquiv, map_mul, map_pow]
  rw [hsp, monomial_eq, map_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fintype.prod_prod_type]
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  ring

private theorem Hh_polyK_multihomog {K : Type*} [Field K] :
    ∀ n ∈ (Hh_polyK K).support, ∀ k : Fin 6, ∑ c : Fin 3, n (k, c) = 2 := by
  intro n hn k
  have hnZ : n ∈ Hh_poly.support := support_map_subset _ _ hn
  let φ : MvPolynomial (Fin 10 × Fin 3) ℤ →+* MvPolynomial (Fin 6 × Fin 3) ℤ :=
    eval₂Hom MvPolynomial.C fun vc =>
      match vSplitEquiv.symm vc.1 with
      | Sum.inl j => X (j, vc.2)
      | Sum.inr a => C (match vc.2 with | 0 => (sqAncCoord a).1 | 1 => (sqAncCoord a).2 | 2 => 1)
  have hsum : Hh_poly = ∑ m ∈ Fh_poly.support, φ (monomial m (Fh_poly.coeff m)) := by
    change φ Fh_poly = _; conv_lhs => rw [Fh_poly.as_sum, map_sum]
  rw [hsum] at hnZ
  rcases Finset.mem_biUnion.1 (support_sum hnZ) with ⟨m, hm, hnm⟩
  have hmon := eval_Hh_monomial m (Fh_poly.coeff m)
  change φ (monomial m (Fh_poly.coeff m)) = _ at hmon
  rw [hmon] at hnm
  have hmeq := Finset.mem_singleton.1 (support_monomial_subset hnm)
  subst hmeq
  have hm_hom := Fh_poly_multihomog m hm (deg3Vert k)
  have hbd : blockDeg (deg3Vert k) = 2 := by fin_cases k <;> decide
  simpa [Fin.sum_univ_three, add_assoc, hbd] using hm_hom

/-- `Hh_polyK K` is irreducible over EVERY field `K` of characteristic 0. -/
theorem Hh_polyK_irreducible (K : Type*) [Field K] [CharZero K] :
    Irreducible (Hh_polyK K) := by
  have hirrH := H_polyK_irreducible K
  have hHh_ne : Hh_polyK K ≠ 0 := fun h0 => hirrH.ne_zero (by rw [← dehomog6_Hh_polyK K, h0, map_zero])
  have hHh_not_unit : ¬ IsUnit (Hh_polyK K) := fun hu =>
    hirrH.not_isUnit (by rw [← dehomog6_Hh_polyK K]; exact hu.map (dehomog6 K))
  refine ⟨hHh_not_unit, fun A B hAB => ?_⟩
  have hA_ne : A ≠ 0 := fun h => hHh_ne (by simp [hAB, h])
  have hB_ne : B ≠ 0 := fun h => hHh_ne (by simp [hAB, h])
  have hhom_block : ∀ k : Fin 6, ∃ dA dB : ℕ, dA + dB = 2 ∧
      (∀ m ∈ A.support, ∑ c : Fin 3, m (k, c) = dA) ∧
      (∀ m ∈ B.support, ∑ c : Fin 3, m (k, c) = dB) := fun k => by
    let e := splitBlockAlgEquiv (ι := Fin 6) (τ := Fin 3) K k
    have hmul : e (Hh_polyK K) = e A * e B := by rw [hAB, map_mul]
    have hHh_hom : (e A * e B).IsHomogeneous 2 := by
      rw [← hmul, isHomogeneous_splitBlockAlgEquiv_iff]; exact fun m hm => Hh_polyK_multihomog m hm k
    have hAe : e A ≠ 0 := (map_ne_zero_iff _ e.injective).2 hA_ne
    have hBe : e B ≠ 0 := (map_ne_zero_iff _ e.injective).2 hB_ne
    obtain ⟨hAh, hBh⟩ := homogeneous_of_mul_homogeneous hHh_hom hAe hBe
    have hsum : (e A).totalDegree + (e B).totalDegree = 2 := by
      rw [← totalDegree_mul_eq hAe hBe]
      exact hHh_hom.totalDegree (mul_ne_zero hAe hBe)
    exact ⟨(e A).totalDegree, (e B).totalDegree, hsum,
      (isHomogeneous_splitBlockAlgEquiv_iff K k A _).1 hAh,
      (isHomogeneous_splitBlockAlgEquiv_iff K k B _).1 hBh⟩
  have hnot_zk : ∀ k : Fin 6, ¬ (X (k, (2 : Fin 3)) : MvPolynomial (Fin 6 × Fin 3) K) ∣ Hh_polyK K := by
    intro k ⟨Q, hQ⟩
    have hH_le1 : blockDegOf K k (H_polyK K) ≤ 1 := by
      have hsub : ∀ m ∈ (H_polyK K).support, ∑ c : Fin 2, m (k, c) ≤ 1 := by
        intro m hm
        rw [← dehomog6_Hh_polyK K, hQ] at hm
        have hsumQ : dehomog6 K (X (k, (2 : Fin 3)) * Q) =
            ∑ n ∈ Q.support, dehomog6 K (monomial (n + Finsupp.single (k, (2 : Fin 3)) 1) (Q.coeff n)) := by
          conv_lhs => rw [Q.as_sum, Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [X, monomial_mul_monomial, one_mul, add_comm]
        rw [hsumQ] at hm
        rcases Finset.mem_biUnion.1 (support_sum hm) with ⟨n, hn, hmn⟩
        have hns : n + Finsupp.single (k, (2 : Fin 3)) 1 ∈ (Hh_polyK K).support := by
          rw [hQ, mem_support_iff]
          have hcoeff : (X (k, (2 : Fin 3)) * Q).coeff (n + Finsupp.single (k, (2 : Fin 3)) 1) = Q.coeff n := by
            rw [X, mul_comm, coeff_mul_monomial, mul_one]
          rw [hcoeff]
          exact mem_support_iff.1 hn
        have hn2 : ∑ c : Fin 3, (n + Finsupp.single (k, (2 : Fin 3)) 1 : Fin 6 × Fin 3 →₀ ℕ) (k, c) = 2 :=
          Hh_polyK_multihomog _ hns k
        have hn_deg1 : n (k, 0) + n (k, 1) ≤ 1 := by
          rw [Fin.sum_univ_three] at hn2; simp at hn2; omega
        have hmon_deh : dehomog6 K (monomial (n + Finsupp.single (k, (2 : Fin 3)) 1) (Q.coeff n)) =
            monomial (Finsupp.equivFunOnFinite.symm fun jc : Fin 6 × Fin 2 =>
              if jc.2 == 0 then n (jc.1, 0) else n (jc.1, 1)) (Q.coeff n) := by
          dsimp only [dehomog6]
          rw [eval₂Hom_monomial, monomial_eq]
          congr 1
          rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fintype.prod_prod_type, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun j _ => ?_
          simp only [Fin.prod_univ_three, Fin.prod_univ_two, Finsupp.coe_equivFunOnFinite_symm,
            Finsupp.add_apply, Finsupp.single_apply, beq_self_eq_true, ↓reduceIte,
            one_pow, mul_one]
          have h0 : ¬ ((k, (2 : Fin 3)) = (j, (0 : Fin 3))) := by intro h; cases h
          have h1 : ¬ ((k, (2 : Fin 3)) = (j, (1 : Fin 3))) := by intro h; cases h
          have h10 : ((1 : Fin 2) == 0) = false := by decide
          simp [h0, h1, h10]
        rw [hmon_deh] at hmn
        have hmeq := Finset.mem_singleton.1 (support_monomial_subset hmn)
        subst hmeq
        have h10 : ((1 : Fin 2) == 0) = false := by decide
        simpa [Fin.sum_univ_two, h10] using hn_deg1
      rw [blockDegOf]; exact Finset.sup_le hsub
    have hsp := totalDegree_specBlock6_le k (H_polyK K)
    have h2 := (specBlock6_H_irreducible (K := K) k).2
    omega
  have hunit_of_dehomog_unit : ∀ P : MvPolynomial (Fin 6 × Fin 3) K, P ∣ Hh_polyK K →
      (∀ k : Fin 6, ∃ d : ℕ, ∀ m ∈ P.support, ∑ c : Fin 3, m (k, c) = d) →
      IsUnit (dehomog6 K P) → IsUnit P := by
    intro P hP_dvd hP_hom hu
    have hc : dehomog6 K P = C ((dehomog6 K P).coeff 0) :=
      totalDegree_eq_zero_iff_eq_C.1 (isUnit_iff_totalDegree_zero.1 hu).2
    have hPne : P ≠ 0 := fun h => hHh_ne (by rcases hP_dvd with ⟨Q, hQ⟩; simp [hQ, h])
    choose d hd using hP_hom
    have hdeh_coeff : ∀ m ∈ P.support,
        (dehomog6 K P).coeff (Finsupp.equivFunOnFinite.symm fun jc : Fin 6 × Fin 2 =>
          if jc.2 == 0 then m (jc.1, 0) else m (jc.1, 1)) = P.coeff m := by
      intro m hm
      let m_xy : Fin 6 × Fin 2 →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm fun jc => if jc.2 == 0 then m (jc.1, 0) else m (jc.1, 1)
      conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
      have hterm : ∀ n ∈ P.support,
          (dehomog6 K (monomial n (P.coeff n))).coeff m_xy = if n = m then P.coeff n else 0 := fun n hn => by
        have hmon : dehomog6 K (monomial n (P.coeff n)) =
            monomial (Finsupp.equivFunOnFinite.symm fun jc : Fin 6 × Fin 2 =>
              if jc.2 == 0 then n (jc.1, 0) else n (jc.1, 1)) (P.coeff n) := by
          dsimp only [dehomog6]
          rw [eval₂Hom_monomial, monomial_eq]
          congr 1
          rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fintype.prod_prod_type, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun j _ => ?_
          simp [Fin.prod_univ_three, Fin.prod_univ_two]
        rw [hmon, coeff_monomial]
        by_cases heq : (Finsupp.equivFunOnFinite.symm fun jc : Fin 6 × Fin 2 =>
            if jc.2 == 0 then n (jc.1, 0) else n (jc.1, 1)) = m_xy
        · have hnm : n = m := by
            ext ⟨j, c⟩
            have h0 : n (j, 0) = m (j, 0) := by
              have := congr_arg (fun f : Fin 6 × Fin 2 →₀ ℕ => f (j, 0)) heq; simpa [m_xy] using this
            have h1 : n (j, 1) = m (j, 1) := by
              have := congr_arg (fun f : Fin 6 × Fin 2 →₀ ℕ => f (j, 1)) heq
              have h10 : ((1 : Fin 2) == 0) = false := by decide
              simpa [m_xy, h10] using this
            have hdn := hd j n hn; rw [Fin.sum_univ_three] at hdn
            have hdm := hd j m hm; rw [Fin.sum_univ_three] at hdm
            match c with
            | 0 => exact h0
            | 1 => exact h1
            | 2 => omega
          simp only [heq, ↓reduceIte]
          simp only [hnm, ↓reduceIte]
        · have hne : n ≠ m := fun hnm => heq (by subst hnm; rfl)
          simp only [heq, ↓reduceIte]
          simp only [hne, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single m (fun _ _ h => by simp [h]) (fun h => absurd hm h)]
      simp
    have hxy0 : ∀ m ∈ P.support, ∀ k : Fin 6, m (k, 0) = 0 ∧ m (k, 1) = 0 := by
      intro m hm k
      have hc_ne : (dehomog6 K P).coeff (Finsupp.equivFunOnFinite.symm fun jc : Fin 6 × Fin 2 =>
          if jc.2 == 0 then m (jc.1, 0) else m (jc.1, 1)) ≠ 0 := by
        rw [hdeh_coeff m hm]; exact mem_support_iff.1 hm
      rw [hc, coeff_C] at hc_ne
      have h0 : (Finsupp.equivFunOnFinite.symm fun jc : Fin 6 × Fin 2 =>
          if jc.2 == 0 then m (jc.1, 0) else m (jc.1, 1)) = 0 := by
        by_contra hne
        have hne' : ¬ ((0 : Fin 6 × Fin 2 →₀ ℕ) = Finsupp.equivFunOnFinite.symm fun jc : Fin 6 × Fin 2 =>
            if jc.2 == 0 then m (jc.1, 0) else m (jc.1, 1)) := Ne.symm hne
        simp only [hne', ↓reduceIte] at hc_ne
        exact hc_ne rfl
      have h10 : ((1 : Fin 2) == 0) = false := by decide
      constructor
      · have := congr_arg (fun f : Fin 6 × Fin 2 →₀ ℕ => f (k, 0)) h0; simpa using this
      · have := congr_arg (fun f : Fin 6 × Fin 2 →₀ ℕ => f (k, 1)) h0; simpa [h10] using this
    have hd0 : ∀ k : Fin 6, d k = 0 := fun k => by
      by_contra hne
      have hpos : 1 ≤ d k := by omega
      have hdvd : (X (k, (2 : Fin 3)) : MvPolynomial (Fin 6 × Fin 3) K) ∣ P := by
        refine ⟨∑ m ∈ P.support, monomial (m - Finsupp.single (k, 2) 1) (P.coeff m), ?_⟩
        conv_lhs => rw [P.as_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [X, monomial_mul_monomial, one_mul]
        apply congr_arg (fun e => monomial e (P.coeff m))
        have hmk2 : m (k, 2) = d k := by
          have := hd k m hm; rw [Fin.sum_univ_three] at this
          have ⟨h0, h1⟩ := hxy0 m hm k
          omega
        ext jc
        change m jc = (Finsupp.single (k, (2 : Fin 3)) 1) jc + (m jc - (Finsupp.single (k, (2 : Fin 3)) 1) jc)
        by_cases hkc : (k, (2 : Fin 3)) = jc
        · subst hkc; simp; omega
        · simp [hkc]
      exact hnot_zk k (dvd_trans hdvd hP_dvd)
    rw [isUnit_iff_totalDegree_zero]
    refine ⟨hPne, ?_⟩
    rw [totalDegree]
    apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun m hm => ?_
    rw [finsupp_sum_eq_degree, finsupp_degree_eq_sum_fintype, Fintype.sum_prod_type]
    have h0 : ∀ k : Fin 6, ∑ c : Fin 3, m (k, c) = 0 := fun k => by
      rw [hd k m hm, hd0 k]
    simp [h0]
  have hdeh : H_polyK K = dehomog6 K A * dehomog6 K B := by
    rw [← dehomog6_Hh_polyK K, hAB, map_mul]
  rcases hirrH.isUnit_or_isUnit hdeh with huA | huB
  · left
    exact hunit_of_dehomog_unit A ⟨B, hAB⟩ (fun k => by
      obtain ⟨dA, _, _, hA, _⟩ := hhom_block k; exact ⟨dA, hA⟩) huA
  · right
    exact hunit_of_dehomog_unit B ⟨A, by rw [hAB, mul_comm]⟩ (fun k => by
      obtain ⟨_, dB, _, _, hB⟩ := hhom_block k; exact ⟨dB, hB⟩) huB

/-! ## Section 4: Polynomial Projective Frame `T_num`, UFD Lift, and Table 3 -/

/-- The 4-anchor polynomial ring `R_anc K = K[p₁, p₃, p₅, p₇]`. -/
abbrev R_anc (K : Type*) [Field K] := MvPolynomial (Fin 4 × Fin 3) K

/-- Generic homogeneous anchor vectors `p₁, p₃, p₅, p₇ : Fin 3 → R_anc K`. -/
noncomputable def ancVec (K : Type*) [Field K] (a : Fin 4) (c : Fin 3) : R_anc K :=
  MvPolynomial.X (a, c)

/-- The 4 anchor 3×3 determinant polynomials `Δ_{ijk} ∈ R_anc K`. -/
noncomputable def Δ135 (K : Type*) [Field K] : R_anc K := det3 (ancVec K 0) (ancVec K 1) (ancVec K 2)
noncomputable def Δ137 (K : Type*) [Field K] : R_anc K := det3 (ancVec K 0) (ancVec K 1) (ancVec K 3)
noncomputable def Δ157 (K : Type*) [Field K] : R_anc K := det3 (ancVec K 0) (ancVec K 2) (ancVec K 3)
noncomputable def Δ357 (K : Type*) [Field K] : R_anc K := det3 (ancVec K 1) (ancVec K 2) (ancVec K 3)

noncomputable def D_anc (K : Type*) [Field K] : R_anc K :=
  Δ135 K * Δ137 K * Δ157 K * Δ357 K

/-- Polynomial frame matrix `T_num ∈ M₃(R_anc K)` mapping the unit square
    `![0,0,1], ![1,0,1], ![1,1,1], ![0,1,1]` to `Δ₃₅₇ p₁, Δ₁₅₇ p₃, Δ₁₃₇ p₅, Δ₁₃₅ p₇`. -/
noncomputable def T_num (K : Type*) [Field K] : Matrix (Fin 3) (Fin 3) (R_anc K) :=
  Matrix.of fun r c =>
    match c with
    | 0 => Δ157 K * ancVec K 1 r - Δ357 K * ancVec K 0 r
    | 1 => Δ135 K * ancVec K 3 r - Δ357 K * ancVec K 0 r
    | 2 => Δ357 K * ancVec K 0 r

private theorem T_num_mulVec_sq (K : Type*) [Field K] :
    T_num K *ᵥ ![0, 0, 1] = Δ357 K • ancVec K 0 ∧
    T_num K *ᵥ ![1, 0, 1] = Δ157 K • ancVec K 1 ∧
    T_num K *ᵥ ![1, 1, 1] = Δ137 K • ancVec K 2 ∧
    T_num K *ᵥ ![0, 1, 1] = Δ135 K • ancVec K 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext r; simp [T_num, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · funext r; simp [T_num, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · funext r
    match r with
    | 0 =>
      dsimp only [T_num, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_three]
      change (Δ157 K * ancVec K 1 0 - Δ357 K * ancVec K 0 0) * 1 +
          (Δ135 K * ancVec K 3 0 - Δ357 K * ancVec K 0 0) * 1 +
          (Δ357 K * ancVec K 0 0) * 1 = Δ137 K * ancVec K 2 0
      simp only [Δ157, Δ135, Δ357, Δ137, det3, det_of_3x3]
      ring
    | 1 =>
      dsimp only [T_num, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_three]
      change (Δ157 K * ancVec K 1 1 - Δ357 K * ancVec K 0 1) * 1 +
          (Δ135 K * ancVec K 3 1 - Δ357 K * ancVec K 0 1) * 1 +
          (Δ357 K * ancVec K 0 1) * 1 = Δ137 K * ancVec K 2 1
      simp only [Δ157, Δ135, Δ357, Δ137, det3, det_of_3x3]
      ring
    | 2 =>
      dsimp only [T_num, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_three]
      change (Δ157 K * ancVec K 1 2 - Δ357 K * ancVec K 0 2) * 1 +
          (Δ135 K * ancVec K 3 2 - Δ357 K * ancVec K 0 2) * 1 +
          (Δ357 K * ancVec K 0 2) * 1 = Δ137 K * ancVec K 2 2
      simp only [Δ157, Δ135, Δ357, Δ137, det3, det_of_3x3]
      ring
  · funext r; simp [T_num, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem det_T_num (K : Type*) [Field K] : (T_num K).det = D_anc K := by
  rw [Matrix.det_fin_three]
  simp only [T_num, D_anc, Δ135, Δ137, Δ157, Δ357, det3, det_of_3x3, Matrix.of_apply]
  ring

private theorem D_anc_ne_zero (K : Type*) [Field K] : D_anc K ≠ 0 := by
  intro h0
  let ev : Fin 4 × Fin 3 → K := fun ac =>
    match ac.2 with | 0 => ((sqAncCoord ac.1).1 : K) | 1 => ((sqAncCoord ac.1).2 : K) | 2 => 1
  have h1 := congr_arg (MvPolynomial.eval ev) h0
  simp [D_anc, Δ135, Δ137, Δ157, Δ357, det3, det_of_3x3, ancVec, ev, sqAncCoord] at h1

/-- Universal irreducibility of any 3×3 determinant `det3 (ancVec K a) (ancVec K b) (ancVec K c)`
    for distinct `a, b, c : Fin 4` in `R_anc K`. -/
private theorem det3_poly_irreducible (K : Type*) [Field K] {a b c : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Irreducible (det3 (ancVec K a) (ancVec K b) (ancVec K c)) := by
  let f : R_anc K := ancVec K b 1 * ancVec K c 2 - ancVec K b 2 * ancVec K c 1
  let g : R_anc K :=
    -(ancVec K a 1 * (ancVec K b 0 * ancVec K c 2 - ancVec K b 2 * ancVec K c 0)) +
    ancVec K a 2 * (ancVec K b 0 * ancVec K c 1 - ancVec K b 1 * ancVec K c 0)
  have hdet_eq : det3 (ancVec K a) (ancVec K b) (ancVec K c) = f * X (a, (0 : Fin 3)) + g := by
    simp only [det3, det_of_3x3, f, g, ancVec]
    ring
  rw [hdet_eq]
  have hf_irr : Irreducible f := by
    have hf_eq : f = X (b, (1 : Fin 3)) * X (c, (2 : Fin 3)) + (-(X (b, (2 : Fin 3)) * X (c, (1 : Fin 3)))) := by
      simp [f, ancVec]; ring
    rw [hf_eq]
    refine MvPolynomial.irreducible_mul_X_add (X (b, (1 : Fin 3))) (-(X (b, (2 : Fin 3)) * X (c, (1 : Fin 3))))
      (c, (2 : Fin 3)) (X_ne_zero _) ?_ ?_ ?_
    · rw [vars_X]; simp [hbc.symm]
    · intro hmem
      have h1 := vars_neg (X (b, (2 : Fin 3)) * X (c, (1 : Fin 3)) : R_anc K)
      rw [h1] at hmem
      rcases Finset.mem_union.1 (vars_mul _ _ hmem) with h2 | h2
      · rw [vars_X, Finset.mem_singleton] at h2; cases h2; exact hbc rfl
      · rw [vars_X, Finset.mem_singleton] at h2; cases h2
    · have hXb_irr : Irreducible (X (b, (1 : Fin 3)) : R_anc K) := by
        have := MvPolynomial.irreducible_mul_X_add (1 : R_anc K) 0 (b, (1 : Fin 3)) one_ne_zero
          (by simp) (by simp) isRelPrime_one_left
        simpa using this
      have hnot_dvd : ¬ (X (b, (1 : Fin 3)) : R_anc K) ∣ -(X (b, (2 : Fin 3)) * X (c, (1 : Fin 3))) := by
        rintro ⟨Q, hQ⟩
        let ev : Fin 4 × Fin 3 → K := fun x => if x = (b, (1 : Fin 3)) then 0 else 1
        have h1 := congr_arg (MvPolynomial.eval ev) hQ
        have hne1 : (b, (2 : Fin 3)) ≠ (b, (1 : Fin 3)) := by simp
        have hne2 : (c, (1 : Fin 3)) ≠ (b, (1 : Fin 3)) := fun h => hbc (congrArg Prod.fst h).symm
        simp [ev, hne1, hne2] at h1
      intro u hu1 hu2
      rcases hu1 with ⟨w, hw⟩
      rcases hXb_irr.isUnit_or_isUnit hw with hu | hwu
      · exact hu
      · exfalso; apply hnot_dvd
        rcases hwu with ⟨wu, rfl⟩
        rcases hu2 with ⟨v, hv⟩
        refine ⟨v * ↑wu⁻¹, ?_⟩
        rw [hv, hw]
        calc u * v = u * v * ((wu : R_anc K) * ↑wu⁻¹) := by simp
          _ = u * ↑wu * (v * ↑wu⁻¹) := by ring
  have hnot_f_dvd_g : ¬ f ∣ g := by
    rintro ⟨Q, hQ⟩
    let ev : Fin 4 × Fin 3 → K := fun x =>
      if x = (a, (2 : Fin 3)) ∨ x = (b, (0 : Fin 3)) ∨ x = (c, (1 : Fin 3)) then 1 else 0
    have h1 := congr_arg (MvPolynomial.eval ev) hQ
    have hf0 : eval ev f = 0 := by
      simp [f, ancVec, ev, hbc, hbc.symm, hab.symm, hac.symm]
    have hg1 : eval ev g = 1 := by
      simp [g, ancVec, ev, hbc, hbc.symm, hab, hab.symm, hac, hac.symm]
    rw [map_mul, hf0, zero_mul, hg1] at h1
    exact one_ne_zero h1
  have hf_rel_g : IsRelPrime f g := by
    intro u hu1 hu2
    rcases hu1 with ⟨w, hw⟩
    rcases hf_irr.isUnit_or_isUnit hw with hu | hwu
    · exact hu
    · exfalso; apply hnot_f_dvd_g
      rcases hwu with ⟨wu, rfl⟩
      rcases hu2 with ⟨v, hv⟩
      refine ⟨v * ↑wu⁻¹, ?_⟩
      rw [hv, hw]
      calc u * v = u * v * ((wu : R_anc K) * ↑wu⁻¹) := by simp
        _ = u * ↑wu * (v * ↑wu⁻¹) := by ring
  have mem_vars_sub : ∀ {p q : R_anc K} {x : Fin 4 × Fin 3}, x ∈ (p - q).vars → x ∈ p.vars ∨ x ∈ q.vars := by
    intro p q x hx
    rw [sub_eq_add_neg] at hx
    rcases Finset.mem_union.1 (vars_add_subset p (-q) hx) with h | h
    · exact Or.inl h
    · rw [vars_neg] at h; exact Or.inr h
  refine MvPolynomial.irreducible_mul_X_add f g (a, (0 : Fin 3)) hf_irr.ne_zero ?_ ?_ hf_rel_g
  · intro hmem
    have h1 : f.vars ⊆ ({(b, (1 : Fin 3)), (c, (2 : Fin 3)), (b, (2 : Fin 3)), (c, (1 : Fin 3))} : Finset _) := by
      intro x hx
      rcases mem_vars_sub hx with h | h
      · rcases Finset.mem_union.1 (vars_mul _ _ h) with h' | h'
        · simp only [ancVec, vars_X, Finset.mem_singleton] at h'; simp [h']
        · simp only [ancVec, vars_X, Finset.mem_singleton] at h'; simp [h']
      · rcases Finset.mem_union.1 (vars_mul _ _ h) with h' | h'
        · simp only [ancVec, vars_X, Finset.mem_singleton] at h'; simp [h']
        · simp only [ancVec, vars_X, Finset.mem_singleton] at h'; simp [h']
    have := h1 hmem
    simp [hab, hac] at this
  · intro hmem
    have h1 : g.vars ⊆ ({(a, (1 : Fin 3)), (a, (2 : Fin 3)), (b, (0 : Fin 3)), (b, (1 : Fin 3)),
        (b, (2 : Fin 3)), (c, (0 : Fin 3)), (c, (1 : Fin 3)), (c, (2 : Fin 3))} : Finset _) := by
      intro x hx
      rcases Finset.mem_union.1 (vars_add_subset _ _ hx) with h | h
      · rw [vars_neg] at h
        rcases Finset.mem_union.1 (vars_mul _ _ h) with h' | h'
        · simp only [ancVec, vars_X, Finset.mem_singleton] at h'; simp [h']
        · rcases mem_vars_sub h' with h'' | h''
          · rcases Finset.mem_union.1 (vars_mul _ _ h'') with h''' | h''' <;>
              (simp only [ancVec, vars_X, Finset.mem_singleton] at h'''; simp [h'''])
          · rcases Finset.mem_union.1 (vars_mul _ _ h'') with h''' | h''' <;>
              (simp only [ancVec, vars_X, Finset.mem_singleton] at h'''; simp [h'''])
      · rcases Finset.mem_union.1 (vars_mul _ _ h) with h' | h'
        · simp only [ancVec, vars_X, Finset.mem_singleton] at h'; simp [h']
        · rcases mem_vars_sub h' with h'' | h''
          · rcases Finset.mem_union.1 (vars_mul _ _ h'') with h''' | h''' <;>
              (simp only [ancVec, vars_X, Finset.mem_singleton] at h'''; simp [h'''])
          · rcases Finset.mem_union.1 (vars_mul _ _ h'') with h''' | h''' <;>
              (simp only [ancVec, vars_X, Finset.mem_singleton] at h'''; simp [h'''])
    have := h1 hmem
    simp [hab, hac] at this

private def splitFullEquiv : Fin 10 × Fin 3 ≃ (Fin 6 × Fin 3) ⊕ (Fin 4 × Fin 3) where
  toFun vc :=
    match vSplitEquiv.symm vc.1 with
    | Sum.inl k => Sum.inl (k, vc.2)
    | Sum.inr a => Sum.inr (a, vc.2)
  invFun
    | Sum.inl kc => (deg3Vert kc.1, kc.2)
    | Sum.inr ac => (ancVert ac.1, ac.2)
  left_inv vc := by rcases vc with ⟨v, c⟩; fin_cases v <;> rfl
  right_inv x := by rcases x with ⟨k, c⟩ | ⟨a, c⟩ <;> [fin_cases k; fin_cases a] <;> rfl

private noncomputable def splitFullAlgEquiv (K : Type*) [Field K] :
    MvPolynomial (Fin 10 × Fin 3) K ≃ₐ[K] MvPolynomial (Fin 6 × Fin 3) (R_anc K) :=
  (renameEquiv K splitFullEquiv).trans (sumAlgEquiv K (Fin 6 × Fin 3) (Fin 4 × Fin 3))

/-- `Fh` over `K`. -/
noncomputable def Fh_K (K : Type*) [Field K] : MvPolynomial (Fin 10 × Fin 3) K :=
  MvPolynomial.map (Int.castRingHom K) Fh_poly

/-- `F` over `K`. -/
noncomputable def F_K (K : Type*) [Field K] : MvPolynomial (Fin 10 × Fin 2) K :=
  MvPolynomial.map (Int.castRingHom K) F_poly

private theorem Fh_T_num_identity (K : Type*) [Field K] :
    let Fh_split : MvPolynomial (Fin 6 × Fin 3) (R_anc K) := splitFullAlgEquiv K (Fh_K K)
    let subT : MvPolynomial (Fin 6 × Fin 3) (R_anc K) →ₐ[R_anc K] MvPolynomial (Fin 6 × Fin 3) (R_anc K) :=
      MvPolynomial.aeval fun kc => ∑ r : Fin 3, C (T_num K kc.2 r) * X (kc.1, r)
    subT Fh_split = C (D_anc K ^ 5) * MvPolynomial.map (C : K →+* R_anc K) (Hh_polyK K) := by
  intro Fh_split subT
  let S := MvPolynomial (Fin 6 × Fin 3) (R_anc K)
  let T_S : Matrix (Fin 3) (Fin 3) S := (T_num K).map C
  let Q_sq : HomogPlacement S := fun v c =>
    match vSplitEquiv.symm v with
    | Sum.inl k => X (k, c)
    | Sum.inr a =>
      match c with
      | 0 => ((sqAncCoord a).1 : S)
      | 1 => ((sqAncCoord a).2 : S)
      | 2 => 1
  let P_anc_Tw : HomogPlacement S := fun v =>
    match vSplitEquiv.symm v with
    | Sum.inl k => T_S *ᵥ (fun c => X (k, c))
    | Sum.inr a => fun c => C (ancVec K a c)
  let scale : V → S := fun v =>
    match vSplitEquiv.symm v with
    | Sum.inl _ => 1
    | Sum.inr a =>
      match a with
      | 0 => C (Δ357 K)
      | 1 => C (Δ157 K)
      | 2 => C (Δ137 K)
      | 3 => C (Δ135 K)
  have hT_eq : (fun v => T_S *ᵥ Q_sq v) = fun v => scale v • P_anc_Tw v := by
    have ⟨h0, h1, h2, h3⟩ := T_num_mulVec_sq K
    funext v c
    fin_cases v
    · simp [Q_sq, P_anc_Tw, scale, vSplitEquiv]
    · have := congr_arg (fun p : R_anc K => (C p : S)) (congrFun h0 c)
      simpa [Q_sq, P_anc_Tw, scale, vSplitEquiv, sqAncCoord, T_S, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] using this
    · simp [Q_sq, P_anc_Tw, scale, vSplitEquiv]
    · have := congr_arg (fun p : R_anc K => (C p : S)) (congrFun h1 c)
      simpa [Q_sq, P_anc_Tw, scale, vSplitEquiv, sqAncCoord, T_S, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] using this
    · simp [Q_sq, P_anc_Tw, scale, vSplitEquiv]
    · have := congr_arg (fun p : R_anc K => (C p : S)) (congrFun h2 c)
      simpa [Q_sq, P_anc_Tw, scale, vSplitEquiv, sqAncCoord, T_S, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] using this
    · simp [Q_sq, P_anc_Tw, scale, vSplitEquiv]
    · have := congr_arg (fun p : R_anc K => (C p : S)) (congrFun h3 c)
      simpa [Q_sq, P_anc_Tw, scale, vSplitEquiv, sqAncCoord, T_S, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] using this
    · simp [Q_sq, P_anc_Tw, scale, vSplitEquiv]
    · simp [Q_sq, P_anc_Tw, scale, vSplitEquiv]
  have hcov := Fh_gl3_covariance T_S Q_sq
  rw [hT_eq, evalFh_scale_vertex] at hcov
  have hprod_scale : (∏ v : V, scale v ^ blockDeg v) = C (D_anc K ^ 3) := by
    have hprod10 : ∀ f : V → S, (∏ v : V, f v) =
        f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 := fun f => by
      have hu : (Finset.univ : Finset V) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
      rw [hu]; simp [mul_assoc]
    have hbd : blockDeg 0 = 2 ∧ blockDeg 1 = 3 ∧ blockDeg 2 = 2 ∧ blockDeg 3 = 3 ∧
        blockDeg 4 = 2 ∧ blockDeg 5 = 3 ∧ blockDeg 6 = 2 ∧ blockDeg 7 = 3 ∧
        blockDeg 8 = 2 ∧ blockDeg 9 = 2 := by decide
    rw [hprod10]
    rw [hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2.1, hbd.2.2.2.2.1, hbd.2.2.2.2.2.1,
      hbd.2.2.2.2.2.2.1, hbd.2.2.2.2.2.2.2.1, hbd.2.2.2.2.2.2.2.2.1, hbd.2.2.2.2.2.2.2.2.2]
    change (1 : S) ^ 2 * C (Δ357 K) ^ 3 * 1 ^ 2 * C (Δ157 K) ^ 3 * 1 ^ 2 *
        C (Δ137 K) ^ 3 * 1 ^ 2 * C (Δ135 K) ^ 3 * 1 ^ 2 * 1 ^ 2 = C (D_anc K ^ 3)
    simp only [one_pow, one_mul, mul_one, ← map_pow, ← map_mul, D_anc]
    apply congrArg (C : R_anc K →+* S)
    ring
  have hdet_TS : T_S.det = C (D_anc K) := by
    have hm := (RingHom.map_det (C : R_anc K →+* S) (T_num K)).symm
    rw [det_T_num K] at hm
    simpa [T_S, RingHom.mapMatrix_apply] using hm
  have hevL : evalFh P_anc_Tw = subT Fh_split := by
    dsimp only [evalFh, Fh_split, Fh_K]
    have hcomp : ∀ P : MvPolynomial (Fin 10 × Fin 3) ℤ,
        subT (splitFullAlgEquiv K (MvPolynomial.map (Int.castRingHom K) P)) =
          aeval (Function.uncurry P_anc_Tw) P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C z => simp [splitFullAlgEquiv, subT]
      | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
      | mul_X p vc hp =>
        rw [map_mul, map_mul, map_mul, map_mul, hp]
        refine congrArg (aeval (Function.uncurry P_anc_Tw) p * ·) ?_
        rcases vc with ⟨v, c⟩
        dsimp only [splitFullAlgEquiv, subT]
        rw [map_X, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, aeval_X]
        fin_cases v <;>
          simp [splitFullEquiv, vSplitEquiv, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, P_anc_Tw, T_S,
            ancVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact (hcomp Fh_poly).symm
  have hevR : evalFh Q_sq = MvPolynomial.map (C : K →+* R_anc K) (Hh_polyK K) := by
    dsimp only [evalFh, Hh_polyK, Hh_poly]
    have hcomp : ∀ P : MvPolynomial (Fin 10 × Fin 3) ℤ,
        MvPolynomial.map (C : K →+* R_anc K) (MvPolynomial.map (Int.castRingHom K)
          (eval₂Hom MvPolynomial.C (fun vc : Fin 10 × Fin 3 =>
            match vSplitEquiv.symm vc.1 with
            | Sum.inl k => X (k, vc.2)
            | Sum.inr a => C (match vc.2 with | 0 => (sqAncCoord a).1 | 1 => (sqAncCoord a).2 | 2 => 1)) P)) =
          aeval (Function.uncurry Q_sq) P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C z => simp
      | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
      | mul_X p vc hp =>
        rw [map_mul, map_mul, map_mul, map_mul, hp]
        refine congrArg (aeval (Function.uncurry Q_sq) p * ·) ?_
        rw [eval₂Hom_X', aeval_X]
        rcases vc with ⟨v, c⟩
        fin_cases v <;> fin_cases c <;> simp [vSplitEquiv, Q_sq, sqAncCoord]
    exact (hcomp Fh_poly).symm
  rw [hprod_scale, hdet_TS, hevL, hevR] at hcov
  have hD3_ne : (C (D_anc K ^ 3) : S) ≠ 0 := by
    intro h0; exact pow_ne_zero 3 (D_anc_ne_zero K) (C_eq_zero.1 h0)
  have hpow : (C (D_anc K) : S) ^ 8 * MvPolynomial.map (C : K →+* R_anc K) (Hh_polyK K) =
      C (D_anc K ^ 3) * (C (D_anc K ^ 5) * MvPolynomial.map (C : K →+* R_anc K) (Hh_polyK K)) := by
    rw [← map_pow, ← mul_assoc, ← map_mul, ← pow_add]
  rw [hpow] at hcov
  exact mul_left_cancel₀ hD3_ne hcov

private theorem Fh_sp_irreducible_over_Kanc (K : Type*) [Field K] [CharZero K] :
    Irreducible (MvPolynomial.map (algebraMap (R_anc K) (FractionRing (R_anc K)))
      (splitFullAlgEquiv K (Fh_K K))) := by
  let Fh_sp : MvPolynomial (Fin 6 × Fin 3) (R_anc K) := splitFullAlgEquiv K (Fh_K K)
  let ι : R_anc K →+* FractionRing (R_anc K) := algebraMap (R_anc K) (FractionRing (R_anc K))
  have hι_inj : Function.Injective ι := IsFractionRing.injective (R_anc K) (FractionRing (R_anc K))
  let mapK : MvPolynomial (Fin 6 × Fin 3) (R_anc K) →+*
      MvPolynomial (Fin 6 × Fin 3) (FractionRing (R_anc K)) := MvPolynomial.map ι
  have hCharZero : CharZero (FractionRing (R_anc K)) :=
    charZero_of_injective_algebraMap (by
      have h1 : Function.Injective (C : K →+* R_anc K) := C_injective (Fin 4 × Fin 3) K
      have h2 : Function.Injective (algebraMap ℤ K) := fun a b h => Int.cast_injective (α := K) h
      have hcomp : algebraMap ℤ (FractionRing (R_anc K)) = (ι.comp C).comp (algebraMap ℤ K) := by
        ext; simp
      rw [hcomp]
      exact hι_inj.comp (h1.comp h2))
  change Irreducible (mapK Fh_sp)
  let K_anc := FractionRing (R_anc K)
  let T_inv_mat : Matrix (Fin 3) (Fin 3) K_anc := ((T_num K).map ι)⁻¹
  have hT_det_ne : ((T_num K).map ι).det ≠ 0 := by
    have hm := (RingHom.map_det ι (T_num K)).symm
    rw [det_T_num K] at hm
    have h1 : ((T_num K).map ι).det = ι (D_anc K) := by simpa [RingHom.mapMatrix_apply] using hm
    rw [h1]
    exact (map_ne_zero_iff ι hι_inj).2 (D_anc_ne_zero K)
  have hT_mul_inv : ((T_num K).map ι) * T_inv_mat = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hT_det_ne)
  have hT_inv_mul : T_inv_mat * ((T_num K).map ι) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hT_det_ne)
  let Φ : MvPolynomial (Fin 6 × Fin 3) K_anc →ₐ[K_anc] MvPolynomial (Fin 6 × Fin 3) K_anc :=
    MvPolynomial.aeval fun kc => ∑ r : Fin 3, C (ι (T_num K kc.2 r)) * X (kc.1, r)
  let Ψ : MvPolynomial (Fin 6 × Fin 3) K_anc →ₐ[K_anc] MvPolynomial (Fin 6 × Fin 3) K_anc :=
    MvPolynomial.aeval fun kc => ∑ r : Fin 3, C (T_inv_mat kc.2 r) * X (kc.1, r)
  have hΦΨ : ∀ P, Φ (Ψ P) = P := by
    intro P
    change (Φ.comp Ψ) P = (AlgHom.id K_anc _) P
    congr 1; apply MvPolynomial.algHom_ext; rintro ⟨k, c⟩
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Φ, Ψ, aeval_X, map_sum, map_mul, aeval_C,
      algebraMap_eq]
    calc ∑ r : Fin 3, C (T_inv_mat c r) * ∑ s : Fin 3, C (ι (T_num K r s)) * X (k, s)
        = ∑ s : Fin 3, C (∑ r : Fin 3, T_inv_mat c r * ι (T_num K r s)) * X (k, s) := by
          simp only [Finset.mul_sum, map_sum, Finset.sum_mul, ← mul_assoc, ← map_mul]
          rw [Finset.sum_comm]
      _ = ∑ s : Fin 3, C ((1 : Matrix (Fin 3) (Fin 3) K_anc) c s) * X (k, s) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have h := congrFun (congrFun hT_inv_mul c) s
          rw [Matrix.mul_apply] at h
          simp only [Matrix.map_apply] at h
          rw [h]
      _ = X (k, c) := by
          rw [Finset.sum_eq_single c (fun s _ hs => by simp [Matrix.one_apply_ne' hs])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp
  have hΨΦ : ∀ P, Ψ (Φ P) = P := by
    intro P
    change (Ψ.comp Φ) P = (AlgHom.id K_anc _) P
    congr 1; apply MvPolynomial.algHom_ext; rintro ⟨k, c⟩
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Φ, Ψ, aeval_X, map_sum, map_mul, aeval_C,
      algebraMap_eq]
    calc ∑ r : Fin 3, C (ι (T_num K c r)) * ∑ s : Fin 3, C (T_inv_mat r s) * X (k, s)
        = ∑ s : Fin 3, C (∑ r : Fin 3, ι (T_num K c r) * T_inv_mat r s) * X (k, s) := by
          simp only [Finset.mul_sum, map_sum, Finset.sum_mul, ← mul_assoc, ← map_mul]
          rw [Finset.sum_comm]
      _ = ∑ s : Fin 3, C ((1 : Matrix (Fin 3) (Fin 3) K_anc) c s) * X (k, s) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have h := congrFun (congrFun hT_mul_inv c) s
          rw [Matrix.mul_apply] at h
          simp only [Matrix.map_apply] at h
          rw [h]
      _ = X (k, c) := by
          rw [Finset.sum_eq_single c (fun s _ hs => by simp [Matrix.one_apply_ne' hs])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp
  let Φeq : MvPolynomial (Fin 6 × Fin 3) K_anc ≃ₐ[K_anc] MvPolynomial (Fin 6 × Fin 3) K_anc :=
    AlgEquiv.ofAlgHom Φ Ψ (AlgHom.ext hΦΨ) (AlgHom.ext hΨΦ)
  have hΦ_Fh : Φeq (mapK Fh_sp) = C (ι (D_anc K ^ 5)) * Hh_polyK K_anc := by
    have hid := congr_arg mapK (Fh_T_num_identity K)
    have hL : mapK ((MvPolynomial.aeval fun kc : Fin 6 × Fin 3 =>
        ∑ r : Fin 3, C (T_num K kc.2 r) * X (kc.1, r)) Fh_sp) = Φeq (mapK Fh_sp) := by
      have hcomp : ∀ P : MvPolynomial (Fin 6 × Fin 3) (R_anc K),
          mapK ((MvPolynomial.aeval fun kc : Fin 6 × Fin 3 =>
            ∑ r : Fin 3, C (T_num K kc.2 r) * X (kc.1, r)) P) = Φ (mapK P) := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C r => simp [mapK, Φ]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p kc hp =>
          rw [map_mul, map_mul, map_mul, map_mul, hp]; congr 1
          dsimp only [mapK, Φ]
          rw [map_X, aeval_X, aeval_X, map_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_mul, map_C, map_X]
      exact hcomp Fh_sp
    have hR : mapK (C (D_anc K ^ 5) * MvPolynomial.map (C : K →+* R_anc K) (Hh_polyK K)) =
        C (ι (D_anc K ^ 5)) * Hh_polyK K_anc := by
      rw [map_mul, map_C]
      refine congrArg (C (ι (D_anc K ^ 5)) * ·) ?_
      have hmap_gen : ∀ P : MvPolynomial (Fin 6 × Fin 3) ℤ,
          mapK (MvPolynomial.map (C : K →+* R_anc K) (MvPolynomial.map (Int.castRingHom K) P)) =
            MvPolynomial.map (Int.castRingHom K_anc) P := fun P => by
        dsimp only [mapK]
        rw [MvPolynomial.map_map, MvPolynomial.map_map]
        have hhom : (ι.comp (C : K →+* R_anc K)).comp (Int.castRingHom K) = Int.castRingHom K_anc :=
          Subsingleton.elim _ _
        exact congrArg (fun f => MvPolynomial.map f P) hhom
      exact hmap_gen Hh_poly
    rw [hL, hR] at hid
    exact hid
  have hHh_irr : Irreducible (Hh_polyK K_anc) := Hh_polyK_irreducible K_anc
  have hD5_unit : IsUnit (C (ι (D_anc K ^ 5)) : MvPolynomial (Fin 6 × Fin 3) K_anc) :=
    (isUnit_iff_ne_zero.2 ((map_ne_zero_iff ι hι_inj).2 (pow_ne_zero 5 (D_anc_ne_zero K)))).map C
  have hprod_irr : Irreducible (Φeq (mapK Fh_sp)) := by
    rw [hΦ_Fh]
    exact (associated_unit_mul_left (Hh_polyK K_anc) (C (ι (D_anc K ^ 5))) hD5_unit).symm.irreducible hHh_irr
  exact hprod_irr.of_map

private theorem Fh_sp_C_dvd_isUnit (K : Type*) [Field K] [CharZero K] (a : R_anc K)
    (hdvd : C a ∣ splitFullAlgEquiv K (Fh_K K)) : IsUnit a := by
  let e := splitFullAlgEquiv K
  let Fh_sp : MvPolynomial (Fin 6 × Fin 3) (R_anc K) := e (Fh_K K)
  rcases hdvd with ⟨B, hB⟩
  change Fh_sp = C a * B at hB
  let subT : MvPolynomial (Fin 6 × Fin 3) (R_anc K) →ₐ[R_anc K] MvPolynomial (Fin 6 × Fin 3) (R_anc K) :=
    MvPolynomial.aeval fun kc => ∑ r : Fin 3, C (T_num K kc.2 r) * X (kc.1, r)
  have hid : subT Fh_sp = C (D_anc K ^ 5) * MvPolynomial.map (C : K →+* R_anc K) (Hh_polyK K) :=
    Fh_T_num_identity K
  have hsubC : subT (C a) = C a := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hid2 : C a * subT B = C (D_anc K ^ 5) * MvPolynomial.map (C : K →+* R_anc K) (Hh_polyK K) := by
    calc C a * subT B = subT (C a) * subT B := by rw [hsubC]
      _ = subT (C a * B) := (map_mul subT _ _).symm
      _ = subT Fh_sp := by rw [← hB]
      _ = C (D_anc K ^ 5) * MvPolynomial.map (C : K →+* R_anc K) (Hh_polyK K) := hid
  let ev6 : Fin 6 × Fin 3 → R_anc K := fun kc =>
    match kc.2 with
    | 0 => ((P_sq (deg3Vert kc.1)).1 : R_anc K)
    | 1 => ((P_sq (deg3Vert kc.1)).2 : R_anc K)
    | 2 => 1
  have hev_Hh : MvPolynomial.eval ev6 (MvPolynomial.map (C : K →+* R_anc K) (Hh_polyK K)) =
      C (((Matrix.of (pinnedMat P_sq)).det : ℤ) : K) := by
    have h1 : MvPolynomial.eval ev6 (MvPolynomial.map (C : K →+* R_anc K) (Hh_polyK K)) =
        C (MvPolynomial.eval (fun kc : Fin 6 × Fin 3 =>
          match kc.2 with
          | 0 => ((P_sq (deg3Vert kc.1)).1 : K)
          | 1 => ((P_sq (deg3Vert kc.1)).2 : K)
          | 2 => 1) (Hh_polyK K)) := by
      have hcomp : ∀ P : MvPolynomial (Fin 6 × Fin 3) K,
          MvPolynomial.eval ev6 (MvPolynomial.map (C : K →+* R_anc K) P) =
            C (MvPolynomial.eval (fun kc : Fin 6 × Fin 3 =>
              match kc.2 with
              | 0 => ((P_sq (deg3Vert kc.1)).1 : K)
              | 1 => ((P_sq (deg3Vert kc.1)).2 : K)
              | 2 => 1) P) := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C r => simp
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p kc hp =>
          rw [map_mul, eval_mul, eval_mul, map_mul, hp]; congr 1
          rcases kc with ⟨k, c⟩; fin_cases c <;> simp [ev6]
      exact hcomp (Hh_polyK K)
    rw [h1]; congr 1
    have hdeh_ev : ∀ P : MvPolynomial (Fin 6 × Fin 3) K,
        MvPolynomial.eval (fun kc : Fin 6 × Fin 3 =>
          match kc.2 with
          | 0 => ((P_sq (deg3Vert kc.1)).1 : K)
          | 1 => ((P_sq (deg3Vert kc.1)).2 : K)
          | 2 => 1) P =
        MvPolynomial.eval (fun kc : Fin 6 × Fin 2 =>
          if kc.2 == 0 then ((P_sq (deg3Vert kc.1)).1 : K) else ((P_sq (deg3Vert kc.1)).2 : K))
          (dehomog6 K P) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C r => simp [dehomog6]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p kc hp =>
        rw [eval_mul, map_mul, eval_mul, hp]; congr 1
        rcases kc with ⟨k, c⟩; fin_cases c <;> simp [dehomog6]
    rw [hdeh_ev, dehomog6_Hh_polyK K]
    exact eval_H_P_sq_int P_sq (fun a => by fin_cases a <;> rfl)
  have hev_id : a * MvPolynomial.eval ev6 (subT B) =
      D_anc K ^ 5 * C (((-295822016 : ℤ) : K)) := by
    calc a * MvPolynomial.eval ev6 (subT B)
        = MvPolynomial.eval ev6 (C a) * MvPolynomial.eval ev6 (subT B) := by rw [eval_C]
      _ = MvPolynomial.eval ev6 (C a * subT B) := (map_mul _ _ _).symm
      _ = MvPolynomial.eval ev6 (C (D_anc K ^ 5) * MvPolynomial.map (C : K →+* R_anc K) (Hh_polyK K)) :=
          congr_arg (MvPolynomial.eval ev6) hid2
      _ = MvPolynomial.eval ev6 (C (D_anc K ^ 5)) *
          MvPolynomial.eval ev6 (MvPolynomial.map (C : K →+* R_anc K) (Hh_polyK K)) := map_mul _ _ _
      _ = D_anc K ^ 5 * C (((Matrix.of (pinnedMat P_sq)).det : ℤ) : K) := by rw [eval_C, hev_Hh]
      _ = D_anc K ^ 5 * C (((-295822016 : ℤ) : K)) := by rw [table1_det]
  have hc_ne : ((-295822016 : ℤ) : K) ≠ 0 := by norm_num
  have ha_dvd_D5 : a ∣ D_anc K ^ 5 := by
    refine ⟨C (((-295822016 : ℤ) : K)⁻¹) * MvPolynomial.eval ev6 (subT B), ?_⟩
    calc D_anc K ^ 5 = C (((-295822016 : ℤ) : K)⁻¹) * (D_anc K ^ 5 * C (((-295822016 : ℤ) : K))) := by
          rw [mul_left_comm, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, mul_one]
      _ = C (((-295822016 : ℤ) : K)⁻¹) * (a * MvPolynomial.eval ev6 (subT B)) := by rw [← hev_id]
      _ = a * (C (((-295822016 : ℤ) : K)⁻¹) * MvPolynomial.eval ev6 (subT B)) := by ring
  by_contra hnotu
  have ha_ne : a ≠ 0 := fun h0 => by
    rw [h0, zero_dvd_iff] at ha_dvd_D5
    exact pow_ne_zero 5 (D_anc_ne_zero K) ha_dvd_D5
  obtain ⟨p, hp_irr, hp_dvd_a⟩ := WfDvdMonoid.exists_irreducible_factor hnotu ha_ne
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.1 hp_irr
  have hp_dvd_D5 : p ∣ D_anc K ^ 5 := dvd_trans hp_dvd_a ha_dvd_D5
  have hp_dvd_D : p ∣ D_anc K := hp_prime.dvd_of_dvd_pow hp_dvd_D5
  have hΔ_dvd_a : Δ135 K ∣ a ∨ Δ137 K ∣ a ∨ Δ157 K ∣ a ∨ Δ357 K ∣ a := by
    have hassoc_dvd : ∀ Δ : R_anc K, Irreducible Δ → p ∣ Δ → Δ ∣ a := fun Δ hΔ hpd => by
      rcases hpd with ⟨w, hw⟩
      rcases hΔ.isUnit_or_isUnit hw with hpu | hwu
      · exact absurd hpu hp_irr.not_isUnit
      · rcases hwu with ⟨wu, rfl⟩
        rcases hp_dvd_a with ⟨v, hv⟩
        refine ⟨v * ↑wu⁻¹, ?_⟩
        rw [hv, hw]
        calc p * v = p * v * ((wu : R_anc K) * ↑wu⁻¹) := by simp
          _ = p * ↑wu * (v * ↑wu⁻¹) := by ring
    rw [D_anc] at hp_dvd_D
    rcases hp_prime.dvd_or_dvd hp_dvd_D with h123 | h4
    · rcases hp_prime.dvd_or_dvd h123 with h12 | h3
      · rcases hp_prime.dvd_or_dvd h12 with h1 | h2
        · exact Or.inl (hassoc_dvd _ (det3_poly_irreducible K (by decide) (by decide) (by decide)) h1)
        · exact Or.inr (Or.inl (hassoc_dvd _ (det3_poly_irreducible K (by decide) (by decide) (by decide)) h2))
      · exact Or.inr (Or.inr (Or.inl (hassoc_dvd _ (det3_poly_irreducible K (by decide) (by decide) (by decide)) h3)))
    · exact Or.inr (Or.inr (Or.inr (hassoc_dvd _ (det3_poly_irreducible K (by decide) (by decide) (by decide)) h4)))
  have heval_zero_of_C_dvd : ∀ Δ : R_anc K, C Δ ∣ Fh_sp →
      ∀ P : Fin 10 → ℤ × ℤ,
        MvPolynomial.eval (fun ac : Fin 4 × Fin 3 =>
          match ac.2 with
          | 0 => ((P (ancVert ac.1)).1 : K)
          | 1 => ((P (ancVert ac.1)).2 : K)
          | 2 => 1) Δ = 0 →
        evalF (fun v => (((P v).1 : K), ((P v).2 : K))) = 0 := by
    intro Δ ⟨Q, hQ⟩ P hΔ0
    let evA : Fin 4 × Fin 3 → K := fun ac =>
      match ac.2 with
      | 0 => ((P (ancVert ac.1)).1 : K)
      | 1 => ((P (ancVert ac.1)).2 : K)
      | 2 => 1
    let ev6P : Fin 6 × Fin 3 → K := fun kc =>
      match kc.2 with
      | 0 => ((P (deg3Vert kc.1)).1 : K)
      | 1 => ((P (deg3Vert kc.1)).2 : K)
      | 2 => 1
    let evTotal : MvPolynomial (Fin 6 × Fin 3) (R_anc K) →+* K :=
      MvPolynomial.eval₂Hom (MvPolynomial.eval evA) ev6P
    have hev_Fh : evTotal Fh_sp = evalF (fun v => (((P v).1 : K), ((P v).2 : K))) := by
      rw [← evalFh_lift_one]
      dsimp only [Fh_sp, Fh_K, evalFh]
      have hcomp : ∀ F : MvPolynomial (Fin 10 × Fin 3) ℤ,
          evTotal (e (MvPolynomial.map (Int.castRingHom K) F)) =
            aeval (Function.uncurry fun v => ![((P v).1 : K), ((P v).2 : K), 1]) F := by
        intro F
        induction F using MvPolynomial.induction_on with
        | C z => simp [evTotal, e, splitFullAlgEquiv]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p vc hp =>
          rw [map_mul, map_mul, map_mul, map_mul, hp]; congr 1
          rcases vc with ⟨v, c⟩
          dsimp only [e, splitFullAlgEquiv, evTotal]
          rw [map_X, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, aeval_X]
          fin_cases v <;> fin_cases c <;>
            simp [splitFullEquiv, vSplitEquiv, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, evA, ev6P,
              deg3Vert, ancVert]
      exact hcomp Fh_poly
    rw [← hev_Fh, hQ, map_mul]
    have hC0 : evTotal (C Δ) = 0 := by
      dsimp only [evTotal]
      rw [eval₂Hom_C]
      exact hΔ0
    rw [hC0, zero_mul]
  have hcontra_col : ∀ (a' b' c' d' : Fin 10) (detVal : ℤ),
      (Matrix.of (pinnedMat (P_sq_col a' b' c' d'))).det = detVal →
      detVal ≠ 0 →
      evalF (fun v => (((P_sq_col a' b' c' d' v).1 : K), ((P_sq_col a' b' c' d' v).2 : K))) ≠ 0 := by
    intro a' b' c' d' detVal hdet hne hF0
    have hD := eval_D_eq_mul_evalF
      (fun v => (((P_sq_col a' b' c' d' v).1 : K), ((P_sq_col a' b' c' d' v).2 : K)))
    rw [pinnedMatrixAt_1_3_eq_pinnedMat, hF0, mul_zero] at hD
    have hmat : Matrix.of (pinnedMat (fun v => (((P_sq_col a' b' c' d' v).1 : K),
        ((P_sq_col a' b' c' d' v).2 : K)))) =
        (Matrix.of (pinnedMat (P_sq_col a' b' c' d'))).map (Int.cast : ℤ → K) := by
      ext r c; simp [pinnedMat, rigidityEntry]
    rw [hmat, map_intCast_det_Z, hdet] at hD
    exact hne (Int.cast_eq_zero.1 hD)
  rcases hΔ_dvd_a with h1 | h2 | h3 | h4
  · have h0 := heval_zero_of_C_dvd (Δ135 K) (dvd_trans (map_dvd C h1) ⟨B, hB⟩) (P_sq_col 1 3 5 7)
      (by simp [Δ135, det3, det_of_3x3, ancVec, ancVert, P_sq_col])
    exact hcontra_col 1 3 5 7 (-1152553500) table3_135_det (by decide) h0
  · have h0 := heval_zero_of_C_dvd (Δ137 K) (dvd_trans (map_dvd C h2) ⟨B, hB⟩) (P_sq_col 1 3 7 5)
      (by simp [Δ137, det3, det_of_3x3, ancVec, ancVert, P_sq_col])
    exact hcontra_col 1 3 7 5 2725203600 table3_137_det (by decide) h0
  · have h0 := heval_zero_of_C_dvd (Δ157 K) (dvd_trans (map_dvd C h3) ⟨B, hB⟩) (P_sq_col 1 5 7 3)
      (by simp [Δ157, det3, det_of_3x3, ancVec, ancVert, P_sq_col])
    exact hcontra_col 1 5 7 3 9992129760 table3_157_det (by decide) h0
  · have h0 := heval_zero_of_C_dvd (Δ357 K) (dvd_trans (map_dvd C h4) ⟨B, hB⟩) (P_sq_col 3 5 7 1)
      (by simp [Δ357, det3, det_of_3x3, ancVec, ancVert, P_sq_col])
    exact hcontra_col 3 5 7 1 4007633760 table3_357_det (by decide) h0

/-- **Lemma 5.1 (Multihomogeneous form)**: `Fh_K K` is irreducible over EVERY field `K` of characteristic 0. -/
theorem Fh_K_irreducible (K : Type*) [Field K] [CharZero K] :
    Irreducible (Fh_K K) := by
  let e := splitFullAlgEquiv K
  suffices hirr : Irreducible (e (Fh_K K)) by
    exact hirr.of_map
  let Fh_sp : MvPolynomial (Fin 6 × Fin 3) (R_anc K) := e (Fh_K K)
  let ι : R_anc K →+* FractionRing (R_anc K) := algebraMap (R_anc K) (FractionRing (R_anc K))
  have hι_inj : Function.Injective ι := IsFractionRing.injective (R_anc K) (FractionRing (R_anc K))
  let mapK : MvPolynomial (Fin 6 × Fin 3) (R_anc K) →+*
      MvPolynomial (Fin 6 × Fin 3) (FractionRing (R_anc K)) := MvPolynomial.map ι
  have hirr_Kanc : Irreducible (mapK Fh_sp) := Fh_sp_irreducible_over_Kanc K
  have hFh_not_unit : ¬ IsUnit Fh_sp := fun hu => hirr_Kanc.not_isUnit (hu.map mapK)
  change Irreducible Fh_sp
  refine ⟨hFh_not_unit, fun A B hAB => ?_⟩
  have hmulK : mapK Fh_sp = mapK A * mapK B := by rw [hAB, map_mul]
  rcases hirr_Kanc.isUnit_or_isUnit hmulK with huA | huB
  · have hdegA : A.totalDegree = 0 := by
      have h0 := (isUnit_iff_totalDegree_zero.1 huA).2
      rw [totalDegree] at h0 ⊢
      have hsupp : (MvPolynomial.map ι A).support = A.support := support_map_of_injective A hι_inj
      change (MvPolynomial.map ι A).support.sup _ = 0 at h0
      rwa [hsupp] at h0
    have hAC : A = C (A.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 hdegA
    have hu : IsUnit (A.coeff 0) := Fh_sp_C_dvd_isUnit K (A.coeff 0) ⟨B, by change Fh_sp = _; rw [hAB, ← hAC]⟩
    exact Or.inl (by rw [hAC]; exact hu.map C)
  · have hdegB : B.totalDegree = 0 := by
      have h0 := (isUnit_iff_totalDegree_zero.1 huB).2
      rw [totalDegree] at h0 ⊢
      have hsupp : (MvPolynomial.map ι B).support = B.support := support_map_of_injective B hι_inj
      change (MvPolynomial.map ι B).support.sup _ = 0 at h0
      rwa [hsupp] at h0
    have hBC : B = C (B.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 hdegB
    have hu : IsUnit (B.coeff 0) := Fh_sp_C_dvd_isUnit K (B.coeff 0) ⟨A, by change Fh_sp = _; rw [hAB, mul_comm, ← hBC]⟩
    exact Or.inr (by rw [hBC]; exact hu.map C)

/-! ## Section 5: Dehomogenization to Affine `F_K` and Corollaries over `ℂ` and `ℝ` -/

/-- Multihomogenization of `P ∈ MvPolynomial (Fin 10 × Fin 2) K` to specified vertex multidegrees `d : V → ℕ`. -/
noncomputable def multihomog10 {K : Type*} [Field K] (d : V → ℕ)
    (P : MvPolynomial (Fin 10 × Fin 2) K) : MvPolynomial (Fin 10 × Fin 3) K :=
  ∑ m ∈ P.support,
    monomial (Finsupp.equivFunOnFinite.symm fun vc : Fin 10 × Fin 3 =>
      match vc.2 with
      | 0 => m (vc.1, 0)
      | 1 => m (vc.1, 1)
      | 2 => d vc.1 - (m (vc.1, 0) + m (vc.1, 1))) (P.coeff m)

/-- Dehomogenization `z_v ↦ 1` on `Fin 10 × Fin 3 → Fin 10 × Fin 2`. -/
noncomputable def dehomog10 (K : Type*) [Field K] :
    MvPolynomial (Fin 10 × Fin 3) K →+* MvPolynomial (Fin 10 × Fin 2) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun vc =>
    match vc.2 with
    | 0 => MvPolynomial.X (vc.1, 0)
    | 1 => MvPolynomial.X (vc.1, 1)
    | 2 => 1

private theorem dehomog10_multihomog10 {K : Type*} [Field K] (d : V → ℕ)
    (P : MvPolynomial (Fin 10 × Fin 2) K) :
    dehomog10 K (multihomog10 d P) = P := by
  dsimp only [multihomog10]
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only [dehomog10]
  rw [eval₂Hom_monomial, monomial_eq]
  congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp [Fin.prod_univ_three, Fin.prod_univ_two]

private theorem multihomog10_mul {K : Type*} [Field K] {dA dB : V → ℕ}
    {A B : MvPolynomial (Fin 10 × Fin 2) K}
    (hA : ∀ v : V, blockDegOf K v A ≤ dA v) (hB : ∀ v : V, blockDegOf K v B ≤ dB v) :
    multihomog10 (fun v => dA v + dB v) (A * B) = multihomog10 dA A * multihomog10 dB B := by
  let L := multihomog10 (fun v => dA v + dB v) (A * B)
  let R := multihomog10 dA A * multihomog10 dB B
  have hdeh : dehomog10 K L = dehomog10 K R := by
    rw [dehomog10_multihomog10, map_mul, dehomog10_multihomog10, dehomog10_multihomog10]
  have hL_hom : ∀ n ∈ L.support, ∀ v : V, n (v, 0) + n (v, 1) + n (v, 2) = dA v + dB v := by
    intro n hn v
    rcases Finset.mem_biUnion.1 (support_sum hn) with ⟨m, hm, hnm⟩
    have hmeq := Finset.mem_singleton.1 (support_monomial_subset hnm)
    subst hmeq
    have hmAB : m (v, 0) + m (v, 1) ≤ dA v + dB v := by
      have hsupp_mul := mem_support_iff.1 hm
      rw [coeff_mul] at hsupp_mul
      obtain ⟨⟨m1, m2⟩, hmem, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsupp_mul
      have hm1 : m1 ∈ A.support := mem_support_iff.2 (left_ne_zero_of_mul hnz)
      have hm2 : m2 ∈ B.support := mem_support_iff.2 (right_ne_zero_of_mul hnz)
      have hadd := Finset.mem_antidiagonal.1 hmem
      have h1 : m1 (v, 0) + m1 (v, 1) ≤ dA v := by
        have := le_trans (Finset.le_sup (f := fun x : Fin 10 × Fin 2 →₀ ℕ => ∑ c : Fin 2, x (v, c)) hm1) (hA v)
        simpa [Fin.sum_univ_two] using this
      have h2 : m2 (v, 0) + m2 (v, 1) ≤ dB v := by
        have := le_trans (Finset.le_sup (f := fun x : Fin 10 × Fin 2 →₀ ℕ => ∑ c : Fin 2, x (v, c)) hm2) (hB v)
        simpa [Fin.sum_univ_two] using this
      rw [← hadd]; simp; omega
    simp; omega
  have hR_hom : ∀ n ∈ R.support, ∀ v : V, n (v, 0) + n (v, 1) + n (v, 2) = dA v + dB v := by
    intro n hn v
    have hcoeff := mem_support_iff.1 hn
    rw [coeff_mul] at hcoeff
    obtain ⟨⟨n1, n2⟩, hmem, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    have hn1 : n1 ∈ (multihomog10 dA A).support := mem_support_iff.2 (left_ne_zero_of_mul hnz)
    have hn2 : n2 ∈ (multihomog10 dB B).support := mem_support_iff.2 (right_ne_zero_of_mul hnz)
    rcases Finset.mem_biUnion.1 (support_sum hn1) with ⟨m1, hm1, hn1m⟩
    rcases Finset.mem_biUnion.1 (support_sum hn2) with ⟨m2, hm2, hn2m⟩
    have h1eq := Finset.mem_singleton.1 (support_monomial_subset hn1m)
    have h2eq := Finset.mem_singleton.1 (support_monomial_subset hn2m)
    have h1le : m1 (v, 0) + m1 (v, 1) ≤ dA v := by
      have := le_trans (Finset.le_sup (f := fun x : Fin 10 × Fin 2 →₀ ℕ => ∑ c : Fin 2, x (v, c)) hm1) (hA v)
      simpa [Fin.sum_univ_two] using this
    have h2le : m2 (v, 0) + m2 (v, 1) ≤ dB v := by
      have := le_trans (Finset.le_sup (f := fun x : Fin 10 × Fin 2 →₀ ℕ => ∑ c : Fin 2, x (v, c)) hm2) (hB v)
      simpa [Fin.sum_univ_two] using this
    have hadd := Finset.mem_antidiagonal.1 hmem
    rw [← hadd, h1eq, h2eq]; simp; omega
  apply sub_eq_zero.1
  let D := L - R
  have hD_hom : ∀ n ∈ D.support, ∀ v : V, n (v, 0) + n (v, 1) + n (v, 2) = dA v + dB v := by
    intro n hn v
    have hLR : n ∈ L.support ∨ n ∈ R.support := by
      by_contra h
      push Not at h
      have hL0 : L.coeff n = 0 := notMem_support_iff.1 h.1
      have hR0 : R.coeff n = 0 := notMem_support_iff.1 h.2
      have hD0 : D.coeff n = 0 := by simp [D, hL0, hR0]
      exact (mem_support_iff.1 hn) hD0
    rcases hLR with hL' | hR'
    · exact hL_hom n hL' v
    · exact hR_hom n hR' v
  have hD_deh : dehomog10 K D = 0 := by rw [map_sub, hdeh, sub_self]
  by_contra hDne
  obtain ⟨n0, hn0⟩ := support_nonempty.2 hDne
  let n0_xy : Fin 10 × Fin 2 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun vc => if vc.2 == 0 then n0 (vc.1, 0) else n0 (vc.1, 1)
  have h0 := congr_arg (fun q : MvPolynomial (Fin 10 × Fin 2) K => q.coeff n0_xy) hD_deh
  rw [coeff_zero_eq] at h0
  conv_lhs at h0 => rw [D.as_sum, map_sum, coeff_sum]
  have hterm : ∀ n ∈ D.support,
      (dehomog10 K (monomial n (D.coeff n))).coeff n0_xy = if n = n0 then D.coeff n else 0 := fun n hn => by
    have hmon : dehomog10 K (monomial n (D.coeff n)) =
        monomial (Finsupp.equivFunOnFinite.symm fun vc : Fin 10 × Fin 2 =>
          if vc.2 == 0 then n (vc.1, 0) else n (vc.1, 1)) (D.coeff n) := by
      dsimp only [dehomog10]
      rw [eval₂Hom_monomial, monomial_eq]
      congr 1
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Fintype.prod_prod_type, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [Fin.prod_univ_three, Fin.prod_univ_two]
    rw [hmon, coeff_monomial]
    by_cases heq : (Finsupp.equivFunOnFinite.symm fun vc : Fin 10 × Fin 2 =>
        if vc.2 == 0 then n (vc.1, 0) else n (vc.1, 1)) = n0_xy
    · have hnn : n = n0 := by
        ext ⟨v, c⟩
        have h0' : n (v, 0) = n0 (v, 0) := by
          have := congr_arg (fun f : Fin 10 × Fin 2 →₀ ℕ => f (v, 0)) heq; simpa [n0_xy] using this
        have h1' : n (v, 1) = n0 (v, 1) := by
          have := congr_arg (fun f : Fin 10 × Fin 2 →₀ ℕ => f (v, 1)) heq
          have h10 : ((1 : Fin 2) == 0) = false := by decide
          simpa [n0_xy, h10] using this
        have hdn := hD_hom n hn v
        have hdn0 := hD_hom n0 hn0 v
        match c with
        | 0 => exact h0'
        | 1 => exact h1'
        | 2 => omega
      simp only [heq, ↓reduceIte]
      simp only [hnn, ↓reduceIte]
    · have hne : n ≠ n0 := fun hnn => heq (by subst hnn; rfl)
      simp only [heq, ↓reduceIte]
      simp only [hne, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single n0 (fun _ _ h => by simp [h]) (fun h => absurd hn0 h)] at h0
  simp only [↓reduceIte] at h0
  exact (mem_support_iff.1 hn0) h0

private theorem multihomog10_F_K {K : Type*} [Field K] [CharZero K] :
    multihomog10 blockDeg (F_K K) = Fh_K K := by
  dsimp only [multihomog10, F_K, Fh_K, Fh_poly]
  have hsupp : (MvPolynomial.map (Int.castRingHom K) F_poly).support = F_poly.support :=
    support_map_of_injective F_poly Int.cast_injective
  rw [hsupp, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_monomial, coeff_map]
  apply congr_arg (fun e => monomial e ((F_poly.coeff m : ℤ) : K))
  ext ⟨v, c⟩
  match c with
  | 0 => simp [homogExp_apply_0]
  | 1 => simp [homogExp_apply_1]
  | 2 => simp [homogExp_apply_2]

/-- **Lemma 5.1 (Affine form)**: `F_K K` is irreducible over EVERY field `K` of characteristic 0. -/
theorem F_K_irreducible (K : Type*) [Field K] [CharZero K] :
    Irreducible (F_K K) := by
  have hirr_Fh := Fh_K_irreducible K
  have hF_ne : F_K K ≠ 0 := fun h0 =>
    hirr_Fh.ne_zero (by rw [← multihomog10_F_K, h0]; simp [multihomog10])
  have hF_not_unit : ¬ IsUnit (F_K K) := fun hu => by
    have hd0 := (isUnit_iff_totalDegree_zero.1 hu).2
    have hF_C : F_K K = C ((F_K K).coeff 0) := totalDegree_eq_zero_iff_eq_C.1 hd0
    have h1 : evalF (fun v => (((P_sq v).1 : K), ((P_sq v).2 : K))) = (F_K K).coeff 0 := by
      have hev : evalF (fun v => (((P_sq v).1 : K), ((P_sq v).2 : K))) =
          MvPolynomial.eval (coordVec fun v => (((P_sq v).1 : K), ((P_sq v).2 : K))) (F_K K) := by
        rw [F_K, eval_map, evalF, aeval_def]; rfl
      conv_lhs => rw [hev, hF_C, eval_C]
    have h2 : evalF (fun v => (((P_with0 0 0 v).1 : K), ((P_with0 0 0 v).2 : K))) = (F_K K).coeff 0 := by
      have hev : evalF (fun v => (((P_with0 0 0 v).1 : K), ((P_with0 0 0 v).2 : K))) =
          MvPolynomial.eval (coordVec fun v => (((P_with0 0 0 v).1 : K), ((P_with0 0 0 v).2 : K))) (F_K K) := by
        rw [F_K, eval_map, evalF, aeval_def]; rfl
      conv_lhs => rw [hev, hF_C, eval_C]
    have hsq_ne : evalF (fun v => (((P_sq v).1 : K), ((P_sq v).2 : K))) ≠ 0 := by
      have hD := eval_D_eq_mul_evalF (fun v => (((P_sq v).1 : K), ((P_sq v).2 : K)))
      rw [pinnedMatrixAt_1_3_eq_pinnedMat] at hD
      have h13 : (((P_sq 3).1 : K) - ((P_sq 1).1 : K)) = 1 := by simp [P_sq]
      rw [h13, one_mul] at hD
      have hmat : Matrix.of (pinnedMat (fun v => (((P_sq v).1 : K), ((P_sq v).2 : K)))) =
          (Matrix.of (pinnedMat P_sq)).map (Int.cast : ℤ → K) := by ext r c; simp [pinnedMat, rigidityEntry]
      rw [hmat, map_intCast_det_Z, table1_det] at hD
      rw [← hD]; norm_num
    have h00_eq : evalF (fun v => (((P_with0 0 0 v).1 : K), ((P_with0 0 0 v).2 : K))) = 0 := by
      have hD := eval_D_eq_mul_evalF (fun v => (((P_with0 0 0 v).1 : K), ((P_with0 0 0 v).2 : K)))
      rw [pinnedMatrixAt_1_3_eq_pinnedMat] at hD
      have h13 : (((P_with0 0 0 3).1 : K) - ((P_with0 0 0 1).1 : K)) = 1 := by simp [P_with0]
      rw [h13, one_mul] at hD
      have hmat : Matrix.of (pinnedMat (fun v => (((P_with0 0 0 v).1 : K), ((P_with0 0 0 v).2 : K)))) =
          (Matrix.of (pinnedMat (P_with0 0 0))).map (Int.cast : ℤ → K) := by
        ext r c; simp [pinnedMat, rigidityEntry]
      rw [hmat, map_intCast_det_Z, a2_00_det] at hD
      simpa using hD.symm
    exact hsq_ne (h1.trans (h2.symm.trans h00_eq))
  refine ⟨hF_not_unit, fun A B hAB => ?_⟩
  have hA_ne : A ≠ 0 := fun h => hF_ne (by simp [hAB, h])
  have hB_ne : B ≠ 0 := fun h => hF_ne (by simp [hAB, h])
  have hle_bd : ∀ v : V, blockDegOf K v A + blockDegOf K v B ≤ blockDeg v := fun v => by
    rw [← blockDegOf_mul K v hA_ne hB_ne, ← hAB, blockDegOf]
    refine Finset.sup_le fun m hm => ?_
    have hmZ : m ∈ F_poly.support := support_map_subset _ _ hm
    have hle := F_poly_blockDeg_le v m hmZ
    change (∑ c : Fin 2, m (v, c)) ≤ deg v - 1
    rw [Fin.sum_univ_two]
    exact hle
  let dA : V → ℕ := fun v => blockDegOf K v A
  let dB : V → ℕ := fun v => blockDegOf K v B
  let z_ex : MvPolynomial (Fin 10 × Fin 3) K :=
    ∏ v : V, (X (v, (2 : Fin 3)) : MvPolynomial (Fin 10 × Fin 3) K) ^ (blockDeg v - (dA v + dB v))
  have hFh_fac : Fh_K K = z_ex * (multihomog10 dA A * multihomog10 dB B) := by
    rw [← multihomog10_mul (fun _ => le_rfl) (fun _ => le_rfl), ← hAB, ← multihomog10_F_K]
    dsimp only [multihomog10, z_ex]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hz_mon : (∏ v : V, (X (v, (2 : Fin 3)) : MvPolynomial (Fin 10 × Fin 3) K) ^
        (blockDeg v - (dA v + dB v))) =
        monomial (Finsupp.equivFunOnFinite.symm fun vc : Fin 10 × Fin 3 =>
          if vc.2 = 2 then blockDeg vc.1 - (dA vc.1 + dB vc.1) else 0) 1 := by
      rw [monomial_eq, map_one, one_mul,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp
    rw [hz_mon, monomial_mul_monomial, one_mul]
    apply congr_arg (fun e => monomial e ((F_K K).coeff m))
    have hle_m : ∀ v : V, m (v, 0) + m (v, 1) ≤ dA v + dB v := fun v => by
      rw [← blockDegOf_mul K v hA_ne hB_ne, ← hAB]
      have hsup := Finset.le_sup (f := fun n : Fin 10 × Fin 2 →₀ ℕ => ∑ c : Fin 2, n (v, c)) hm
      change (∑ c : Fin 2, m (v, c)) ≤ blockDegOf K v (F_K K) at hsup
      rw [Fin.sum_univ_two] at hsup
      exact hsup
    ext ⟨v, c⟩
    match c with
    | 0 => simp
    | 1 => simp
    | 2 =>
      have h1 := hle_m v
      have h2 := hle_bd v
      simp only [Finsupp.add_apply, Finsupp.coe_equivFunOnFinite_symm, ↓reduceIte]
      change blockDeg v - (m (v, 0) + m (v, 1)) =
        (blockDeg v - (dA v + dB v)) + (dA v + dB v - (m (v, 0) + m (v, 1)))
      dsimp only [dA, dB] at h1 h2 ⊢
      omega
  rcases hirr_Fh.isUnit_or_isUnit hFh_fac with huz | huAB
  · have hirr_prod : Irreducible (multihomog10 dA A * multihomog10 dB B) := by
      have hass : Associated (multihomog10 dA A * multihomog10 dB B) (Fh_K K) :=
        ⟨huz.unit, by rw [hFh_fac, mul_comm]; rfl⟩
      exact hass.symm.irreducible hirr_Fh
    rcases hirr_prod.isUnit_or_isUnit rfl with huA | huB
    · left; rw [← dehomog10_multihomog10 dA A]; exact huA.map (dehomog10 K)
    · right; rw [← dehomog10_multihomog10 dB B]; exact huB.map (dehomog10 K)
  · exfalso
    apply hF_not_unit
    have h := huAB.map (dehomog10 K)
    rwa [map_mul, dehomog10_multihomog10, dehomog10_multihomog10, ← hAB] at h

/-- **Lemma 5.1 over `ℂ`**: Both `Fh` and `F` are irreducible over `ℂ`. -/
theorem Fh_ℂ_irreducible : Irreducible (Fh_K ℂ) := Fh_K_irreducible ℂ
theorem F_ℂ_irreducible : Irreducible (F_K ℂ) := F_K_irreducible ℂ

/-- **Lemma 5.1 over `ℝ`**: `F` is irreducible over `ℝ`. -/
theorem F_ℝ_irreducible : Irreducible (F_K ℝ) := F_K_irreducible ℝ

/-- Master bundle for **Lemma 5.1**. -/
theorem lemma_5_1 :
    Irreducible (F_K ℂ) ∧ Irreducible (Fh_K ℂ) ∧ Irreducible (F_K ℝ) :=
  ⟨F_ℂ_irreducible, Fh_ℂ_irreducible, F_ℝ_irreducible⟩

end Karpenkov.Irreducibility
