import Karpenkov.MatrixCert
import Karpenkov.CertData1
import Karpenkov.CertData2
import Karpenkov.CertData4
import Karpenkov.CertData5
import Karpenkov.Graph
import Karpenkov.Rigidity
import Karpenkov.StrongEquations
import Karpenkov.Counterexample
import Karpenkov.Irreducibility
import Karpenkov.Smoothness
import Karpenkov.Strata
import Karpenkov.NoSingleEquation

/-!
# Complete Formalization of Karpenkov's Ten-Vertex Framework

This top-level module imports all components of the formalization and bundles the complete
statement of **Theorem 1.1** (parts (1), (2), (3)) together with **Remarks 3.1, 3.2, and 5.4**
from *Strong incidence equations and self-stress strata for Karpenkov's ten-vertex framework*,
against Oleg Karpenkov, *The combinatorial geometry of stresses in frameworks*
(arXiv:1512.02563v1 / DCG 2021).

## Module Overview
- `Karpenkov.Graph`: 10-vertex, 17-edge graph `G`, degree partition (`4` anchors of degree 4,
  `6` degree-3 vertices), 5-component separation, non-Hamiltonicity, 5-cycle `0-1-9-8-5-0`, and
  the combinatorial Lemma 4.1 bound.
- `Karpenkov.MatrixCert`, `Karpenkov.CertData1`, `Karpenkov.CertData2`, `Karpenkov.CertData4`,
  `Karpenkov.CertData5`: Exact integer/rational/polynomial/modular-inverse certificates
  (zero `native_decide`, zero `sorry`).
- `Karpenkov.Rigidity`: Rigidity matrix `R(P)`, tie-down polynomial `F_poly` (`deg 16`),
  projective homogenization `Fh_poly` (`deg 24`, multidegree `(2,3,2,3,2,3,2,3,2,2)`), and
  `GL₃`-covariance `Fh(T P) = (det T)^8 Fh(P)`.
- `Karpenkov.StrongEquations`: Strong projective incidence expressions, **Lemma 2.1**
  (`isClosed_solutionSet`, `isClosed_iUnion_solutionSet`), von Staudt projective chart
  arithmetic, **Lemma 4.1** (`no_frame_implies_stressed`), and **Theorem 1.1(1)**
  (`strongEquations_theorem`: 2730 strong equations cutting out `{F = 0}`).
- `Karpenkov.Counterexample`: One-parameter family `P(m)` (`P(19)` and `P(20)`),
  **Theorem 1.1(3)** (`theorem_1_1_part3`: refutation of Karpenkov's Conjecture 1 / `[4, Conjecture 8.6]`),
  **Remark 3.1** (`remark_3_1`: smoothness at `P(19)`), and **Remark 3.2** (`remark_3_2`:
  exact derivatives at `m = 19`).
- `Karpenkov.Irreducibility`: **Lemma 5.1** (`lemma_5_1`, `F_ℂ_irreducible`, `F_ℝ_irreducible`:
  absolute irreducibility of `F` and `Fh` over any characteristic-zero field `K`).
- `Karpenkov.Smoothness`: Smoothness locus `U_locus`, Eq. (5.1) (`U_locus_eq_gramAdj`),
  **Lemma 5.2** (`lemma_5_2`), and **Lemma 5.3** (`lemma_5_3_smooth_on_U`).
- `Karpenkov.Strata`: Self-stress strata classification, `C^ω` 19-manifold local graph charts
  (`U_locus_locally_smooth_graph_19`), codimension `≥ 2` Bézout elimination outside `U_locus`
  (`exists_elim_poly_of_bad_locus`, `dense_U_locus_in_smoothF`), openness of unstressed strata
  (`unstressed_stratum_isOpen`), Boolean strong-equation test for `U_locus`
  (`mem_U_locus_iff_boolean_strongEq`), **Remark 5.4** (`U_locus_not_closed_by_dilation`,
  `U_locus_not_relClosed_in_GP_smooth`), two-sided strata separation (`P_family_two_sides_distinct_strata`),
  and **Theorem 1.1(2)** (`theorem_1_1_part2`).
- `Karpenkov.NoSingleEquation`: **Non-existence of a single strong geometric equation and Cayley
  factorization** (`no_single_strong_equation_strong`, `no_single_strong_equation_for_stress_locus`,
  `no_cayley_factorization_Fh`, `no_cayley_product_factorization_Fh`, `no_cayley_factorization_F`,
  `no_cayley_product_factorization_F`, `admissibleZ_evalVec_H20_ne_zero`, `no_single_equation_master`).
-/

namespace Karpenkov

open Karpenkov.Graph Karpenkov.MatrixCert Karpenkov.Rigidity Karpenkov.StrongEquations
open Karpenkov.Counterexample Karpenkov.Irreducibility Karpenkov.Smoothness Karpenkov.Strata
open Karpenkov.NoSingleEquation
open scoped Topology ContDiff

/-- **Master Theorem (Theorem 1.1(1), (2), (3) + Remarks 3.1, 3.2, 5.4)**:
    Combines all main results into a single verified theorem:
    - **Part (1)**: `system2730` (2730 strong geometric equations) cuts out `{F = 0}` exactly,
      which coincides with the self-stress locus `{P | ∃ s ≠ 0, s ∈ StressSpace P}`.
    - **Part (2)**: `F` is absolutely irreducible (`ℂ` and `ℝ`); `U_locus` is nonempty, smooth,
      locally a `C^ω` 19-manifold graph, cut out by Eq. (5.1) and by the Boolean strong-equation
      test (`system2730` and `¬ systemGMinusE e` for all `e : E`); its connected components
      (equivalently connected components of `signClass σ`) are precisely the self-stress strata
      meeting `U_locus`; every stratum outside `{F = 0}` is open (dim 20); `{F = 0} \ U_locus`
      has codimension `≥ 2` (`U_locus` is dense in the smooth locus of `{F = 0}`).
    - **Part (3)**: Refutation of Karpenkov's `[4, Conjecture 8.6]` (Preprint 2 Conjecture 1):
      `NonParGPLocus` is not relatively closed in `GPLocus` (nor in `GPLocus ∩ {F = 0}`), so no
      strong geometric system and no finite union of strong systems can cut it out in `GPLocus`.
    - **Remarks 3.1, 3.2, 5.4**: Smoothness and exact derivatives along `P(m)` at `m = 19`,
      non-closedness of `U_locus` under positive dilations and inside `GPLocus ∩ Smooth(F = 0)`,
      and distinct strata on the two sides `m < 19` and `m > 19` of `P(19)`. -/
theorem theorem_1_1 :
    -- Theorem 1.1(1): Strong incidence equations for the self-stress locus
    (system2730.length = 2730 ∧
      solutionSet system2730 = {P : Placement ℝ | evalF P = 0} ∧
      {P : Placement ℝ | evalF P = 0} = {P : Placement ℝ | ∃ s : E → ℝ, s ≠ 0 ∧ s ∈ StressSpace P}) ∧
    -- Theorem 1.1(2): Absolute irreducibility (`Fh` & `F`), Eq. (5.1), smoothness, strata & Boolean test
    (Irreducible (Fh_K ℂ) ∧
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
        P ∈ solutionSet system2730 ∧ ∀ e : E, P ∉ solutionSet (systemGMinusE e))) ∧
    -- Smooth 19-manifold charts on `U_locus`, unconditional codimension `≥ 2` on `{F = 0} \ U_locus`
    -- (for all 20 coordinate projections, including `Sing(F = 0)`), density, and openness of dim-20 strata
    ((∀ P ∈ U_locus,
        ∃ (i₀ : Fin 20) (ψ : (Fin 19 → ℝ) → ℝ) (W : Set (Placement ℝ)) (r : ℝ),
          0 < r ∧ IsOpen W ∧ P ∈ W ∧
          ContDiffOn ℝ ω ψ (Metric.ball ((splitCoordEquiv i₀).symm P).1 r) ∧
          ψ ((splitCoordEquiv i₀).symm P).1 = ((splitCoordEquiv i₀).symm P).2 ∧
          (∀ Q ∈ W, Q ∈ U_locus ↔ evalF Q = 0) ∧
          (∀ Q ∈ W, evalF Q = 0 ↔ ψ ((splitCoordEquiv i₀).symm Q).1 = ((splitCoordEquiv i₀).symm Q).2) ∧
          W ∩ U_locus =
            (fun x => splitCoordEquiv i₀ (x, ψ x)) '' Metric.ball ((splitCoordEquiv i₀).symm P).1 r ∧
          W ∩ connectedComponentIn U_locus P =
            (fun x => splitCoordEquiv i₀ (x, ψ x)) '' Metric.ball ((splitCoordEquiv i₀).symm P).1 r) ∧
      (∀ i₀ : Fin 20, ∃ R : MvPolynomial (Fin 19) ℝ, R ≠ 0 ∧
        ∀ Q : Placement ℝ, evalF Q = 0 → Q ∉ U_locus →
          MvPolynomial.eval ((splitCoordEquiv i₀).symm Q).1 R = 0) ∧
      (∀ (i₀ : Fin 20) (ψ : (Fin 19 → ℝ) → ℝ) (x₀ : Fin 19 → ℝ) (r : ℝ), 0 < r →
        ¬ (∀ x ∈ Metric.ball x₀ r,
          evalF (splitCoordEquiv i₀ (x, ψ x)) = 0 ∧
          splitCoordEquiv i₀ (x, ψ x) ∉ U_locus)) ∧
      (∀ P : Placement ℝ, evalF P = 0 → fderiv ℝ (fun Q : Placement ℝ => evalF Q) P ≠ 0 →
        ∀ O : Set (Placement ℝ), IsOpen O → P ∈ O → (O ∩ U_locus).Nonempty) ∧
      (∀ S : Set (Placement ℝ), IsStratum S → ∀ P ∈ S, evalF P ≠ 0 → IsOpen S)) ∧
    -- Theorem 1.1(3): General position implies distinct vertices, and refutation of Conjecture 1 / [4, Conj. 8.6]
    ((∀ P ∈ GPLocus, HasDistinctVertices P) ∧
      (¬ ∃ K : Set (Placement ℝ), IsClosed K ∧ K ∩ GPLocus = NonParGPLocus) ∧
      (¬ ∃ K : Set (Placement ℝ), IsClosed K ∧ K ∩ (GPLocus ∩ {P | evalF P = 0}) = NonParGPLocus) ∧
      (¬ ∃ S : StrongSystem, solutionSet S ∩ GPLocus = NonParGPLocus) ∧
      (∀ {ι : Type*} [Finite ι], ¬ ∃ F : ι → StrongSystem,
        (⋃ i, solutionSet (F i)) ∩ GPLocus = NonParGPLocus) ∧
      (¬ ∃ S : Set StrongEq, solutionSetOf S ∩ GPLocus = NonParGPLocus) ∧
      (∀ {ι : Type*} [Finite ι], ¬ ∃ F : ι → Set StrongEq,
        (⋃ i, solutionSetOf (F i)) ∩ GPLocus = NonParGPLocus)) ∧
    -- Remarks 3.1, 3.2, and 5.4
    ((P_family 19 ∈ GPLocus ∧
        evalF (P_family 19) = 0 ∧
        fderiv ℝ (fun P : Placement ℝ => evalF P) (P_family 19) ≠ 0 ∧
        P_family 19 ∉ U_locus) ∧
      (HasDerivAt (fun m => (P_family m 0).2 - (P_family m 0).1 ^ 2) (-13914688 / 629163) 19 ∧
        (∀ e : E, 12 ≤ e.1 → normalizedCofStress 19 e = 0) ∧
        (∀ e : E, HasDerivAt (fun m => normalizedCofStress m e) (r19_deriv e : ℝ) 19) ∧
        deriv (fun m => normalizedCofStress m 12) 19 = -36043 / 279628 ∧
        deriv (fun m => normalizedCofStress m 13) 19 = 11039 / 279628 ∧
        deriv (fun m => normalizedCofStress m 14) 19 = 8113 / 11871 ∧
        deriv (fun m => normalizedCofStress m 15) 19 = -9044 / 11871 ∧
        deriv (fun m => normalizedCofStress m 16) 19 = 133 / 1319) ∧
      ((∀ t : ℝ, 0 < t → t • P_family 20 ∈ connectedComponentIn U_locus (P_family 20)) ∧
        Filter.Tendsto (fun t : ℝ => t • P_family 20) (𝓝[>] (0 : ℝ)) (𝓝 (0 : Placement ℝ)) ∧
        (0 : Placement ℝ) ∉ U_locus ∧
        ¬ IsClosed U_locus) ∧
      (¬ ∃ (C : Set (Placement ℝ)), IsClosed C ∧
        U_locus ∩ GPLocus = C ∩ (GPLocus ∩ {Q | evalF Q = 0 ∧ fderiv ℝ (fun R => evalF R) Q ≠ 0})) ∧
      (∀ {ι : Type*} [Finite ι] (sys : ι → StrongSystem), U_locus ≠ ⋃ i, solutionSet (sys i)) ∧
      (∀ {ι : Type*} [Finite ι] (sys : ι → Set StrongEq), U_locus ≠ ⋃ i, solutionSetOf (sys i)) ∧
      (∃ ε > 0,
        (∀ m : ℝ, 0 < |m - 19| → |m - 19| < ε → P_family m ∈ U_locus ∧ P_family m ∈ GPLocus) ∧
        (∀ m₁ m₂ : ℝ, 19 - ε < m₁ → m₁ < 19 → 19 < m₂ → m₂ < 19 + ε →
          normSign (P_family m₁) 12 = true ∧
          normSign (P_family m₂) 12 = false ∧
          connectedComponentIn U_locus (P_family m₁) ≠ connectedComponentIn U_locus (P_family m₂) ∧
          P_family 19 ∈ closure (connectedComponentIn U_locus (P_family m₁)) ∧
          P_family 19 ∈ closure (connectedComponentIn U_locus (P_family m₂))))) :=
  ⟨strongEquations_theorem,
    theorem_1_1_part2,
    ⟨fun _ hP => U_locus_locally_smooth_graph_19 hP,
      exists_elim_poly_of_bad_locus_all,
      fun i₀ ψ x₀ r hr => bad_locus_no_graph_19 i₀ ψ x₀ r hr,
      fun _ hF0 hsm _ hO hPO => dense_U_locus_in_smoothF hF0 hsm hO hPO,
      fun _ hS _ hPS hne => unstressed_stratum_isOpen hS hPS hne⟩,
    ⟨fun _ hP => GPLocus_subset_hasDistinctVertices hP, theorem_1_1_part3⟩,
    ⟨⟨U_locus_not_relClosed_in_GP_smooth.{0, 0}.1,
        U_locus_not_relClosed_in_GP_smooth.{0, 0}.2.1,
        remark_3_1,
        U_locus_not_relClosed_in_GP_smooth.{0, 0}.2.2.2.1⟩,
      remark_3_2,
      U_locus_not_closed_by_dilation,
      U_locus_not_relClosed_in_GP_smooth.{0, 0}.2.2.2.2.2.1,
      fun {_} _ => U_locus_not_relClosed_in_GP_smooth.{_, 0}.2.2.2.2.2.2.1,
      fun {_} _ => U_locus_not_relClosed_in_GP_smooth.{0, _}.2.2.2.2.2.2.2,
      P_family_two_sides_distinct_strata⟩⟩

/-- **Non-Existence of a Single Strong Geometric Equation and Cayley Factorization**:
    No single strong geometric equation `eq : StrongEq` (arbitrary depth/degree under the `⊤`/`true`
    convention) can be false on all unstressed placements while holding at `P(20)`. Consequently:
    - No single strong equation defines `{F = 0}` / `{W(P) ≠ 0}` in `(ℝ²)¹⁰` or `{Fh = 0}` in `(ℝP²)¹⁰`.
    - Neither `F^h` nor `F` admits an exact (`k = 1`) or radical (`k ≥ 1`) Cayley factorization
      (without using Lemma 5.1), nor even a finite product factorization `∏ i, Ẽ_i = c · (F^h)^k`
      or `∏ i, Ẽ_i^aff = c · F^k` (using Lemma 5.1) over any characteristic-zero field `K`.
    - Moreover, every admissible point/line subterm is nonzero at `P(20)`, ruling out even
      point-coincidence (`p₁ = p₂`) and line-coincidence (`l₁ = l₂`) conditions. -/
theorem no_single_equation :
    (∀ eq : StrongEq, (∀ P : Placement ℝ, evalF P ≠ 0 → ¬ eq.satisfies P) →
      ¬ eq.satisfies (P_family 20)) ∧
    (∀ {b : Bool} (e : GeomExpr b), AdmissibleZ e → evalVec e H20Homog ≠ 0) ∧
    (¬ ∃ eq : StrongEq, {P : Placement ℝ | eq.satisfies P} = {P : Placement ℝ | evalF P = 0}) ∧
    (¬ ∃ eq : StrongEq, {P : Placement ℝ | eq.satisfies P} =
      {P : Placement ℝ | ∃ s : E → ℝ, s ≠ 0 ∧ s ∈ StressSpace P}) ∧
    (¬ ∃ eq : StrongEq,
      {P : HomogPlacement ℝ | (∀ v : V, P v ≠ 0) ∧ evalStrong eq P = 0} =
      {P : HomogPlacement ℝ | (∀ v : V, P v ≠ 0) ∧ evalFh P = 0}) ∧
    (∀ (K : Type*) [Field K] [CharZero K],
      (¬ ∃ (eq : StrongEq) (c : K) (k : ℕ), c ≠ 0 ∧ 1 ≤ k ∧
        cayleyPoly_K K eq = MvPolynomial.C c * (Fh_K K) ^ k) ∧
      (¬ ∃ (r : ℕ) (eqs : Fin r → StrongEq) (c : K) (k : ℕ), c ≠ 0 ∧ 1 ≤ k ∧
        (∏ i : Fin r, cayleyPoly_K K (eqs i)) = MvPolynomial.C c * (Fh_K K) ^ k) ∧
      (¬ ∃ (eq : StrongEq) (c : K) (k : ℕ), c ≠ 0 ∧ 1 ≤ k ∧
        cayleyPolyAff_K K eq = MvPolynomial.C c * (F_K K) ^ k) ∧
      (¬ ∃ (r : ℕ) (eqs : Fin r → StrongEq) (c : K) (k : ℕ), c ≠ 0 ∧ 1 ≤ k ∧
        (∏ i : Fin r, cayleyPolyAff_K K (eqs i)) = MvPolynomial.C c * (F_K K) ^ k)) :=
  ⟨no_single_strong_equation_strong,
    fun e h => admissibleZ_evalVec_H20_ne_zero e h,
    no_single_strong_equation_for_stress_locus.1,
    no_single_strong_equation_for_stress_locus.2.1,
    no_single_strong_equation_for_stress_locus.2.2,
    fun K _ _ => ⟨no_cayley_factorization_Fh K, no_cayley_product_factorization_Fh K,
      no_cayley_factorization_F K, no_cayley_product_factorization_F K⟩⟩

end Karpenkov
