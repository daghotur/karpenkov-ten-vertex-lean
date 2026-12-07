import Karpenkov.Graph
import Karpenkov.Rigidity
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Strong Incidence Equations for Karpenkov's Ten-Vertex Framework

Formalizes Section 2 (Lemma 2.1) and Section 4 (von Staudt projective arithmetic,
the 2730-chart construction, Lemma 4.1 on frameless placements, and Theorem 1.1(1)).
-/

namespace Karpenkov.StrongEquations

open Karpenkov.MatrixCert
open Karpenkov.Graph
open Karpenkov.Rigidity
open Matrix

section GeomExprAndLemma21

/-- Homogeneous 3D lifting `(x, y) ↦ [x : y : 1]` of an affine placement. -/
def lift1 (P : Placement ℝ) : HomogPlacement ℝ :=
  fun v => ![ (P v).1, (P v).2, 1 ]

/-- 3×3 determinant `det(a, b, c)` of three homogeneous 3-vectors. -/
def det3 {R : Type*} [CommRing R] (a b c : Fin 3 → R) : R :=
  Matrix.det !![a 0, b 0, c 0; a 1, b 1, c 1; a 2, b 2, c 2]

theorem det3_eq_dot_cross {R : Type*} [CommRing R] (a b c : Fin 3 → R) :
    det3 a b c = dot3 a (cross3 b c) := by
  simp [det3, Matrix.det_fin_three, dot3, cross3]
  ring

theorem det3_mulVec {R : Type*} [CommRing R] (T : Matrix (Fin 3) (Fin 3) R)
    (a b c : Fin 3 → R) :
    det3 (T *ᵥ a) (T *ᵥ b) (T *ᵥ c) = T.det * det3 a b c := by
  rw [det3_eq_dot_cross, det3_eq_dot_cross, cross3_mulVec_eq]
  have hdot : dot3 (T *ᵥ a) (T.adjugateᵀ *ᵥ cross3 b c) = T.det * dot3 a (cross3 b c) := by
    have hmul : T.adjugate *ᵥ (T *ᵥ a) = T.det • a := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hdp : (T *ᵥ a) ⬝ᵥ (T.adjugateᵀ *ᵥ cross3 b c) =
        (T.adjugate *ᵥ (T *ᵥ a)) ⬝ᵥ cross3 b c := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hmul, smul_dotProduct, smul_eq_mul] at hdp
    simpa [dot3, dotProduct, Fin.sum_univ_three] using hdp
  exact hdot

theorem cross3_adjugate_transpose {R : Type*} [CommRing R] (T : Matrix (Fin 3) (Fin 3) R)
    (u w : Fin 3 → R) :
    cross3 (T.adjugateᵀ *ᵥ u) (T.adjugateᵀ *ᵥ w) = T.det • (T *ᵥ cross3 u w) := by
  rw [cross3_mulVec_eq, Matrix.adjugate_transpose, Matrix.transpose_transpose,
    Matrix.adjugate_adjugate _ (by decide : Fintype.card (Fin 3) ≠ 1)]
  simp [Matrix.smul_mulVec]

theorem cross3_zero_left {R : Type*} [CommRing R] (w : Fin 3 → R) : cross3 0 w = 0 := by
  ext i; fin_cases i <;> simp [cross3]

theorem cross3_zero_right {R : Type*} [CommRing R] (u : Fin 3 → R) : cross3 u 0 = 0 := by
  ext i; fin_cases i <;> simp [cross3]

theorem cross3_smul_left {R : Type*} [CommRing R] (c : R) (u w : Fin 3 → R) :
    cross3 (c • u) w = c • cross3 u w := by
  ext i; fin_cases i <;> (simp [cross3]; ring)

theorem cross3_smul_right {R : Type*} [CommRing R] (c : R) (u w : Fin 3 → R) :
    cross3 u (c • w) = c • cross3 u w := by
  ext i; fin_cases i <;> (simp [cross3]; ring)

theorem dot3_mulVec_adjugate {R : Type*} [CommRing R] (T : Matrix (Fin 3) (Fin 3) R)
    (u l : Fin 3 → R) :
    dot3 (T *ᵥ u) (T.adjugateᵀ *ᵥ l) = T.det * dot3 u l := by
  have hmul : T.adjugate *ᵥ (T *ᵥ u) = T.det • u := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hdp : (T *ᵥ u) ⬝ᵥ (T.adjugateᵀ *ᵥ l) = (T.adjugate *ᵥ (T *ᵥ u)) ⬝ᵥ l := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hmul, smul_dotProduct, smul_eq_mul] at hdp
  simpa [dot3, dotProduct, Fin.sum_univ_three] using hdp

/-- Typed strong projective expressions (`false` = point, `true` = line),
    with `0 : Fin 3 → ℝ` representing `⊤` ("undefined"). -/
inductive GeomExpr : Bool → Type
  | var (v : V) : GeomExpr false
  | join (p q : GeomExpr false) : GeomExpr true
  | meet (l1 l2 : GeomExpr true) : GeomExpr false
  deriving DecidableEq

/-- Exact algebraic evaluation in homogeneous 3-vectors; `0` represents `⊤`. -/
def evalVec {R : Type*} [CommRing R] :
    {b : Bool} → GeomExpr b → HomogPlacement R → (Fin 3 → R)
  | false, .var v, P => P v
  | true, .join p q, P => cross3 (evalVec p P) (evalVec q P)
  | false, .meet l1 l2, P => cross3 (evalVec l1 P) (evalVec l2 P)

/-- Substitution of vertex variables in a `GeomExpr`. -/
def substGeom (σ : V → GeomExpr false) : {b : Bool} → GeomExpr b → GeomExpr b
  | false, .var v => σ v
  | true, .join p q => .join (substGeom σ p) (substGeom σ q)
  | false, .meet l1 l2 => .meet (substGeom σ l1) (substGeom σ l2)

theorem evalVec_subst {R : Type*} [CommRing R] (σ : V → GeomExpr false) (P : HomogPlacement R) :
    ∀ {b : Bool} (e : GeomExpr b),
      evalVec (substGeom σ e) P = evalVec e (fun v => evalVec (σ v) P)
  | false, .var _ => rfl
  | true, .join p q => by simp [substGeom, evalVec, evalVec_subst σ P p, evalVec_subst σ P q]
  | false, .meet l1 l2 => by simp [substGeom, evalVec, evalVec_subst σ P l1, evalVec_subst σ P l2]

/-- Number of `det T` factors picked up by a `GeomExpr` under `GL_3`. -/
def detPow : {b : Bool} → GeomExpr b → ℕ
  | false, .var _ => 0
  | true, .join p q => detPow p + detPow q
  | false, .meet l1 l2 => detPow l1 + detPow l2 + 1

/-- Multiplicity of vertex `v` in a `GeomExpr`. -/
def varOcc (v : V) : {b : Bool} → GeomExpr b → ℕ
  | false, .var w => if w = v then 1 else 0
  | true, .join p q => varOcc v p + varOcc v q
  | false, .meet l1 l2 => varOcc v l1 + varOcc v l2

theorem evalVec_mulVec {R : Type*} [CommRing R] (T : Matrix (Fin 3) (Fin 3) R)
    (P : HomogPlacement R) :
    ∀ {b : Bool} (e : GeomExpr b),
      evalVec e (fun v => T *ᵥ P v) =
        T.det ^ detPow e • (if b then T.adjugateᵀ *ᵥ evalVec e P else T *ᵥ evalVec e P)
  | false, .var v => by simp [evalVec, detPow]
  | true, .join p q => by
    simp only [evalVec, detPow, evalVec_mulVec T P p, evalVec_mulVec T P q, Bool.false_eq_true,
      ↓reduceIte, cross3_smul_left, cross3_smul_right, smul_smul, pow_add,
      cross3_mulVec_eq]
    congr 1; ring
  | false, .meet l1 l2 => by
    simp only [evalVec, detPow, evalVec_mulVec T P l1, evalVec_mulVec T P l2, ↓reduceIte,
      Bool.false_eq_true, cross3_smul_left, cross3_smul_right, smul_smul,
      cross3_adjugate_transpose]
    congr 1; ring

theorem evalVec_scale {R : Type*} [CommRing R] (z : V → R) (P : HomogPlacement R) :
    ∀ {b : Bool} (e : GeomExpr b),
      evalVec e (fun v => z v • P v) = (∏ v : V, z v ^ varOcc v e) • evalVec e P
  | false, .var w => by
    simp only [evalVec, varOcc]
    have hprod : (∏ v : V, z v ^ (if w = v then 1 else 0)) = z w := by
      rw [Finset.prod_eq_single w]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprod]
  | true, .join p q => by
    simp only [evalVec, varOcc, evalVec_scale z P p, evalVec_scale z P q,
      cross3_smul_left, cross3_smul_right, smul_smul, pow_add, Finset.prod_mul_distrib]
    congr 1; ring
  | false, .meet l1 l2 => by
    simp only [evalVec, varOcc, evalVec_scale z P l1, evalVec_scale z P l2,
      cross3_smul_left, cross3_smul_right, smul_smul, pow_add, Finset.prod_mul_distrib]
    congr 1; ring

/-- Terminal strong incidence equation (point on line, collinearity, or concurrence).
    Any `0` (`⊤`) operand makes the dot product or 3×3 determinant zero, so it is satisfied. -/
inductive StrongEq
  | onLine (pt : GeomExpr false) (ln : GeomExpr true)
  | collinear (p1 p2 p3 : GeomExpr false)
  | concurrent (l1 l2 l3 : GeomExpr true)
  deriving DecidableEq

/-- A system of strong geometric equations. -/
abbrev StrongSystem := List StrongEq

def StrongEq.satisfies (eq : StrongEq) (P : Placement ℝ) : Prop :=
  match eq with
  | .onLine pt ln => dot3 (evalVec pt (lift1 P)) (evalVec ln (lift1 P)) = 0
  | .collinear p1 p2 p3 =>
      det3 (evalVec p1 (lift1 P)) (evalVec p2 (lift1 P)) (evalVec p3 (lift1 P)) = 0
  | .concurrent l1 l2 l3 =>
      det3 (evalVec l1 (lift1 P)) (evalVec l2 (lift1 P)) (evalVec l3 (lift1 P)) = 0

def solutionSet (S : StrongSystem) : Set (Placement ℝ) :=
  {P | ∀ eq ∈ S, eq.satisfies P}

/-- Solution set of an arbitrary (possibly infinite) set of strong geometric equations. -/
def solutionSetOf (S : Set StrongEq) : Set (Placement ℝ) :=
  {P | ∀ eq ∈ S, eq.satisfies P}

theorem evalVec_continuous {b : Bool} (e : GeomExpr b) (i : Fin 3) :
    Continuous (fun P : Placement ℝ => evalVec e (lift1 P) i) := by
  induction e generalizing i with
  | var v =>
    fin_cases i
    · exact continuous_fst.comp (continuous_apply v)
    · exact continuous_snd.comp (continuous_apply v)
    · simpa [evalVec, lift1] using continuous_const
  | join p q ihp ihq =>
    fin_cases i <;>
      exact ((ihp _).mul (ihq _)).sub ((ihp _).mul (ihq _))
  | meet l1 l2 ih1 ih2 =>
    fin_cases i <;>
      exact ((ih1 _).mul (ih2 _)).sub ((ih1 _).mul (ih2 _))

theorem isClosed_satisfies (eq : StrongEq) : IsClosed {P : Placement ℝ | eq.satisfies P} := by
  cases eq with
  | onLine pt ln =>
    have hc : Continuous (fun P => dot3 (evalVec pt (lift1 P)) (evalVec ln (lift1 P))) := by
      simp only [dot3]
      exact (((evalVec_continuous pt 0).mul (evalVec_continuous ln 0)).add
        ((evalVec_continuous pt 1).mul (evalVec_continuous ln 1))).add
        ((evalVec_continuous pt 2).mul (evalVec_continuous ln 2))
    exact isClosed_eq hc continuous_const
  | collinear p1 p2 p3 =>
    have hc : Continuous (fun P =>
        det3 (evalVec p1 (lift1 P)) (evalVec p2 (lift1 P)) (evalVec p3 (lift1 P))) := by
      simp only [det3_eq_dot_cross, dot3, cross3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail]
      exact ((((evalVec_continuous p1 0).mul (((evalVec_continuous p2 1).mul (evalVec_continuous p3 2)).sub
        ((evalVec_continuous p2 2).mul (evalVec_continuous p3 1))))).add
        ((evalVec_continuous p1 1).mul (((evalVec_continuous p2 2).mul (evalVec_continuous p3 0)).sub
        ((evalVec_continuous p2 0).mul (evalVec_continuous p3 2))))).add
        ((evalVec_continuous p1 2).mul (((evalVec_continuous p2 0).mul (evalVec_continuous p3 1)).sub
        ((evalVec_continuous p2 1).mul (evalVec_continuous p3 0))))
    exact isClosed_eq hc continuous_const
  | concurrent l1 l2 l3 =>
    have hc : Continuous (fun P =>
        det3 (evalVec l1 (lift1 P)) (evalVec l2 (lift1 P)) (evalVec l3 (lift1 P))) := by
      simp only [det3_eq_dot_cross, dot3, cross3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail]
      exact ((((evalVec_continuous l1 0).mul (((evalVec_continuous l2 1).mul (evalVec_continuous l3 2)).sub
        ((evalVec_continuous l2 2).mul (evalVec_continuous l3 1))))).add
        ((evalVec_continuous l1 1).mul (((evalVec_continuous l2 2).mul (evalVec_continuous l3 0)).sub
        ((evalVec_continuous l2 0).mul (evalVec_continuous l3 2))))).add
        ((evalVec_continuous l1 2).mul (((evalVec_continuous l2 0).mul (evalVec_continuous l3 1)).sub
        ((evalVec_continuous l2 1).mul (evalVec_continuous l3 0))))
    exact isClosed_eq hc continuous_const

/-- **Lemma 2.1** (Preprint 1, Section 2): The solution set of any system of strong
    geometric equations is closed in `(ℝ²)¹⁰`. -/
theorem isClosed_solutionSet (S : StrongSystem) : IsClosed (solutionSet S) := by
  have h : solutionSet S = ⋂ eq ∈ S, {P : Placement ℝ | eq.satisfies P} := by
    ext P; simp [solutionSet]
  rw [h]
  exact isClosed_biInter fun eq _ => isClosed_satisfies eq

/-- Any finite union of solution sets of strong geometric systems is closed. -/
theorem isClosed_iUnion_solutionSet {ι : Type*} [Finite ι] (F : ι → StrongSystem) :
    IsClosed (⋃ i, solutionSet (F i)) :=
  isClosed_iUnion_of_finite fun i => isClosed_solutionSet (F i)

/-- **Lemma 2.1 (arbitrary systems)**: The solution set of ANY (possibly infinite) set of
    strong geometric equations is closed in `(ℝ²)¹⁰`. -/
theorem isClosed_solutionSetOf (S : Set StrongEq) : IsClosed (solutionSetOf S) := by
  have h : solutionSetOf S = ⋂ eq ∈ S, {P : Placement ℝ | eq.satisfies P} := by
    ext P; simp [solutionSetOf]
  rw [h]
  exact isClosed_biInter fun eq _ => isClosed_satisfies eq

/-- Any finite union of solution sets of arbitrary (possibly infinite) strong systems is closed. -/
theorem isClosed_iUnion_solutionSetOf {ι : Type*} [Finite ι] (F : ι → Set StrongEq) :
    IsClosed (⋃ i, solutionSetOf (F i)) :=
  isClosed_iUnion_of_finite fun i => isClosed_solutionSetOf (F i)

end GeomExprAndLemma21

section ProjectiveFrameAndVonStaudt

/-- Four homogeneous points form a projective frame when all four triple determinants are nonzero. -/
def IsProjFrame {R : Type*} [CommRing R] (a b c d : Fin 3 → R) : Prop :=
  det3 a b c ≠ 0 ∧ det3 a b d ≠ 0 ∧ det3 a c d ≠ 0 ∧ det3 b c d ≠ 0

/-- Given a projective frame `a b c d` in `(K³)^4`, there exists `T : GL_3(K)` (`T.det ≠ 0`)
    and nonzero scalars `z₀, z₁, z₂, z₃` mapping `([0,0,1], [1,0,0], [0,1,0], [1,1,1])`
    to `(z₀ a, z₁ b, z₂ c, z₃ d)`. -/
theorem exists_gl3_frame_map {K : Type*} [Field K] {a b c d : Fin 3 → K}
    (hf : IsProjFrame a b c d) :
    ∃ (T : Matrix (Fin 3) (Fin 3) K) (z0 z1 z2 z3 : K),
      T.det ≠ 0 ∧ z0 ≠ 0 ∧ z1 ≠ 0 ∧ z2 ≠ 0 ∧ z3 ≠ 0 ∧
      T *ᵥ ![0, 0, 1] = z0 • a ∧
      T *ᵥ ![1, 0, 0] = z1 • b ∧
      T *ᵥ ![0, 1, 0] = z2 • c ∧
      T *ᵥ ![1, 1, 1] = z3 • d := by
  rcases hf with ⟨habc, habd, hacd, hbcd⟩
  let Δ := det3 a b c
  let α := det3 d b c
  let β := det3 a d c
  let γ := det3 a b d
  have hΔ : Δ ≠ 0 := habc
  have hα : α ≠ 0 := by
    dsimp [α]
    have hsw : det3 d b c = det3 b c d := by simp [det3, Matrix.det_fin_three]; ring
    rw [hsw]; exact hbcd
  have hβ : β ≠ 0 := by
    dsimp [β]
    have hsw : det3 a d c = -det3 a c d := by simp [det3, Matrix.det_fin_three]; ring
    rw [hsw]; exact neg_ne_zero.2 hacd
  have hγ : γ ≠ 0 := habd
  have hcramer : ∀ k : Fin 3, α * a k + β * b k + γ * c k = Δ * d k := by
    intro k
    fin_cases k <;> (dsimp [α, β, γ, Δ, det3]; simp [Matrix.det_fin_three]; ring)
  let T : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j =>
    match j with
    | 0 => β * b i
    | 1 => γ * c i
    | 2 => α * a i
  have hTdet : T.det = β * γ * α * Δ := by
    dsimp [T, Δ]
    simp [det3, Matrix.det_fin_three]; ring
  refine ⟨T, α, β, γ, Δ, ?_, hα, hβ, hγ, hΔ, ?_, ?_, ?_, ?_⟩
  · rw [hTdet]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hβ hγ) hα) hΔ
  · ext i; simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i
    simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [← hcramer i]; ring

/-- A symbolic projective frame consisting of 4 point expressions `(O, U, V, W)`. -/
structure FrameExpr where
  O : GeomExpr false
  U : GeomExpr false
  V : GeomExpr false
  W : GeomExpr false
  deriving DecidableEq

/-- Fundamental lines and auxiliary points of Section 4.1. -/
def h_line (F : FrameExpr) : GeomExpr true := .join F.U F.V
def Lx (F : FrameExpr) : GeomExpr true := .join F.O F.U
def Ly (F : FrameExpr) : GeomExpr true := .join F.O F.V
def L1 (F : FrameExpr) : GeomExpr true := .join F.W F.U
def E_pt (F : FrameExpr) : GeomExpr false := .meet (.join F.W F.V) (Lx F)
def B_pt (F : FrameExpr) : GeomExpr false := .meet (L1 F) (Ly F)
def D_minus (F : FrameExpr) : GeomExpr false := .meet (.join (E_pt F) (B_pt F)) (h_line F)
def D_plus (F : FrameExpr) : GeomExpr false := .meet (.join F.O F.W) (h_line F)
def J_pt (F : FrameExpr) (A : GeomExpr false) : GeomExpr false := .meet (.join A F.V) (L1 F)
def Y_pt (F : FrameExpr) (A : GeomExpr false) : GeomExpr false := .meet (.join A (D_minus F)) (Ly F)
def D_dir (F : FrameExpr) (C : GeomExpr false) : GeomExpr false := .meet (.join F.O (J_pt F C)) (h_line F)

/-- Von Staudt addition on `Lx` (Section 4.1). -/
def vsAdd (F : FrameExpr) (A C : GeomExpr false) : GeomExpr false :=
  .meet (.join (.meet (.join A (D_dir F C)) (L1 F)) F.V) (Lx F)

/-- Von Staudt multiplication on `Lx` (Section 4.1). -/
def vsMul (F : FrameExpr) (A C : GeomExpr false) : GeomExpr false :=
  .meet (.join (.meet (.join (Y_pt F A) F.U) (.join F.O (J_pt F C))) F.V) (Lx F)

/-- Von Staudt negation on `Lx` (Section 4.1). -/
def vsNeg (F : FrameExpr) (A : GeomExpr false) : GeomExpr false :=
  .meet (.join (.meet (.join A (D_plus F)) (Ly F)) (D_minus F)) (Lx F)

/-- Subtraction on `Lx`: `a - b = add(a, neg(b))`. -/
def vsSub (F : FrameExpr) (A C : GeomExpr false) : GeomExpr false :=
  vsAdd F A (vsNeg F C)

/-- Auxiliary horizon projections `U_p, V_p` and coordinate encoders `X, Y_x` in (4.1). -/
def U_p (F : FrameExpr) (p : GeomExpr false) : GeomExpr false := .meet (.join p F.U) (h_line F)
def V_p (F : FrameExpr) (p : GeomExpr false) : GeomExpr false := .meet (.join p F.V) (h_line F)
def X_coord (F : FrameExpr) (p : GeomExpr false) : GeomExpr false := .meet (.join p (V_p F p)) (Lx F)
def Yx_coord (F : FrameExpr) (p : GeomExpr false) : GeomExpr false :=
  .meet (.join (.meet (.join p (U_p F p)) (Ly F)) (D_minus F)) (Lx F)

/-- Encode a natural number `n` on `Lx` by repeated addition of `E_pt` to `O`. -/
def natPt (F : FrameExpr) : ℕ → GeomExpr false
  | 0 => F.O
  | 1 => E_pt F
  | n + 1 => vsAdd F (natPt F n) (E_pt F)

/-- Frame `F` is aligned to `T ∈ GL_3(ℝ)` in placement `P` if `O, U, V, W` evaluate to
    nonzero multiples of `T *ᵥ std`. -/
def FrameAligned (F : FrameExpr) (P : HomogPlacement ℝ)
    (T : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  T.det ≠ 0 ∧
  (∃ c : ℝ, c ≠ 0 ∧ evalVec F.O P = c • (T *ᵥ ![0, 0, 1])) ∧
  (∃ c : ℝ, c ≠ 0 ∧ evalVec F.U P = c • (T *ᵥ ![1, 0, 0])) ∧
  (∃ c : ℝ, c ≠ 0 ∧ evalVec F.V P = c • (T *ᵥ ![0, 1, 0])) ∧
  (∃ c : ℝ, c ≠ 0 ∧ evalVec F.W P = c • (T *ᵥ ![1, 1, 1]))

/-- Point expression `e` encodes the finite scalar `a ∈ ℝ` in the chart `(F, T)` of `P`. -/
def ChartPt (_F : FrameExpr) (T : Matrix (Fin 3) (Fin 3) ℝ) (P : HomogPlacement ℝ)
    (e : GeomExpr false) (a : ℝ) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ evalVec e P = c • (T *ᵥ ![a, 0, 1])

private def frameSubst4 (F : FrameExpr) (A C : GeomExpr false) : V → GeomExpr false :=
  fun v => match v with
  | 0 => F.O | 1 => F.U | 2 => F.V | 3 => F.W | 4 => A | _ => C

private theorem evalVec_aligned_transfer (F : FrameExpr) (P : HomogPlacement ℝ)
    (T : Matrix (Fin 3) (Fin 3) ℝ) (hF : FrameAligned F P T)
    (A C : GeomExpr false) (uA uC : Fin 3 → ℝ) (cA cC : ℝ) (hcA : cA ≠ 0) (hcC : cC ≠ 0)
    (hA : evalVec A P = cA • (T *ᵥ uA)) (hC : evalVec C P = cC • (T *ᵥ uC))
    (e : GeomExpr false) :
    ∃ k : ℝ, k ≠ 0 ∧
      evalVec (substGeom (frameSubst4 F A C) e) P =
        k • (T *ᵥ evalVec e (fun v => match v with
          | 0 => ![0, 0, 1] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![1, 1, 1]
          | 4 => uA | _ => uC)) := by
  rcases hF with ⟨hT, ⟨cO, hcO, hO⟩, ⟨cU, hcU, hU⟩, ⟨cV, hcV, hV⟩, ⟨cW, hcW, hW⟩⟩
  let z : V → ℝ := fun v => match v with
    | 0 => cO | 1 => cU | 2 => cV | 3 => cW | 4 => cA | _ => cC
  have hz : ∀ v : V, z v ≠ 0 := fun v => by fin_cases v <;> assumption
  let Pstd : HomogPlacement ℝ := fun v => match v with
    | 0 => ![0, 0, 1] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![1, 1, 1]
    | 4 => uA | _ => uC
  have hsub : (fun v => evalVec (frameSubst4 F A C v) P) = fun v => z v • (T *ᵥ Pstd v) := by
    ext v i; fin_cases v <;> simp [frameSubst4, z, Pstd, hO, hU, hV, hW, hA, hC]
  rw [evalVec_subst, hsub, evalVec_scale, evalVec_mulVec]
  refine ⟨(∏ v : V, z v ^ varOcc v e) * T.det ^ detPow e, ?_, ?_⟩
  · exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hz v))
      (pow_ne_zero _ hT)
  · simp only [Bool.false_eq_true, ↓reduceIte, smul_smul]
    rw [mul_comm]

private def stdF : FrameExpr := ⟨.var 0, .var 1, .var 2, .var 3⟩

theorem chartPt_O {F T P} (hF : FrameAligned F P T) : ChartPt F T P F.O 0 :=
  hF.2.1

theorem chartPt_E {F T P} (hF : FrameAligned F P T) : ChartPt F T P (E_pt F) 1 := by
  have heq : E_pt F = substGeom (frameSubst4 F F.O F.O) (E_pt stdF) := by rfl
  rw [heq]
  rcases hF.2.1 with ⟨cO, hcO, hO⟩
  rcases evalVec_aligned_transfer F P T hF F.O F.O ![0, 0, 1] ![0, 0, 1]
    cO cO hcO hcO hO hO (E_pt stdF) with ⟨k, hk, hvec⟩
  have hstd : evalVec (E_pt stdF) (fun v => match v with
      | 0 => ![0, 0, (1 : ℝ)] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![1, 1, 1]
      | 4 => ![0, 0, 1] | _ => ![0, 0, 1]) = (-1 : ℝ) • ![1, 0, 1] := by
    ext i; fin_cases i <;> (simp [E_pt, Lx, stdF, evalVec, cross3]; try ring)
  rw [hstd, Matrix.mulVec_smul, smul_smul] at hvec
  exact ⟨k * -1, mul_ne_zero hk (by norm_num), hvec⟩

theorem chartPt_add {F T P A C} {a b : ℝ} (hF : FrameAligned F P T)
    (hA : ChartPt F T P A a) (hC : ChartPt F T P C b) :
    ChartPt F T P (vsAdd F A C) (a + b) := by
  rcases hA with ⟨cA, hcA, hAvec⟩
  rcases hC with ⟨cC, hcC, hCvec⟩
  have heq : vsAdd F A C = substGeom (frameSubst4 F A C) (vsAdd stdF (.var 4) (.var 5)) := rfl
  rw [heq]
  rcases evalVec_aligned_transfer F P T hF A C ![a, 0, 1] ![b, 0, 1]
    cA cC hcA hcC hAvec hCvec (vsAdd stdF (.var 4) (.var 5)) with ⟨k, hk, hvec⟩
  have hstd : evalVec (vsAdd stdF (.var 4) (.var 5)) (fun v => match v with
      | 0 => ![0, 0, (1 : ℝ)] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![1, 1, 1]
      | 4 => ![a, 0, 1] | _ => ![b, 0, 1]) = (-1 : ℝ) • ![a + b, 0, 1] := by
    ext i; fin_cases i <;>
      (simp [vsAdd, D_dir, J_pt, L1, Lx, h_line, stdF, evalVec, cross3]; try ring)
  rw [hstd, Matrix.mulVec_smul, smul_smul] at hvec
  exact ⟨k * -1, mul_ne_zero hk (by norm_num), hvec⟩

theorem chartPt_mul {F T P A C} {a b : ℝ} (hF : FrameAligned F P T)
    (hA : ChartPt F T P A a) (hC : ChartPt F T P C b) :
    ChartPt F T P (vsMul F A C) (a * b) := by
  rcases hA with ⟨cA, hcA, hAvec⟩
  rcases hC with ⟨cC, hcC, hCvec⟩
  have heq : vsMul F A C = substGeom (frameSubst4 F A C) (vsMul stdF (.var 4) (.var 5)) := rfl
  rw [heq]
  rcases evalVec_aligned_transfer F P T hF A C ![a, 0, 1] ![b, 0, 1]
    cA cC hcA hcC hAvec hCvec (vsMul stdF (.var 4) (.var 5)) with ⟨k, hk, hvec⟩
  have hstd : evalVec (vsMul stdF (.var 4) (.var 5)) (fun v => match v with
      | 0 => ![0, 0, (1 : ℝ)] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![1, 1, 1]
      | 4 => ![a, 0, 1] | _ => ![b, 0, 1]) = (1 : ℝ) • ![a * b, 0, 1] := by
    ext i; fin_cases i
    · dsimp; simp [vsMul, Y_pt, J_pt, D_minus, E_pt, B_pt, L1, Ly, Lx, h_line, stdF, evalVec, cross3]
    · dsimp; simp [vsMul, Y_pt, J_pt, D_minus, E_pt, B_pt, L1, Ly, Lx, h_line, stdF, evalVec, cross3]
    · dsimp; simp [vsMul, Y_pt, J_pt, D_minus, E_pt, B_pt, L1, Ly, Lx, h_line, stdF, evalVec, cross3]
  rw [hstd, one_smul] at hvec
  exact ⟨k, hk, hvec⟩

theorem chartPt_neg {F T P A} {a : ℝ} (hF : FrameAligned F P T) (hA : ChartPt F T P A a) :
    ChartPt F T P (vsNeg F A) (-a) := by
  rcases hA with ⟨cA, hcA, hAvec⟩
  have heq : vsNeg F A = substGeom (frameSubst4 F A A) (vsNeg stdF (.var 4)) := rfl
  rw [heq]
  rcases evalVec_aligned_transfer F P T hF A A ![a, 0, 1] ![a, 0, 1]
    cA cA hcA hcA hAvec hAvec (vsNeg stdF (.var 4)) with ⟨k, hk, hvec⟩
  have hstd : evalVec (vsNeg stdF (.var 4)) (fun v => match v with
      | 0 => ![0, 0, (1 : ℝ)] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![1, 1, 1]
      | 4 => ![a, 0, 1] | _ => ![a, 0, 1]) = (1 : ℝ) • ![-a, 0, 1] := by
    ext i; fin_cases i <;>
      (simp [vsNeg, D_plus, D_minus, E_pt, B_pt, L1, Ly, Lx, h_line, stdF, evalVec, cross3]; try ring)
  rw [hstd, one_smul] at hvec
  exact ⟨k, hk, hvec⟩

theorem chartPt_sub {F T P A C} {a b : ℝ} (hF : FrameAligned F P T)
    (hA : ChartPt F T P A a) (hC : ChartPt F T P C b) :
    ChartPt F T P (vsSub F A C) (a - b) := by
  rw [sub_eq_add_neg]
  exact chartPt_add hF hA (chartPt_neg hF hC)

theorem chartPt_natPt {F T P} (hF : FrameAligned F P T) :
    ∀ n : ℕ, ChartPt F T P (natPt F n) (n : ℝ)
  | 0 => by simpa [natPt] using chartPt_O hF
  | 1 => by simpa [natPt] using chartPt_E hF
  | n + 2 => by
    have ih := chartPt_natPt hF (n + 1)
    have hE := chartPt_E hF
    change ChartPt F T P (vsAdd F (natPt F (n + 1)) (E_pt F)) ((n + 2 : ℕ) : ℝ)
    rw [show ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
    exact chartPt_add hF ih hE

theorem chartPt_X_and_Yx {F T P} (hF : FrameAligned F P T)
    (p : GeomExpr false) (x y z : ℝ) (c : ℝ) (hc : c ≠ 0) (hz : z ≠ 0)
    (hp : evalVec p P = c • (T *ᵥ ![x, y, z])) :
    ChartPt F T P (X_coord F p) (x / z) ∧ ChartPt F T P (Yx_coord F p) (y / z) := by
  have hXeq : X_coord F p = substGeom (frameSubst4 F p p) (X_coord stdF (.var 4)) := rfl
  have hYeq : Yx_coord F p = substGeom (frameSubst4 F p p) (Yx_coord stdF (.var 4)) := rfl
  constructor
  · rw [hXeq]
    rcases evalVec_aligned_transfer F P T hF p p ![x, y, z] ![x, y, z]
      c c hc hc hp hp (X_coord stdF (.var 4)) with ⟨k, hk, hvec⟩
    have hstd : evalVec (X_coord stdF (.var 4)) (fun v => match v with
        | 0 => ![0, 0, (1 : ℝ)] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![1, 1, 1]
        | 4 => ![x, y, z] | _ => ![x, y, z]) = (-(z ^ 2)) • ![x / z, 0, 1] := by
      ext i; fin_cases i
      · dsimp; simp [X_coord, V_p, Lx, h_line, stdF, evalVec, cross3]; field_simp [hz]
      · dsimp; simp [X_coord, V_p, Lx, h_line, stdF, evalVec, cross3]
      · dsimp; simp [X_coord, V_p, Lx, h_line, stdF, evalVec, cross3]; ring
    rw [hstd, Matrix.mulVec_smul, smul_smul] at hvec
    exact ⟨k * -(z ^ 2), mul_ne_zero hk (neg_ne_zero.2 (pow_ne_zero 2 hz)), hvec⟩
  · rw [hYeq]
    rcases evalVec_aligned_transfer F P T hF p p ![x, y, z] ![x, y, z]
      c c hc hc hp hp (Yx_coord stdF (.var 4)) with ⟨k, hk, hvec⟩
    have hstd : evalVec (Yx_coord stdF (.var 4)) (fun v => match v with
        | 0 => ![0, 0, (1 : ℝ)] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![1, 1, 1]
        | 4 => ![x, y, z] | _ => ![x, y, z]) = (z ^ 2) • ![y / z, 0, 1] := by
      ext i; fin_cases i
      · dsimp; simp [Yx_coord, U_p, D_minus, E_pt, B_pt, L1, Ly, Lx, h_line, stdF, evalVec, cross3]
        field_simp [hz]
      · dsimp; simp [Yx_coord, U_p, D_minus, E_pt, B_pt, L1, Ly, Lx, h_line, stdF, evalVec, cross3]
      · dsimp; simp [Yx_coord, U_p, D_minus, E_pt, B_pt, L1, Ly, Lx, h_line, stdF, evalVec, cross3]; ring
    rw [hstd, Matrix.mulVec_smul, smul_smul] at hvec
    exact ⟨k * z ^ 2, mul_ne_zero hk (pow_ne_zero 2 hz), hvec⟩

theorem eval_X_Yx_horizon {F T P} (hF : FrameAligned F P T)
    (p : GeomExpr false) (x y : ℝ) (c : ℝ)
    (hp : evalVec p P = c • (T *ᵥ ![x, y, 0])) :
    evalVec (X_coord F p) P = 0 ∧ evalVec (Yx_coord F p) P = 0 := by
  by_cases hc : c = 0
  · rw [hc, zero_smul] at hp
    simp [X_coord, Yx_coord, U_p, V_p, evalVec, hp, cross3_zero_left]
  · have hXeq : X_coord F p = substGeom (frameSubst4 F p p) (X_coord stdF (.var 4)) := rfl
    have hYeq : Yx_coord F p = substGeom (frameSubst4 F p p) (Yx_coord stdF (.var 4)) := rfl
    constructor
    · rw [hXeq]
      rcases evalVec_aligned_transfer F P T hF p p ![x, y, 0] ![x, y, 0]
        c c hc hc hp hp (X_coord stdF (.var 4)) with ⟨k, _, hvec⟩
      have hstd : evalVec (X_coord stdF (.var 4)) (fun v => match v with
          | 0 => ![0, 0, (1 : ℝ)] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![1, 1, 1]
          | 4 => ![x, y, 0] | _ => ![x, y, 0]) = 0 := by
        ext i; fin_cases i <;> simp [X_coord, V_p, Lx, h_line, stdF, evalVec, cross3]
      rw [hstd, Matrix.mulVec_zero, smul_zero] at hvec; exact hvec
    · rw [hYeq]
      rcases evalVec_aligned_transfer F P T hF p p ![x, y, 0] ![x, y, 0]
        c c hc hc hp hp (Yx_coord stdF (.var 4)) with ⟨k, _, hvec⟩
      have hstd : evalVec (Yx_coord stdF (.var 4)) (fun v => match v with
          | 0 => ![0, 0, (1 : ℝ)] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![1, 1, 1]
          | 4 => ![x, y, 0] | _ => ![x, y, 0]) = 0 := by
        ext i; fin_cases i <;> simp [Yx_coord, U_p, D_minus, E_pt, B_pt, L1, Ly, Lx, h_line, stdF, evalVec, cross3]
      rw [hstd, Matrix.mulVec_zero, smul_zero] at hvec; exact hvec

theorem vsAdd_zero_left (F : FrameExpr) (A C : GeomExpr false) (P : HomogPlacement ℝ)
    (h : evalVec A P = 0) : evalVec (vsAdd F A C) P = 0 := by
  simp [vsAdd, evalVec, h, cross3_zero_left]

theorem vsAdd_zero_right (F : FrameExpr) (A C : GeomExpr false) (P : HomogPlacement ℝ)
    (h : evalVec C P = 0) : evalVec (vsAdd F A C) P = 0 := by
  simp [vsAdd, D_dir, J_pt, evalVec, h, cross3_zero_left, cross3_zero_right]

theorem vsMul_zero_left (F : FrameExpr) (A C : GeomExpr false) (P : HomogPlacement ℝ)
    (h : evalVec A P = 0) : evalVec (vsMul F A C) P = 0 := by
  simp [vsMul, Y_pt, evalVec, h, cross3_zero_left]

theorem vsMul_zero_right (F : FrameExpr) (A C : GeomExpr false) (P : HomogPlacement ℝ)
    (h : evalVec C P = 0) : evalVec (vsMul F A C) P = 0 := by
  simp [vsMul, J_pt, evalVec, h, cross3_zero_left, cross3_zero_right]

theorem vsNeg_zero (F : FrameExpr) (A : GeomExpr false) (P : HomogPlacement ℝ)
    (h : evalVec A P = 0) : evalVec (vsNeg F A) P = 0 := by
  simp [vsNeg, evalVec, h, cross3_zero_left]

theorem vsSub_zero_left (F : FrameExpr) (A C : GeomExpr false) (P : HomogPlacement ℝ)
    (h : evalVec A P = 0) : evalVec (vsSub F A C) P = 0 :=
  vsAdd_zero_left F A (vsNeg F C) P h

theorem vsSub_zero_right (F : FrameExpr) (A C : GeomExpr false) (P : HomogPlacement ℝ)
    (h : evalVec C P = 0) : evalVec (vsSub F A C) P = 0 :=
  vsAdd_zero_right F A (vsNeg F C) P (vsNeg_zero F C P h)

theorem onLine_Ly_iff {F : FrameExpr} {T : Matrix (Fin 3) (Fin 3) ℝ} {P : HomogPlacement ℝ}
    {Q : GeomExpr false} {r : ℝ} (hF : FrameAligned F P T) (hQ : ChartPt F T P Q r) :
    dot3 (evalVec Q P) (evalVec (Ly F) P) = 0 ↔ r = 0 := by
  rcases hF with ⟨hT, ⟨cO, hcO, hO⟩, _, ⟨cV, hcV, hV⟩, _⟩
  rcases hQ with ⟨cQ, hcQ, hQv⟩
  have hLy : evalVec (Ly F) P = (cO * cV) • (T.adjugateᵀ *ᵥ cross3 ![0, 0, 1] ![0, 1, 0]) := by
    simp only [Ly, evalVec, hO, hV, cross3_smul_left, cross3_smul_right, smul_smul, cross3_mulVec_eq]
    congr 1; ring
  rw [hQv, hLy]
  have hdot_eq : dot3 (cQ • (T *ᵥ ![r, 0, 1]))
      ((cO * cV) • (T.adjugateᵀ *ᵥ cross3 ![0, 0, 1] ![0, 1, 0])) =
      cQ * (cO * cV) * dot3 (T *ᵥ ![r, 0, 1]) (T.adjugateᵀ *ᵥ cross3 ![0, 0, 1] ![0, 1, 0]) := by
    simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring
  rw [hdot_eq, dot3_mulVec_adjugate]
  have hdot : dot3 ![r, 0, 1] (cross3 ![0, 0, 1] ![0, 1, 0]) = -r := by
    simp [dot3, cross3]
  rw [hdot]
  have hnz : cQ * (cO * cV) * T.det ≠ 0 :=
    mul_ne_zero (mul_ne_zero hcQ (mul_ne_zero hcO hcV)) hT
  constructor
  · intro h
    have hmul : cQ * (cO * cV) * T.det * (-r) = 0 := by
      calc cQ * (cO * cV) * T.det * (-r) = cQ * (cO * cV) * (T.det * -r) := by ring
        _ = 0 := h
    rcases mul_eq_zero.1 hmul with hbad | hr
    · exact absurd hbad hnz
    · linarith
  · intro hr; rw [hr]; ring

/-- Fold-sum `∑ j : Fin k, f j` on `Lx` via `vsAdd`, returning `F.O` when `k = 0`. -/
def vsSum (F : FrameExpr) : ∀ k : ℕ, (Fin k → GeomExpr false) → GeomExpr false
  | 0, _ => F.O
  | k + 1, f => vsAdd F (vsSum F k (fun i => f i.castSucc)) (f (Fin.last k))

theorem chartPt_vsSum {F T P} (hF : FrameAligned F P T) :
    ∀ (k : ℕ) (f : Fin k → GeomExpr false) (val : Fin k → ℝ),
      (∀ i, ChartPt F T P (f i) (val i)) →
      ChartPt F T P (vsSum F k f) (∑ i : Fin k, val i)
  | 0, _, _, _ => by simpa [vsSum] using chartPt_O hF
  | k + 1, f, val, hf => by
    rw [Fin.sum_univ_castSucc]
    exact chartPt_add hF
      (chartPt_vsSum hF k (fun i => f i.castSucc) (fun i => val i.castSucc) fun i => hf i.castSucc)
      (hf (Fin.last k))

theorem vsSum_zero (F : FrameExpr) (P : HomogPlacement ℝ) :
    ∀ (k : ℕ) (f : Fin k → GeomExpr false),
      (∃ i, evalVec (f i) P = 0) → evalVec (vsSum F k f) P = 0
  | 0, _, ⟨i, _⟩ => Fin.elim0 i
  | k + 1, f, ⟨i, hi⟩ => by
    revert hi
    refine Fin.lastCases ?_ ?_ i
    · intro hi; exact vsAdd_zero_right F _ _ P hi
    · intro j hi; exact vsAdd_zero_left F _ _ P (vsSum_zero F P k _ ⟨j, hi⟩)

/-- Recursive Laplace determinant expression on `Lx` (Section 4.2, p. 6). -/
def detExpr (F : FrameExpr) : ∀ {n : ℕ}, (Fin n → Fin n → GeomExpr false) → GeomExpr false
  | 0, _ => E_pt F
  | _ + 1, M =>
    vsSum F _ fun j =>
      let prod := vsMul F (M 0 j) (detExpr F fun r c => M r.succ (j.succAbove c))
      if j.1 % 2 = 0 then prod else vsNeg F prod

theorem chartPt_detExpr {F T P} (hF : FrameAligned F P T) :
    ∀ {n : ℕ} (M : Fin n → Fin n → GeomExpr false) (val : Fin n → Fin n → ℝ),
      (∀ r c, ChartPt F T P (M r c) (val r c)) →
      ChartPt F T P (detExpr F M) (Matrix.of val).det
  | 0, M, val, _ => by
    simpa [detExpr, Matrix.det_isEmpty] using chartPt_E hF
  | n + 1, M, val, hM => by
    rw [Matrix.det_succ_row_zero]
    refine chartPt_vsSum hF (n + 1) _ _ fun j => ?_
    have ih := chartPt_detExpr hF (fun r c => M r.succ (j.succAbove c))
      (fun r c => val r.succ (j.succAbove c)) fun r c => hM r.succ (j.succAbove c)
    have hmul := chartPt_mul hF (hM 0 j) ih
    have hsign : (-1 : ℝ) ^ (j : ℕ) = if j.1 % 2 = 0 then 1 else -1 := by
      rcases Nat.mod_two_eq_zero_or_one j.1 with h0 | h1
      · have hj : j.1 = 2 * (j.1 / 2) := by omega
        rw [h0, hj, pow_mul]; norm_num
      · have hj : j.1 = 2 * (j.1 / 2) + 1 := by omega
        rw [h1, hj, pow_add, pow_mul]; norm_num
    dsimp only
    split_ifs with hpar
    · have hs1 : (-1 : ℝ) ^ (j : ℕ) = 1 := by rw [hsign]; simp [hpar]
      rw [hs1, one_mul]
      exact hmul
    · have hs1 : (-1 : ℝ) ^ (j : ℕ) = -1 := by rw [hsign]; simp [hpar]
      have heq : ((-1 : ℝ) ^ (j : ℕ) * of val 0 j * ((of val).submatrix Fin.succ j.succAbove).det) =
          -(val 0 j * (of fun r c => val r.succ (j.succAbove c)).det) := by
        rw [hs1]; simp [Matrix.submatrix]
      rw [heq]
      exact chartPt_neg hF hmul

theorem detExpr_eq_zero_of_entry_zero (F : FrameExpr) (P : HomogPlacement ℝ) :
    ∀ {n : ℕ} (M : Fin n → Fin n → GeomExpr false) (r c : Fin n),
      evalVec (M r c) P = 0 → evalVec (detExpr F M) P = 0
  | 0, _, r, _, _ => Fin.elim0 r
  | n + 1, M, r, c, hzero => by
    revert hzero
    refine Fin.cases ?_ ?_ r
    · intro hzero
      refine vsSum_zero F P (n + 1) _ ⟨c, ?_⟩
      have hm : evalVec (vsMul F (M 0 c) (detExpr F fun r' c' => M r'.succ (c.succAbove c'))) P = 0 :=
        vsMul_zero_left F _ _ P hzero
      dsimp only
      split_ifs <;> simp [hm, vsNeg_zero]
    · intro r' hzero
      cases n with
      | zero => exact Fin.elim0 r'
      | succ m =>
        let j : Fin (m + 2) := if c = 0 then 1 else 0
        have hjc : j ≠ c := by
          dsimp [j]
          split_ifs with hc0
          · subst hc0; intro h
            have hv := congrArg Fin.val h
            change 1 % (m + 2) = 0 at hv
            rw [Nat.mod_eq_of_lt (by omega)] at hv
            omega
          · exact Ne.symm hc0
        obtain ⟨c', hc'⟩ := Fin.exists_succAbove_eq hjc.symm
        have ih := detExpr_eq_zero_of_entry_zero F P (n := m + 1)
          (fun rr cc => M rr.succ (j.succAbove cc)) r' c' (by simpa [hc'] using hzero)
        refine vsSum_zero F P (m + 2) _ ⟨j, ?_⟩
        have hm : evalVec (vsMul F (M 0 j) (detExpr F fun r1 c1 => M r1.succ (j.succAbove c1))) P = 0 :=
          vsMul_zero_right F _ _ P ih
        dsimp only
        split_ifs
        · exact hm
        · exact vsNeg_zero F _ P hm

end ProjectiveFrameAndVonStaudt

section System2730

/-- Initial 4-point frame test expressions `(O*, U*, V*, W*)` for ordered `a < b < c < d`
    (Preprint 1, Section 4.2, p. 6). -/
def O_star (a b c : V) : GeomExpr false := .meet (.join (.var a) (.var b)) (.join (.var a) (.var c))
def U_star (a b c d : V) : GeomExpr false := .meet (.join (.var b) (O_star a b c)) (.join (.var b) (.var d))
def V_star (a b c d : V) : GeomExpr false := .meet (.join (.var c) (O_star a b c)) (.join (.var c) (.var d))
def W_star (a b c d : V) : GeomExpr false := .meet (.join (.var d) (U_star a b c d)) (.join (.var d) (V_star a b c d))

def initFrame (a b c d : V) : FrameExpr :=
  ⟨O_star a b c, U_star a b c d, V_star a b c d, W_star a b c d⟩

theorem eval_initFrame (a b c d : V) (P : HomogPlacement ℝ) :
    (IsProjFrame (P a) (P b) (P c) (P d) →
      ∃ T : Matrix (Fin 3) (Fin 3) ℝ, FrameAligned (initFrame a b c d) P T ∧
        (∃ z0 : ℝ, z0 ≠ 0 ∧ evalVec (O_star a b c) P = z0 • P a) ∧
        (∃ z1 : ℝ, z1 ≠ 0 ∧ evalVec (U_star a b c d) P = z1 • P b) ∧
        (∃ z2 : ℝ, z2 ≠ 0 ∧ evalVec (V_star a b c d) P = z2 • P c) ∧
        (∃ z3 : ℝ, z3 ≠ 0 ∧ evalVec (W_star a b c d) P = z3 • P d)) ∧
    (¬ IsProjFrame (P a) (P b) (P c) (P d) → evalVec (W_star a b c d) P = 0) := by
  have hcross_triple : ∀ u v w : Fin 3 → ℝ,
      cross3 (cross3 u v) (cross3 u w) = det3 u v w • u := by
    intro u v w; ext i; fin_cases i <;> (simp [cross3, det3, Matrix.det_fin_three]; ring)
  have hO : evalVec (O_star a b c) P = det3 (P a) (P b) (P c) • P a := by
    simpa [O_star, evalVec] using hcross_triple (P a) (P b) (P c)
  have hdet_ba : det3 (P b) (P a) (P d) = -det3 (P a) (P b) (P d) := by
    simp [det3, Matrix.det_fin_three]; ring
  have hdet_ca : det3 (P c) (P a) (P d) = -det3 (P a) (P c) (P d) := by
    simp [det3, Matrix.det_fin_three]; ring
  have hdet_db : det3 (P d) (P b) (P c) = det3 (P b) (P c) (P d) := by
    simp [det3, Matrix.det_fin_three]; ring
  have hU : evalVec (U_star a b c d) P =
      (-(det3 (P a) (P b) (P c) * det3 (P a) (P b) (P d))) • P b := by
    simp only [U_star, evalVec, hO, cross3_smul_left, cross3_smul_right, hcross_triple, smul_smul, hdet_ba]
    congr 1; ring
  have hV : evalVec (V_star a b c d) P =
      (-(det3 (P a) (P b) (P c) * det3 (P a) (P c) (P d))) • P c := by
    simp only [V_star, evalVec, hO, cross3_smul_left, cross3_smul_right, hcross_triple, smul_smul, hdet_ca]
    congr 1; ring
  have hW : evalVec (W_star a b c d) P =
      (det3 (P a) (P b) (P c) ^ 2 * det3 (P a) (P b) (P d) *
        det3 (P a) (P c) (P d) * det3 (P b) (P c) (P d)) • P d := by
    simp only [W_star, evalVec, hU, hV, cross3_smul_right, cross3_smul_left, hcross_triple,
      smul_smul, hdet_db]
    congr 1; ring
  constructor
  · intro hf
    obtain ⟨T, z0, z1, z2, z3, hT, hz0, hz1, hz2, hz3, hTa, hTb, hTc, hTd⟩ :=
      exists_gl3_frame_map hf
    rcases hf with ⟨habc, habd, hacd, hbcd⟩
    refine ⟨T, ⟨hT, ?_, ?_, ?_, ?_⟩,
      ⟨det3 (P a) (P b) (P c), habc, hO⟩,
      ⟨-(det3 (P a) (P b) (P c) * det3 (P a) (P b) (P d)), neg_ne_zero.2 (mul_ne_zero habc habd), hU⟩,
      ⟨-(det3 (P a) (P b) (P c) * det3 (P a) (P c) (P d)), neg_ne_zero.2 (mul_ne_zero habc hacd), hV⟩,
      ⟨det3 (P a) (P b) (P c) ^ 2 * det3 (P a) (P b) (P d) * det3 (P a) (P c) (P d) * det3 (P b) (P c) (P d),
        mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 habc) habd) hacd) hbcd, hW⟩⟩
    · refine ⟨det3 (P a) (P b) (P c) / z0, div_ne_zero habc hz0, ?_⟩
      rw [hTa, smul_smul, div_mul_cancel₀ _ hz0]; exact hO
    · refine ⟨-(det3 (P a) (P b) (P c) * det3 (P a) (P b) (P d)) / z1,
        div_ne_zero (neg_ne_zero.2 (mul_ne_zero habc habd)) hz1, ?_⟩
      rw [hTb, smul_smul, div_mul_cancel₀ _ hz1]; exact hU
    · refine ⟨-(det3 (P a) (P b) (P c) * det3 (P a) (P c) (P d)) / z2,
        div_ne_zero (neg_ne_zero.2 (mul_ne_zero habc hacd)) hz2, ?_⟩
      rw [hTc, smul_smul, div_mul_cancel₀ _ hz2]; exact hV
    · refine ⟨(det3 (P a) (P b) (P c) ^ 2 * det3 (P a) (P b) (P d) *
          det3 (P a) (P c) (P d) * det3 (P b) (P c) (P d)) / z3,
        div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 habc) habd) hacd) hbcd) hz3, ?_⟩
      rw [hTd, smul_smul, div_mul_cancel₀ _ hz3]; exact hW
  · intro hnf
    rw [hW]
    have hzero : det3 (P a) (P b) (P c) = 0 ∨ det3 (P a) (P b) (P d) = 0 ∨
        det3 (P a) (P c) (P d) = 0 ∨ det3 (P b) (P c) (P d) = 0 := by
      simp only [IsProjFrame, not_and_or, not_not] at hnf
      exact hnf
    rcases hzero with h | h | h | h <;> simp [h]

/-- Transformed chart frame `(O*, X_t, Y_t, W*)` for integer `t` (`2 ≤ t ≤ 14`). -/
def shiftedFrame (a b c d : V) (t : ℕ) : FrameExpr :=
  let F0 := initFrame a b c d
  ⟨O_star a b c, J_pt F0 (natPt F0 t), Y_pt F0 (natPt F0 t), W_star a b c d⟩

/-- The explicit 3×3 matrix `M_t` taking `([0,0,1], [1,0,0], [0,1,0], [1,1,1])`
    to `((t-1)^2 [0,0,1], t [t,1,1], (t-1) [0,t,1], t^2 [1,1,1])`. -/
def shiftMat (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t ^ 2, 0, 0;
     t, t * (t - 1), 0;
     t, t - 1, (t - 1) ^ 2]

theorem shiftMat_det (t : ℝ) : (shiftMat t).det = t ^ 3 * (t - 1) ^ 3 := by
  simp [shiftMat, Matrix.det_fin_three]; ring

theorem shiftedFrame_aligned (a b c d : V) (t : ℕ) (ht : 2 ≤ t)
    (P : HomogPlacement ℝ) (T0 : Matrix (Fin 3) (Fin 3) ℝ)
    (hF0 : FrameAligned (initFrame a b c d) P T0) :
    FrameAligned (shiftedFrame a b c d t) P (T0 * shiftMat (t : ℝ)) := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have ht1 : (t : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : t ≠ 1))
  have hTdet : (T0 * shiftMat (t : ℝ)).det ≠ 0 := by
    rw [Matrix.det_mul, shiftMat_det]
    exact mul_ne_zero hF0.1 (mul_ne_zero (pow_ne_zero 3 ht0) (pow_ne_zero 3 ht1))
  have hnat := chartPt_natPt hF0 t
  rcases hnat with ⟨cnt, hcnt, hnt_vec⟩
  have hXeq : J_pt (initFrame a b c d) (natPt (initFrame a b c d) t) =
      substGeom (frameSubst4 (initFrame a b c d) (natPt (initFrame a b c d) t) (natPt (initFrame a b c d) t))
        (J_pt stdF (.var 4)) := rfl
  have hYeq : Y_pt (initFrame a b c d) (natPt (initFrame a b c d) t) =
      substGeom (frameSubst4 (initFrame a b c d) (natPt (initFrame a b c d) t) (natPt (initFrame a b c d) t))
        (Y_pt stdF (.var 4)) := rfl
  have hmv_assoc : ∀ v : Fin 3 → ℝ, (T0 * shiftMat (t : ℝ)) *ᵥ v = T0 *ᵥ (shiftMat (t : ℝ) *ᵥ v) :=
    fun v => (Matrix.mulVec_mulVec v T0 (shiftMat (t : ℝ))).symm
  refine ⟨hTdet, ?_, ?_, ?_, ?_⟩
  · rcases hF0.2.1 with ⟨cO, hcO, hO⟩
    refine ⟨cO / (t - 1) ^ 2, div_ne_zero hcO (pow_ne_zero 2 ht1), ?_⟩
    have hmv : shiftMat (t : ℝ) *ᵥ ![0, 0, 1] = ((t : ℝ) - 1) ^ 2 • ![0, 0, 1] := by
      ext i; fin_cases i <;> simp [shiftMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hmv_assoc, hmv, Matrix.mulVec_smul, smul_smul, div_mul_cancel₀ _ (pow_ne_zero 2 ht1)]
    exact hO
  · dsimp only [shiftedFrame]
    rw [hXeq]
    rcases evalVec_aligned_transfer (initFrame a b c d) P T0 hF0
      (natPt (initFrame a b c d) t) (natPt (initFrame a b c d) t)
      ![(t : ℝ), 0, 1] ![(t : ℝ), 0, 1] cnt cnt hcnt hcnt hnt_vec hnt_vec
      (J_pt stdF (.var 4)) with ⟨k, hk, hvec⟩
    have hstd : evalVec (J_pt stdF (.var 4)) (fun v => match v with
        | 0 => ![0, 0, (1 : ℝ)] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![1, 1, 1]
        | 4 => ![(t : ℝ), 0, 1] | _ => ![(t : ℝ), 0, 1]) = (-1 : ℝ) • ![(t : ℝ), 1, 1] := by
      ext i; fin_cases i <;> (simp [J_pt, L1, stdF, evalVec, cross3]; try ring)
    have hmv : shiftMat (t : ℝ) *ᵥ ![1, 0, 0] = (t : ℝ) • ![(t : ℝ), 1, 1] := by
      ext i; fin_cases i <;> (simp [shiftMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; try ring)
    rw [hstd, Matrix.mulVec_smul, smul_smul] at hvec
    refine ⟨-(k / t), neg_ne_zero.2 (div_ne_zero hk ht0), ?_⟩
    rw [hmv_assoc, hmv, Matrix.mulVec_smul, smul_smul, hvec]
    congr 1; field_simp [ht0]
  · dsimp only [shiftedFrame]
    rw [hYeq]
    rcases evalVec_aligned_transfer (initFrame a b c d) P T0 hF0
      (natPt (initFrame a b c d) t) (natPt (initFrame a b c d) t)
      ![(t : ℝ), 0, 1] ![(t : ℝ), 0, 1] cnt cnt hcnt hcnt hnt_vec hnt_vec
      (Y_pt stdF (.var 4)) with ⟨k, hk, hvec⟩
    have hstd : evalVec (Y_pt stdF (.var 4)) (fun v => match v with
        | 0 => ![0, 0, (1 : ℝ)] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![1, 1, 1]
        | 4 => ![(t : ℝ), 0, 1] | _ => ![(t : ℝ), 0, 1]) = (1 : ℝ) • ![0, (t : ℝ), 1] := by
      ext i; fin_cases i <;>
        (dsimp; simp [Y_pt, Ly, D_minus, E_pt, B_pt, L1, Lx, h_line, stdF, evalVec, cross3])
    have hmv : shiftMat (t : ℝ) *ᵥ ![0, 1, 0] = ((t : ℝ) - 1) • ![0, (t : ℝ), 1] := by
      ext i; fin_cases i <;> (simp [shiftMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; try ring)
    rw [hstd, one_smul] at hvec
    refine ⟨k / (t - 1), div_ne_zero hk ht1, ?_⟩
    rw [hmv_assoc, hmv, Matrix.mulVec_smul, smul_smul, div_mul_cancel₀ _ ht1, hvec]
  · rcases hF0.2.2.2.2 with ⟨cW, hcW, hW⟩
    refine ⟨cW / t ^ 2, div_ne_zero hcW (pow_ne_zero 2 ht0), ?_⟩
    have hmv : shiftMat (t : ℝ) *ᵥ ![1, 1, 1] = (t : ℝ) ^ 2 • ![1, 1, 1] := by
      ext i; fin_cases i <;> (simp [shiftMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; try ring)
    rw [hmv_assoc, hmv, Matrix.mulVec_smul, smul_smul, div_mul_cancel₀ _ (pow_ne_zero 2 ht0)]
    exact hW

/-- Horizon condition in initial coordinates `(x, y, z)`: Eq. (4.2) `(1 - t) x - t y + t^2 z = 0`
    iff the third coordinate in the shifted chart is zero. -/
theorem shiftMat_third_coord (t : ℝ) (ht0 : t ≠ 0) (ht1 : t - 1 ≠ 0) (v : Fin 3 → ℝ) :
    let w : Fin 3 → ℝ := ![
      v 0 / t ^ 2,
      (v 1 - t * (v 0 / t ^ 2)) / (t * (t - 1)),
      ((1 - t) * v 0 - t * v 1 + t ^ 2 * v 2) / (t ^ 2 * (t - 1) ^ 2)]
    shiftMat t *ᵥ w = v ∧ (w 2 = 0 ↔ (1 - t) * v 0 - t * v 1 + t ^ 2 * v 2 = 0) := by
  intro w
  constructor
  · ext i; fin_cases i
    · dsimp [shiftMat, w]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [ht0]
    · dsimp [shiftMat, w]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [ht0, ht1]; ring
    · dsimp [shiftMat, w]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [ht0, ht1]; ring
  · simp [w, ht0, ht1]

/-- Pigeonhole Lemma (Section 4.2, Eq. 4.2): For any placement `P` with a projective frame
    `(a, b, c, d)` there exists `k : Fin 13` (`t = k + 2 ∈ {2..14}`) such that every vertex
    in `Fin 10` avoids the horizon of `shiftedFrame a b c d t`. -/
theorem exists_valid_t_on_frame (a b c d : V) (P : HomogPlacement ℝ)
    (hf : IsProjFrame (P a) (P b) (P c) (P d)) (hPz : ∀ v : V, P v ≠ 0) :
    ∃ T0 : Matrix (Fin 3) (Fin 3) ℝ, FrameAligned (initFrame a b c d) P T0 ∧
      ∃ k : Fin 13, ∀ v : V,
        let T := T0 * shiftMat (k.1 + 2 : ℕ)
        ∃ q : Fin 3 → ℝ, T *ᵥ q = P v ∧ q 2 ≠ 0 := by
  obtain ⟨T0, hF0, _, _, _, _⟩ := (eval_initFrame a b c d P).1 hf
  -- For each vertex `v`, compute `w_v = T0⁻¹ *ᵥ P v`. Since `P v ≠ 0`, `w_v ≠ 0`.
  have hT0inv : ∀ v : V, ∃ w : Fin 3 → ℝ, T0 *ᵥ w = P v ∧ w ≠ 0 := by
    intro v
    refine ⟨T0⁻¹ *ᵥ P v, ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hF0.1), Matrix.one_mulVec]
    · intro hw0
      apply hPz v
      calc P v = (T0 * T0⁻¹) *ᵥ P v := by
              rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hF0.1), Matrix.one_mulVec]
        _ = T0 *ᵥ (T0⁻¹ *ᵥ P v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  choose w hw_mul hw_ne using hT0inv
  have mul_inv_smul : ∀ (c : ℝ) (u : Fin 3 → ℝ), T0⁻¹ *ᵥ (c • (T0 *ᵥ u)) = c • u := fun c u => by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hF0.1), Matrix.one_mulVec]
  -- Check the 4 frame vertices first: `(w_a, w_b, w_c, w_d)` are scalar multiples of `std`.
  have ha_std : ∃ ca : ℝ, ca ≠ 0 ∧ w a = ca • ![0, 0, 1] := by
    rcases hF0.2.1 with ⟨cO, hcO, hO⟩
    rcases (eval_initFrame a b c d P).1 hf with ⟨_, _, ⟨z0, hz0, hOa⟩, _, _, _⟩
    have hmul : T0 *ᵥ w a = (z0⁻¹ * cO) • (T0 *ᵥ ![0, 0, 1]) := by
      rw [hw_mul a]
      have hsame : z0 • P a = cO • (T0 *ᵥ ![0, 0, 1]) := hOa.symm.trans hO
      calc P a = z0⁻¹ • (z0 • P a) := by rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
        _ = z0⁻¹ • (cO • (T0 *ᵥ ![0, 0, 1])) := by rw [hsame]
        _ = (z0⁻¹ * cO) • (T0 *ᵥ ![0, 0, 1]) := by rw [smul_smul]
    have h1 := congrArg (T0⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hF0.1),
      Matrix.one_mulVec, mul_inv_smul] at h1
    exact ⟨z0⁻¹ * cO, mul_ne_zero (inv_ne_zero hz0) hcO, h1⟩
  have hb_std : ∃ cb : ℝ, cb ≠ 0 ∧ w b = cb • ![1, 0, 0] := by
    rcases hF0.2.2.1 with ⟨cU, hcU, hU⟩
    rcases (eval_initFrame a b c d P).1 hf with ⟨_, _, _, ⟨z1, hz1, hUb⟩, _, _⟩
    have hmul : T0 *ᵥ w b = (z1⁻¹ * cU) • (T0 *ᵥ ![1, 0, 0]) := by
      rw [hw_mul b]
      have hsame : z1 • P b = cU • (T0 *ᵥ ![1, 0, 0]) := hUb.symm.trans hU
      calc P b = z1⁻¹ • (z1 • P b) := by rw [smul_smul, inv_mul_cancel₀ hz1, one_smul]
        _ = z1⁻¹ • (cU • (T0 *ᵥ ![1, 0, 0])) := by rw [hsame]
        _ = (z1⁻¹ * cU) • (T0 *ᵥ ![1, 0, 0]) := by rw [smul_smul]
    have h1 := congrArg (T0⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hF0.1),
      Matrix.one_mulVec, mul_inv_smul] at h1
    exact ⟨z1⁻¹ * cU, mul_ne_zero (inv_ne_zero hz1) hcU, h1⟩
  have hc_std : ∃ cc : ℝ, cc ≠ 0 ∧ w c = cc • ![0, 1, 0] := by
    rcases hF0.2.2.2.1 with ⟨cV, hcV, hV⟩
    rcases (eval_initFrame a b c d P).1 hf with ⟨_, _, _, _, ⟨z2, hz2, hVc⟩, _⟩
    have hmul : T0 *ᵥ w c = (z2⁻¹ * cV) • (T0 *ᵥ ![0, 1, 0]) := by
      rw [hw_mul c]
      have hsame : z2 • P c = cV • (T0 *ᵥ ![0, 1, 0]) := hVc.symm.trans hV
      calc P c = z2⁻¹ • (z2 • P c) := by rw [smul_smul, inv_mul_cancel₀ hz2, one_smul]
        _ = z2⁻¹ • (cV • (T0 *ᵥ ![0, 1, 0])) := by rw [hsame]
        _ = (z2⁻¹ * cV) • (T0 *ᵥ ![0, 1, 0]) := by rw [smul_smul]
    have h1 := congrArg (T0⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hF0.1),
      Matrix.one_mulVec, mul_inv_smul] at h1
    exact ⟨z2⁻¹ * cV, mul_ne_zero (inv_ne_zero hz2) hcV, h1⟩
  have hd_std : ∃ cd : ℝ, cd ≠ 0 ∧ w d = cd • ![1, 1, 1] := by
    rcases hF0.2.2.2.2 with ⟨cW, hcW, hW⟩
    rcases (eval_initFrame a b c d P).1 hf with ⟨_, _, _, _, _, ⟨z3, hz3, hWd⟩⟩
    have hmul : T0 *ᵥ w d = (z3⁻¹ * cW) • (T0 *ᵥ ![1, 1, 1]) := by
      rw [hw_mul d]
      have hsame : z3 • P d = cW • (T0 *ᵥ ![1, 1, 1]) := hWd.symm.trans hW
      calc P d = z3⁻¹ • (z3 • P d) := by rw [smul_smul, inv_mul_cancel₀ hz3, one_smul]
        _ = z3⁻¹ • (cW • (T0 *ᵥ ![1, 1, 1])) := by rw [hsame]
        _ = (z3⁻¹ * cW) • (T0 *ᵥ ![1, 1, 1]) := by rw [smul_smul]
    have h1 := congrArg (T0⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hF0.1),
      Matrix.one_mulVec, mul_inv_smul] at h1
    exact ⟨z3⁻¹ * cW, mul_ne_zero (inv_ne_zero hz3) hcW, h1⟩
  -- Define bad set of `k : Fin 13` where `(1 - t) x - t y + t^2 z = 0` for some `v ∉ {a,b,c,d}`.
  let horPoly (v : V) : Polynomial ℝ :=
    Polynomial.C (w v 2) * Polynomial.X ^ 2 -
      Polynomial.C (w v 0 + w v 1) * Polynomial.X + Polynomial.C (w v 0)
  have hhor_eval : ∀ v (t : ℝ),
      (horPoly v).eval t = (1 - t) * w v 0 - t * w v 1 + t ^ 2 * w v 2 := fun v t => by
    simp [horPoly]; ring
  have hhor_ne : ∀ v : V, horPoly v ≠ 0 := by
    intro v hp0
    apply hw_ne v
    have hc0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) hp0
    have hc1 := congrArg (fun p : Polynomial ℝ => p.coeff 1) hp0
    have hc2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) hp0
    simp only [horPoly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero,
      Nat.reduceEqDiff, ↓reduceIte, sub_zero, zero_sub, add_zero, zero_add] at hc0 hc1 hc2
    ext i
    fin_cases i
    · exact hc0
    · change w v 1 = 0; linarith
    · exact hc2
  have hhor_natDeg : ∀ v : V, (horPoly v).natDegree ≤ 2 := fun v => by
    dsimp [horPoly]
    compute_degree!
  let bad : V → Finset (Fin 13) := fun v =>
    Finset.univ.filter fun k : Fin 13 => (horPoly v).IsRoot ((k.1 + 2 : ℕ) : ℝ)
  have hbad_card : ∀ v : V, (bad v).card ≤ 2 := by
    intro v
    have hinj : Function.Injective (fun k : Fin 13 => ((k.1 + 2 : ℕ) : ℝ)) := by
      intro k1 k2 h
      have hnat : k1.1 + 2 = k2.1 + 2 := Nat.cast_injective h
      exact Fin.ext (by omega)
    have hsub : (bad v).image (fun k : Fin 13 => ((k.1 + 2 : ℕ) : ℝ)) ⊆ (horPoly v).roots.toFinset := by
      intro x hx
      simp only [Finset.mem_image, bad, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨k, hk, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hhor_ne v)]
      exact hk
    calc (bad v).card
        = ((bad v).image (fun k : Fin 13 => ((k.1 + 2 : ℕ) : ℝ))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (horPoly v).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card (horPoly v).roots := Multiset.toFinset_card_le _
      _ ≤ (horPoly v).natDegree := Polynomial.card_roots' _
      _ ≤ 2 := hhor_natDeg v
  let rest : Finset V := Finset.univ \ {a, b, c, d}
  have hrest_card : rest.card ≤ 6 := by
    have ha_ne : a ≠ b := fun h => by
      have : det3 (P a) (P b) (P c) = 0 := by rw [h]; simp [det3, Matrix.det_fin_three]
      exact hf.1 this
    have hac : a ≠ c := fun h => by
      have : det3 (P a) (P b) (P c) = 0 := by rw [h]; simp [det3, Matrix.det_fin_three]
      exact hf.1 this
    have had : a ≠ d := fun h => by
      have : det3 (P a) (P b) (P d) = 0 := by rw [h]; simp [det3, Matrix.det_fin_three]
      exact hf.2.1 this
    have hbc : b ≠ c := fun h => by
      have : det3 (P a) (P b) (P c) = 0 := by rw [h]; simp [det3, Matrix.det_fin_three]
      exact hf.1 this
    have hbd : b ≠ d := fun h => by
      have : det3 (P a) (P b) (P d) = 0 := by rw [h]; simp [det3, Matrix.det_fin_three]
      exact hf.2.1 this
    have hcd : c ≠ d := fun h => by
      have : det3 (P a) (P c) (P d) = 0 := by rw [h]; simp [det3, Matrix.det_fin_three]
      exact hf.2.2.1 this
    have h4 : ({a, b, c, d} : Finset V).card = 4 := by
      simp [Finset.card_insert_of_notMem, ha_ne, hac, had, hbc, hbd, hcd]
    have hsub : ({a, b, c, d} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    change rest.card + ({a, b, c, d} : Finset V).card = (Finset.univ : Finset V).card at hc
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  have hunion_card : (rest.biUnion bad).card < (Finset.univ : Finset (Fin 13)).card := by
    calc (rest.biUnion bad).card
        ≤ ∑ v ∈ rest, (bad v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ rest, 2 := Finset.sum_le_sum fun v _ => hbad_card v
      _ = rest.card * 2 := by simp
      _ ≤ 6 * 2 := Nat.mul_le_mul_right 2 hrest_card
      _ < 13 := by decide
      _ = (Finset.univ : Finset (Fin 13)).card := by simp
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_card
  refine ⟨T0, hF0, k, fun v => ?_⟩
  let t : ℝ := ((k.1 + 2 : ℕ) : ℝ)
  have ht0 : t ≠ 0 := by positivity
  have ht1 : t - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ t := by dsimp [t]; exact_mod_cast (by omega : 2 ≤ k.1 + 2)
    linarith
  have hv_hor : (1 - t) * w v 0 - t * w v 1 + t ^ 2 * w v 2 ≠ 0 := by
    by_cases hva : v = a
    · subst hva; rcases ha_std with ⟨ca, hca, hwa⟩
      rw [hwa]; simp [ht0, hca]
    · by_cases hvb : v = b
      · subst hvb; rcases hb_std with ⟨cb, hcb, hwb⟩
        rw [hwb]; simp [show (1 - t) * cb ≠ 0 by
          exact mul_ne_zero (fun h => ht1 (by linarith)) hcb]
      · by_cases hvc : v = c
        · subst hvc; rcases hc_std with ⟨cc, hcc, hwc⟩
          rw [hwc]
          have heq : (1 - t) * (cc • ![0, 1, 0]) 0 - t * (cc • ![0, 1, 0]) 1 +
              t ^ 2 * (cc • ![0, 1, 0]) 2 = -(t * cc) := by simp
          rw [heq]; exact neg_ne_zero.2 (mul_ne_zero ht0 hcc)
        · by_cases hvd : v = d
          · subst hvd; rcases hd_std with ⟨cd, hcd, hwd⟩
            rw [hwd]
            have heq : (1 - t) * (cd • ![1, 1, 1]) 0 - t * (cd • ![1, 1, 1]) 1 +
                t ^ 2 * (cd • ![1, 1, 1]) 2 = cd * (t - 1) ^ 2 := by simp; ring
            rw [heq]; exact mul_ne_zero hcd (pow_ne_zero 2 ht1)
          · have hv_rest : v ∈ rest := by simp [rest, hva, hvb, hvc, hvd]
            have hnot : k ∉ bad v := fun hmem => hk (Finset.mem_biUnion.2 ⟨v, hv_rest, hmem⟩)
            rw [← hhor_eval v t]
            simpa [bad, Polynomial.IsRoot, t] using hnot
  obtain ⟨hsw, hiff⟩ := shiftMat_third_coord t ht0 ht1 (w v)
  refine ⟨![w v 0 / t ^ 2, (w v 1 - t * (w v 0 / t ^ 2)) / (t * (t - 1)),
    ((1 - t) * w v 0 - t * w v 1 + t ^ 2 * w v 2) / (t ^ 2 * (t - 1) ^ 2)], ?_, ?_⟩
  · dsimp only [t]
    rw [← Matrix.mulVec_mulVec, hsw, hw_mul v]
  · intro hq2; exact hv_hor (hiff.1 hq2)

/-- Rigidity matrix entry over `F` in affine chart coordinates, with structural zeros as `F.O`. -/
def chartRigidityEntry (F : FrameExpr) (e : E) (c : Fin 20) : GeomExpr false :=
  let (i, j) := edgeFn e
  let v : V := ⟨c.1 / 2, by omega⟩
  let coord : Fin 2 := ⟨c.1 % 2, by omega⟩
  if v = i then
    if coord = 0 then vsSub F (X_coord F (.var i)) (X_coord F (.var j))
    else vsSub F (Yx_coord F (.var i)) (Yx_coord F (.var j))
  else if v = j then
    if coord = 0 then vsSub F (X_coord F (.var j)) (X_coord F (.var i))
    else vsSub F (Yx_coord F (.var j)) (Yx_coord F (.var i))
  else F.O

/-- General chart equation (4.3) combining a scalar polynomial expression `expr` (e.g., determinant
    or sum of squared minors) with `∑_{i=0..9} 0 * Yx(p_i) ∈ L_y`. -/
def chartEqWithExpr (a b c d : V) (k : Fin 13) (expr : FrameExpr → GeomExpr false) : StrongEq :=
  let F := shiftedFrame a b c d (k.1 + 2)
  let Q10 := Fin.foldl 10 (fun acc (i : Fin 10) => vsAdd F acc (vsMul F F.O (Yx_coord F (.var i))))
    (expr F)
  .onLine Q10 (Ly F)

theorem chartEqWithExpr_valid_iff {a b c d : V} {k : Fin 13}
    {expr : FrameExpr → GeomExpr false} {valExpr : Placement ℝ → ℝ}
    {P : Placement ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : FrameAligned (shiftedFrame a b c d (k.1 + 2)) (lift1 P) T)
    (hQaff : Placement ℝ)
    (haff : ∀ v : V, ∃ c : ℝ, c ≠ 0 ∧ lift1 P v = c • (T *ᵥ ![(hQaff v).1, (hQaff v).2, 1]))
    (hexpr : ChartPt (shiftedFrame a b c d (k.1 + 2)) T (lift1 P)
      (expr (shiftedFrame a b c d (k.1 + 2))) (valExpr hQaff)) :
    (chartEqWithExpr a b c d k expr).satisfies P ↔ valExpr hQaff = 0 := by
  let F := shiftedFrame a b c d (k.1 + 2)
  have hfold : ∀ m (hm : m ≤ 10),
      ChartPt F T (lift1 P)
        (Fin.foldl m (fun acc (i : Fin m) =>
          vsAdd F acc (vsMul F F.O (Yx_coord F (.var ⟨i.1, by omega⟩)))) (expr F))
        (valExpr hQaff) := by
    intro m hm
    induction m with
    | zero => simpa [Fin.foldl_zero] using hexpr
    | succ m ih =>
      rw [Fin.foldl_succ_last]
      have ih' := ih (by omega)
      rcases haff ⟨m, by omega⟩ with ⟨cv, hcv, hv⟩
      change evalVec (.var ⟨m, by omega⟩) (lift1 P) =
        cv • (T *ᵥ ![(hQaff ⟨m, by omega⟩).1, (hQaff ⟨m, by omega⟩).2, 1]) at hv
      have hYx := (chartPt_X_and_Yx hF (.var ⟨m, by omega⟩) _ _ 1 cv hcv one_ne_zero hv).2
      have hm0 := chartPt_mul hF (chartPt_O hF) hYx
      simpa using chartPt_add hF ih' hm0
  have hQ10 : ChartPt F T (lift1 P)
      (Fin.foldl 10 (fun acc (i : Fin 10) => vsAdd F acc (vsMul F F.O (Yx_coord F (.var i)))) (expr F))
      (valExpr hQaff) := by
    simpa using hfold 10 (le_refl _)
  exact onLine_Ly_iff hF hQ10

theorem chartEqWithExpr_zero_of_noFrame {a b c d : V} {k : Fin 13}
    {expr : FrameExpr → GeomExpr false} {P : Placement ℝ}
    (hnf : ¬ IsProjFrame (lift1 P a) (lift1 P b) (lift1 P c) (lift1 P d)) :
    (chartEqWithExpr a b c d k expr).satisfies P := by
  have hW := (eval_initFrame a b c d (lift1 P)).2 hnf
  have hY : ∀ t, evalVec (Y_pt (initFrame a b c d) (natPt (initFrame a b c d) t)) (lift1 P) = 0 := by
    intro t
    simp [Y_pt, D_minus, E_pt, initFrame, evalVec, hW, cross3_zero_left, cross3_zero_right]
  simp only [chartEqWithExpr, StrongEq.satisfies, Ly, shiftedFrame, evalVec, hY, cross3_zero_right,
    dot3, Pi.zero_apply, mul_zero, add_zero]

theorem chartEqWithExpr_zero_of_horizon {a b c d : V} {k : Fin 13}
    {expr : FrameExpr → GeomExpr false} {P : Placement ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : FrameAligned (shiftedFrame a b c d (k.1 + 2)) (lift1 P) T)
    (v0 : V) (x0 y0 cv : ℝ) (hp0 : lift1 P v0 = cv • (T *ᵥ ![x0, y0, 0])) :
    (chartEqWithExpr a b c d k expr).satisfies P := by
  let F := shiftedFrame a b c d (k.1 + 2)
  have hYx0 : evalVec (Yx_coord F (.var v0)) (lift1 P) = 0 :=
    (eval_X_Yx_horizon hF (.var v0) x0 y0 cv hp0).2
  have hfold : ∀ (m : ℕ) (init : GeomExpr false),
      v0.1 < m → ∀ hm : m ≤ 10,
      evalVec (Fin.foldl m (fun acc (i : Fin m) =>
        vsAdd F acc (vsMul F F.O (Yx_coord F (.var ⟨i.1, by omega⟩)))) init) (lift1 P) = 0 := by
    intro m
    induction m with
    | zero => intro _ hv _; exact absurd hv (Nat.not_lt_zero _)
    | succ m ih =>
      intro init hv hm
      rw [Fin.foldl_succ_last]
      by_cases hvm : v0.1 < m
      · exact vsAdd_zero_left F _ _ (lift1 P) (ih init hvm (by omega))
      · have hlast : (⟨(Fin.last m).1, by omega⟩ : V) = v0 := Fin.ext (by simp; omega)
        exact vsAdd_zero_right F _ _ (lift1 P) (vsMul_zero_right F _ _ (lift1 P) (hlast ▸ hYx0))
  have hQ10 : evalVec (Fin.foldl 10 (fun acc (i : Fin 10) =>
      vsAdd F acc (vsMul F F.O (Yx_coord F (.var i)))) (expr F)) (lift1 P) = 0 := by
    simpa using hfold 10 (expr F) v0.isLt (le_refl _)
  dsimp only [F] at hQ10
  simp [chartEqWithExpr, StrongEq.satisfies, hQ10, dot3]

/-- List of all 210 4-element subsets of `V = Fin 10`, sorted strictly `a < b < c < d`. -/
noncomputable def fourElementTuples : List {S : Finset V // S.card = 4} :=
  (Finset.powersetCard 4 (Finset.univ : Finset V)).attach.toList.map
    fun ⟨S, hS⟩ => ⟨S, (Finset.mem_powersetCard.1 hS).2⟩

theorem fourElementTuples_length : fourElementTuples.length = 210 := by
  simp only [fourElementTuples, List.length_map, Finset.length_toList, Finset.card_attach,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

/-- Extract the 4 sorted elements `(a < b < c < d)` of a 4-element subset `S ⊆ Fin 10`. -/
def extract4 (S : Finset V) (hS : S.card = 4) : {t : V × V × V × V // t.1 ≠ t.2.2.2} :=
  let l := S.sort (· ≤ ·)
  have hl : l.length = 4 := by rw [Finset.length_sort, hS]
  let a := l.get ⟨0, by omega⟩
  let b := l.get ⟨1, by omega⟩
  let c := l.get ⟨2, by omega⟩
  let d := l.get ⟨3, by omega⟩
  have had : a ≠ d := by
    intro heq
    have hnodup : l.Nodup := Finset.sort_nodup _ _
    have h03 := hnodup.get_inj_iff.1 heq
    simp at h03
  ⟨(a, b, c, d), had⟩

private theorem extract4_spec (S : Finset V) (hS : S.card = 4) :
    let t := (extract4 S hS).1
    t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2.1 ∈ S ∧ t.2.2.2 ∈ S ∧
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
    t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
  dsimp [extract4]
  have hmem : ∀ i : Fin 4, (S.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort, hS]; exact i.isLt⟩ ∈ S := by
    intro i; rw [← Finset.mem_sort (· ≤ ·)]; exact List.get_mem _ _
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  refine ⟨hmem 0, hmem 1, hmem 2, hmem 3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> have h' := hnd.get_inj_iff.1 h <;> simp at h'

/-- The finite system of **2730 strong geometric equations** for `F = 0` (Preprint 1, Section 4.2, Eq. 4.3). -/
noncomputable def system2730 : StrongSystem :=
  fourElementTuples.flatMap fun ⟨S, hS⟩ =>
    let ⟨(a, b, c, d), had⟩ := extract4 S hS
    (List.finRange 13).map fun k =>
      chartEqWithExpr a b c d k fun F =>
        detExpr F fun r col => chartRigidityEntry F r (unpinCol a d had false col)

theorem system2730_length : system2730.length = 2730 := by
  simp only [system2730, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul, fourElementTuples_length]

theorem chart_pinned_valid_iff {a b c d : V} (had : a ≠ d) {k : Fin 13}
    {P : Placement ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : FrameAligned (shiftedFrame a b c d (k.1 + 2)) (lift1 P) T)
    (hQaff : Placement ℝ)
    (haff : ∀ v : V, ∃ c : ℝ, c ≠ 0 ∧ lift1 P v = c • (T *ᵥ ![(hQaff v).1, (hQaff v).2, 1]))
    (hQa : hQaff a = (0, 0)) (hQd : hQaff d = (1, 1)) :
    (chartEqWithExpr a b c d k fun F =>
      detExpr F fun r col => chartRigidityEntry F r (unpinCol a d had false col)).satisfies P ↔
      evalF P = 0 := by
  let F := shiftedFrame a b c d (k.1 + 2)
  have hEntry : ∀ r (c : Fin 20), ChartPt F T (lift1 P) (chartRigidityEntry F r c) (rigidityMatrix hQaff r c) := by
    intro r c
    dsimp [chartRigidityEntry, rigidityMatrix, rigidityEntry]
    rcases haff (edgeFn r).1 with ⟨c1, hc1, h1⟩
    rcases haff (edgeFn r).2 with ⟨c2, hc2, h2⟩
    change evalVec (.var (edgeFn r).1) (lift1 P) = c1 • (T *ᵥ ![(hQaff (edgeFn r).1).1, (hQaff (edgeFn r).1).2, 1]) at h1
    change evalVec (.var (edgeFn r).2) (lift1 P) = c2 • (T *ᵥ ![(hQaff (edgeFn r).2).1, (hQaff (edgeFn r).2).2, 1]) at h2
    have hX1 := (chartPt_X_and_Yx hF (.var (edgeFn r).1) _ _ 1 c1 hc1 one_ne_zero
      (by simpa [one_smul] using h1)).1
    have hY1 := (chartPt_X_and_Yx hF (.var (edgeFn r).1) _ _ 1 c1 hc1 one_ne_zero
      (by simpa [one_smul] using h1)).2
    have hX2 := (chartPt_X_and_Yx hF (.var (edgeFn r).2) _ _ 1 c2 hc2 one_ne_zero
      (by simpa [one_smul] using h2)).1
    have hY2 := (chartPt_X_and_Yx hF (.var (edgeFn r).2) _ _ 1 c2 hc2 one_ne_zero
      (by simpa [one_smul] using h2)).2
    simp only [div_one] at hX1 hY1 hX2 hY2
    set v : V := ⟨c.1 / 2, by omega⟩
    set coord : Fin 2 := ⟨c.1 % 2, by omega⟩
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
  have hM : ∀ r col, ChartPt F T (lift1 P) (chartRigidityEntry F r (unpinCol a d had false col))
      (pinnedMatrixAt a d had false hQaff r col) := fun r col => hEntry r (unpinCol a d had false col)
  have hdet : ChartPt (shiftedFrame a b c d (k.1 + 2)) T (lift1 P)
      (detExpr (shiftedFrame a b c d (k.1 + 2)) fun r col =>
        chartRigidityEntry (shiftedFrame a b c d (k.1 + 2)) r (unpinCol a d had false col))
      ((fun Q => (pinnedMatrixAt a d had false Q).det) hQaff) := by
    dsimp only
    have hmeq : Matrix.of (fun r col => pinnedMatrixAt a d had false hQaff r col) =
        pinnedMatrixAt a d had false hQaff := rfl
    rw [← hmeq]
    exact chartPt_detExpr hF _ _ hM
  rw [chartEqWithExpr_valid_iff (valExpr := fun Q => (pinnedMatrixAt a d had false Q).det) hF hQaff haff hdet]
  obtain ⟨sgn, hsgn⟩ := eval_pinned_eq_mul_evalF a d had false hQaff
  rw [hsgn, hQa, hQd]
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one]
  have hsgn_nz : (sgn : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Units.ne_zero sgn)
  have heval_iff : (sgn : ℝ) * evalF hQaff = 0 ↔ evalF hQaff = 0 := by
    simp [mul_eq_zero, hsgn_nz]
  rw [heval_iff]
  -- Relate `evalF hQaff = 0` to `evalF P = 0` via `Fh_gl3_covariance` and `evalFh_scale_vertex`.
  have hP_aff : ∀ v : V, lift1 P v 2 ≠ 0 := fun _ => by simp [lift1]
  have hQ_z : ∀ v : V, (T⁻¹ *ᵥ lift1 P v) 2 ≠ 0 := by
    intro v
    rcases haff v with ⟨cv, hcv, hv⟩
    have := congrArg (T⁻¹ *ᵥ ·) hv
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hF.1), Matrix.one_mulVec] at this
    rw [this]; simp [hcv]
  have hP_eq : evalF P = evalFh (lift1 P) := (evalFh_lift_one P).symm
  have hQ_eq : evalFh (fun v => T⁻¹ *ᵥ lift1 P v) =
      (∏ v : V, (T⁻¹ *ᵥ lift1 P v) 2 ^ blockDeg v) * evalF hQaff := by
    have h := evalFh_eq_prod_mul_evalF (fun v => T⁻¹ *ᵥ lift1 P v) hQ_z
    have hQaff_eq : (fun v : V => ((T⁻¹ *ᵥ lift1 P v) 0 / (T⁻¹ *ᵥ lift1 P v) 2,
        (T⁻¹ *ᵥ lift1 P v) 1 / (T⁻¹ *ᵥ lift1 P v) 2)) = hQaff := by
      funext v
      rcases haff v with ⟨cv, hcv, hv⟩
      have h1 := congrArg (T⁻¹ *ᵥ ·) hv
      simp only [Matrix.mulVec_mulVec, Matrix.mulVec_smul,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hF.1), Matrix.one_mulVec] at h1
      rw [h1]
      exact Prod.ext (by simp [hcv]) (by simp [hcv])
    simpa [hQaff_eq] using h
  have hcov : evalFh (fun v => T⁻¹ *ᵥ lift1 P v) = T⁻¹.det ^ 8 * evalFh (lift1 P) :=
    Fh_gl3_covariance T⁻¹ (lift1 P)
  have hTinv_det : T⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hF.1
  have hprod_nz : (∏ v : V, (T⁻¹ *ᵥ lift1 P v) 2 ^ blockDeg v) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hQ_z v)
  rw [hP_eq]
  constructor
  · intro hqf
    have h0 : T⁻¹.det ^ 8 * evalFh (lift1 P) = 0 := by
      rw [← hcov, hQ_eq, hqf, mul_zero]
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero 8 hTinv_det)
  · intro hpf
    have h0 : (∏ v : V, (T⁻¹ *ᵥ lift1 P v) 2 ^ blockDeg v) * evalF hQaff = 0 := by
      rw [← hQ_eq, hcov, hpf, mul_zero]
    exact (mul_eq_zero.1 h0).resolve_left hprod_nz

theorem system2730_iff_of_has_frame (P : Placement ℝ)
    (hframe : ∃ a b c d : V, IsProjFrame (lift1 P a) (lift1 P b) (lift1 P c) (lift1 P d)) :
    P ∈ solutionSet system2730 ↔ evalF P = 0 := by
  constructor
  · intro hsol
    rcases hframe with ⟨a, b, c, d, hf⟩
    let S : Finset V := {a, b, c, d}
    have ha_ne : a ≠ b := fun h => by
      have : det3 (lift1 P a) (lift1 P b) (lift1 P c) = 0 := by rw [h]; simp [det3, Matrix.det_fin_three]
      exact hf.1 this
    have hac : a ≠ c := fun h => by
      have : det3 (lift1 P a) (lift1 P b) (lift1 P c) = 0 := by rw [h]; simp [det3, Matrix.det_fin_three]
      exact hf.1 this
    have had : a ≠ d := fun h => by
      have : det3 (lift1 P a) (lift1 P b) (lift1 P d) = 0 := by rw [h]; simp [det3, Matrix.det_fin_three]
      exact hf.2.1 this
    have hbc : b ≠ c := fun h => by
      have : det3 (lift1 P a) (lift1 P b) (lift1 P c) = 0 := by rw [h]; simp [det3, Matrix.det_fin_three]
      exact hf.1 this
    have hbd : b ≠ d := fun h => by
      have : det3 (lift1 P a) (lift1 P b) (lift1 P d) = 0 := by rw [h]; simp [det3, Matrix.det_fin_three]
      exact hf.2.1 this
    have hcd : c ≠ d := fun h => by
      have : det3 (lift1 P a) (lift1 P c) (lift1 P d) = 0 := by rw [h]; simp [det3, Matrix.det_fin_three]
      exact hf.2.2.1 this
    have hScard : S.card = 4 := by
      simp [S, Finset.card_insert_of_notMem, ha_ne, hac, had, hbc, hbd, hcd]
    let ext4 := extract4 S hScard
    let a' := ext4.1.1; let b' := ext4.1.2.1; let c' := ext4.1.2.2.1; let d' := ext4.1.2.2.2
    let had' : a' ≠ d' := ext4.2
    obtain ⟨ha'S, hb'S, hc'S, hd'S, ha'b', ha'c', _, hb'c', hb'd', hc'd'⟩ := extract4_spec S hScard
    have hmemS : ∀ x ∈ S, x = a ∨ x = b ∨ x = c ∨ x = d := by
      intro x hx; simpa [S] using hx
    have hIsFrame' : IsProjFrame (lift1 P a') (lift1 P b') (lift1 P c') (lift1 P d') := by
      have hswap12 : ∀ u v w : Fin 3 → ℝ, det3 u v w ≠ 0 → det3 v u w ≠ 0 := by
        intro u v w h hd; apply h
        have h1 : det3 v u w = -det3 u v w := by simp [det3, Matrix.det_fin_three]; ring
        linarith
      have hswap23 : ∀ u v w : Fin 3 → ℝ, det3 u v w ≠ 0 → det3 u w v ≠ 0 := by
        intro u v w h hd; apply h
        have h1 : det3 u w v = -det3 u v w := by simp [det3, Matrix.det_fin_three]; ring
        linarith
      have hperm3 : ∀ p q r u v w : V,
          (u = p ∨ u = q ∨ u = r) → (v = p ∨ v = q ∨ v = r) → (w = p ∨ w = q ∨ w = r) →
          u ≠ v → u ≠ w → v ≠ w → det3 (lift1 P p) (lift1 P q) (lift1 P r) ≠ 0 →
          det3 (lift1 P u) (lift1 P v) (lift1 P w) ≠ 0 := by
        intro p q r u v w hu hv hw huv huw hvw h0
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
          first
          | exact absurd rfl huv
          | exact absurd rfl huw
          | exact absurd rfl hvw
          | exact h0
          | exact hswap12 _ _ _ h0
          | exact hswap23 _ _ _ h0
          | exact hswap23 _ _ _ (hswap12 _ _ _ h0)
          | exact hswap12 _ _ _ (hswap23 _ _ _ h0)
          | exact hswap23 _ _ _ (hswap12 _ _ _ (hswap23 _ _ _ h0))
      have htriple : ∀ x y z : V, x ∈ S → y ∈ S → z ∈ S → x ≠ y → x ≠ z → y ≠ z →
          det3 (lift1 P x) (lift1 P y) (lift1 P z) ≠ 0 := by
        intro x y z hx hy hz hxy hxz hyz
        have hrem_ne : (S \ ({x, y, z} : Finset V)).Nonempty := by
          rw [← Finset.card_pos]
          have hsub : ({x, y, z} : Finset V) ⊆ S := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          have hc := Finset.card_sdiff_add_card_eq_card hsub
          have hle3 : ({x, y, z} : Finset V).card ≤ 3 :=
            le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
          omega
        obtain ⟨u, hu⟩ := hrem_ne
        obtain ⟨huS, hu_not⟩ := Finset.mem_sdiff.1 hu
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
        rcases hu_not with ⟨hux, huy, huz⟩
        rcases hmemS u huS with hua | hub | huc | hud
        · have hxa : x ≠ a := fun h => hux (hua.trans h.symm)
          have hya : y ≠ a := fun h => huy (hua.trans h.symm)
          have hza : z ≠ a := fun h => huz (hua.trans h.symm)
          exact hperm3 b c d x y z ((hmemS x hx).resolve_left hxa)
            ((hmemS y hy).resolve_left hya) ((hmemS z hz).resolve_left hza) hxy hxz hyz hf.2.2.2
        · have excl_b : ∀ w ∈ S, w ≠ u → w = a ∨ w = c ∨ w = d := fun w hw hwu => by
            rcases hmemS w hw with rfl | hwb | rfl | rfl
            · exact Or.inl rfl
            · exact absurd (hwb.trans hub.symm) hwu
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          exact hperm3 a c d x y z (excl_b x hx (Ne.symm hux)) (excl_b y hy (Ne.symm huy))
            (excl_b z hz (Ne.symm huz)) hxy hxz hyz hf.2.2.1
        · have excl_c : ∀ w ∈ S, w ≠ u → w = a ∨ w = b ∨ w = d := fun w hw hwu => by
            rcases hmemS w hw with rfl | rfl | hwc | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact absurd (hwc.trans huc.symm) hwu
            · exact Or.inr (Or.inr rfl)
          exact hperm3 a b d x y z (excl_c x hx (Ne.symm hux)) (excl_c y hy (Ne.symm huy))
            (excl_c z hz (Ne.symm huz)) hxy hxz hyz hf.2.1
        · have excl_d : ∀ w ∈ S, w ≠ u → w = a ∨ w = b ∨ w = c := fun w hw hwu => by
            rcases hmemS w hw with rfl | rfl | rfl | hwd
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd (hwd.trans hud.symm) hwu
          exact hperm3 a b c x y z (excl_d x hx (Ne.symm hux)) (excl_d y hy (Ne.symm huy))
            (excl_d z hz (Ne.symm huz)) hxy hxz hyz hf.1
      refine ⟨htriple a' b' c' ha'S hb'S hc'S ha'b' ha'c' hb'c',
              htriple a' b' d' ha'S hb'S hd'S ha'b' had' hb'd',
              htriple a' c' d' ha'S hc'S hd'S ha'c' had' hc'd',
              htriple b' c' d' hb'S hc'S hd'S hb'c' hb'd' hc'd'⟩
    have hPz : ∀ v : V, lift1 P v ≠ 0 := fun v h0 => by
      have := congrFun h0 2; simp [lift1] at this
    obtain ⟨T0, hF0, k, hvalid⟩ := exists_valid_t_on_frame a' b' c' d' (lift1 P) hIsFrame' hPz
    have hF := shiftedFrame_aligned a' b' c' d' (k.1 + 2) (by omega) (lift1 P) T0 hF0
    let T := T0 * shiftMat ((k.1 + 2 : ℕ) : ℝ)
    have hTdet : T.det ≠ 0 := hF.1
    have haff_ex : ∀ v : V, ∃ pt : ℝ × ℝ, ∃ c : ℝ, c ≠ 0 ∧ lift1 P v = c • (T *ᵥ ![pt.1, pt.2, 1]) := by
      intro v
      rcases hvalid v with ⟨q, hTq, hq2⟩
      refine ⟨(q 0 / q 2, q 1 / q 2), q 2, hq2, ?_⟩
      change lift1 P v = q 2 • T *ᵥ ![q 0 / q 2, q 1 / q 2, 1]
      rw [← hTq, ← Matrix.mulVec_smul]
      congr 1
      ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hq2]
    choose hQaff haff using haff_ex
    have hQa : hQaff a' = (0, 0) := by
      rcases hF.2.1 with ⟨cO, hcO, hOa⟩
      rcases (eval_initFrame a' b' c' d' (lift1 P)).1 hIsFrame' with ⟨_, _, ⟨z0, hz0, hOa2⟩, _, _, _⟩
      rcases haff a' with ⟨ca, hca, hPa⟩
      have hO_eq : lift1 P a' = (z0⁻¹ * cO) • (T *ᵥ ![0, 0, 1]) := by
        calc lift1 P a' = z0⁻¹ • (z0 • lift1 P a') := by rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
          _ = z0⁻¹ • evalVec (O_star a' b' c') (lift1 P) := by rw [hOa2]
          _ = z0⁻¹ • (cO • (T *ᵥ ![0, 0, 1])) := by exact congrArg (z0⁻¹ • ·) hOa
          _ = (z0⁻¹ * cO) • (T *ᵥ ![0, 0, 1]) := by rw [smul_smul]
      have h1 : ca • (T *ᵥ ![(hQaff a').1, (hQaff a').2, 1]) = (z0⁻¹ * cO) • (T *ᵥ ![0, 0, 1]) :=
        hPa.symm.trans hO_eq
      have h2 := congrArg (T⁻¹ *ᵥ ·) h1
      simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hTdet), Matrix.one_mulVec] at h2
      have h0 := congrFun h2 0; have h1' := congrFun h2 1
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero] at h0 h1'
      ext
      · exact (mul_eq_zero.1 h0).resolve_left hca
      · exact (mul_eq_zero.1 h1').resolve_left hca
    have hQd : hQaff d' = (1, 1) := by
      rcases hF.2.2.2.2 with ⟨cW, hcW, hWd⟩
      rcases (eval_initFrame a' b' c' d' (lift1 P)).1 hIsFrame' with ⟨_, _, _, _, _, ⟨z3, hz3, hWd2⟩⟩
      rcases haff d' with ⟨cd, hcd, hPd⟩
      have hW_eq : lift1 P d' = (z3⁻¹ * cW) • (T *ᵥ ![1, 1, 1]) := by
        calc lift1 P d' = z3⁻¹ • (z3 • lift1 P d') := by rw [smul_smul, inv_mul_cancel₀ hz3, one_smul]
          _ = z3⁻¹ • evalVec (W_star a' b' c' d') (lift1 P) := by rw [hWd2]
          _ = z3⁻¹ • (cW • (T *ᵥ ![1, 1, 1])) := by exact congrArg (z3⁻¹ • ·) hWd
          _ = (z3⁻¹ * cW) • (T *ᵥ ![1, 1, 1]) := by rw [smul_smul]
      have h1 : cd • (T *ᵥ ![(hQaff d').1, (hQaff d').2, 1]) = (z3⁻¹ * cW) • (T *ᵥ ![1, 1, 1]) :=
        hPd.symm.trans hW_eq
      have h2 := congrArg (T⁻¹ *ᵥ ·) h1
      simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hTdet), Matrix.one_mulVec] at h2
      have h3 : cd = z3⁻¹ * cW := by simpa using congrFun h2 2
      have h0 : cd * (hQaff d').1 = z3⁻¹ * cW := by simpa using congrFun h2 0
      have h1' : cd * (hQaff d').2 = z3⁻¹ * cW := by simpa using congrFun h2 1
      ext
      · rw [← h3] at h0; exact mul_left_cancel₀ hcd (h0.trans (mul_one cd).symm)
      · rw [← h3] at h1'; exact mul_left_cancel₀ hcd (h1'.trans (mul_one cd).symm)
    have heq_in : chartEqWithExpr a' b' c' d' k (fun F =>
        detExpr F fun r col => chartRigidityEntry F r (unpinCol a' d' had' false col)) ∈ system2730 := by
      simp only [system2730, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      refine ⟨⟨S, hScard⟩, ?_, k, rfl⟩
      simp [fourElementTuples, Finset.mem_powersetCard, hScard]
    exact (chart_pinned_valid_iff had' hF hQaff haff hQa hQd).1 (hsol _ heq_in)
  · intro heval eq heq
    simp only [system2730, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at heq
    rcases heq with ⟨⟨S, hS⟩, _, k, rfl⟩
    let ext4 := extract4 S hS
    let a := ext4.1.1; let b := ext4.1.2.1; let c := ext4.1.2.2.1; let d := ext4.1.2.2.2
    let had := ext4.2
    by_cases hf : IsProjFrame (lift1 P a) (lift1 P b) (lift1 P c) (lift1 P d)
    · obtain ⟨T0, hF0, _, _, _, _⟩ := (eval_initFrame a b c d (lift1 P)).1 hf
      have hF := shiftedFrame_aligned a b c d (k.1 + 2) (by omega) (lift1 P) T0 hF0
      let T := T0 * shiftMat ((k.1 + 2 : ℕ) : ℝ)
      by_cases hhor : ∃ v0 : V, (T⁻¹ *ᵥ lift1 P v0) 2 = 0
      · rcases hhor with ⟨v0, hv0⟩
        let q := T⁻¹ *ᵥ lift1 P v0
        have hTq : lift1 P v0 = (1 : ℝ) • (T *ᵥ ![q 0, q 1, 0]) := by
          rw [one_smul]
          have h1 : ![q 0, q 1, 0] = q := by ext i; fin_cases i <;> simp [q, hv0]
          rw [h1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hF.1),
            Matrix.one_mulVec]
        exact chartEqWithExpr_zero_of_horizon hF v0 (q 0) (q 1) 1 hTq
      · push Not at hhor
        let hQaff : Placement ℝ := fun v =>
          ((T⁻¹ *ᵥ lift1 P v) 0 / (T⁻¹ *ᵥ lift1 P v) 2,
           (T⁻¹ *ᵥ lift1 P v) 1 / (T⁻¹ *ᵥ lift1 P v) 2)
        have haff : ∀ v : V, ∃ c : ℝ, c ≠ 0 ∧ lift1 P v = c • (T *ᵥ ![(hQaff v).1, (hQaff v).2, 1]) := by
          intro v
          refine ⟨(T⁻¹ *ᵥ lift1 P v) 2, hhor v, ?_⟩
          have h1 : (T⁻¹ *ᵥ lift1 P v) 2 • ![(hQaff v).1, (hQaff v).2, 1] = T⁻¹ *ᵥ lift1 P v := by
            ext i; fin_cases i <;> simp [hQaff, hhor v, mul_div_cancel₀]
          rw [← Matrix.mulVec_smul, h1, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hF.1), Matrix.one_mulVec]
        have hQa : hQaff a = (0, 0) := by
          rcases hF.2.1 with ⟨cO, hcO, hOa⟩
          rcases (eval_initFrame a b c d (lift1 P)).1 hf with ⟨_, _, ⟨z0, hz0, hOa2⟩, _, _, _⟩
          have h1 : T⁻¹ *ᵥ lift1 P a = (z0⁻¹ * cO) • ![0, 0, 1] := by
            have : lift1 P a = (z0⁻¹ * cO) • (T *ᵥ ![0, 0, 1]) := by
              have : z0 • lift1 P a = cO • (T *ᵥ ![0, 0, 1]) := hOa2.symm.trans hOa
              calc lift1 P a = z0⁻¹ • (z0 • lift1 P a) := by rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
                _ = _ := by rw [this, smul_smul]
            rw [this, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hF.1), Matrix.one_mulVec]
          simp [hQaff, h1]
        have hQd : hQaff d = (1, 1) := by
          rcases hF.2.2.2.2 with ⟨cW, hcW, hWd⟩
          rcases (eval_initFrame a b c d (lift1 P)).1 hf with ⟨_, _, _, _, _, ⟨z3, hz3, hWd2⟩⟩
          have h1 : T⁻¹ *ᵥ lift1 P d = (z3⁻¹ * cW) • ![1, 1, 1] := by
            have : lift1 P d = (z3⁻¹ * cW) • (T *ᵥ ![1, 1, 1]) := by
              have : z3 • lift1 P d = cW • (T *ᵥ ![1, 1, 1]) := hWd2.symm.trans hWd
              calc lift1 P d = z3⁻¹ • (z3 • lift1 P d) := by rw [smul_smul, inv_mul_cancel₀ hz3, one_smul]
                _ = _ := by rw [this, smul_smul]
            rw [this, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hF.1), Matrix.one_mulVec]
          have hnz : z3⁻¹ * cW ≠ 0 := mul_ne_zero (inv_ne_zero hz3) hcW
          simp [hQaff, h1, hnz]
        exact (chart_pinned_valid_iff had hF hQaff haff hQa hQd).2 heval
    · exact chartEqWithExpr_zero_of_noFrame hf

end System2730

section Lemma41

/-- Express collinearity `det3 (lift1 P a) (lift1 P b) (lift1 P x) = 0` parametrically when `P a ≠ P b`. -/
private theorem collinear_param {a b x : ℝ × ℝ} (hab : a ≠ b)
    (hdet : det3 ![a.1, a.2, 1] ![b.1, b.2, 1] ![x.1, x.2, 1] = 0) :
    ∃ t : ℝ, x.1 = a.1 + t * (b.1 - a.1) ∧ x.2 = a.2 + t * (b.2 - a.2) := by
  have hd : (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1) = 0 := by
    have hdet' : (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1) =
        det3 ![a.1, a.2, 1] ![b.1, b.2, 1] ![x.1, x.2, 1] := by
      simp [det3, Matrix.det_fin_three]; ring
    linarith
  by_cases hx : b.1 - a.1 = 0
  · have hy : b.2 - a.2 ≠ 0 := fun hy' => hab (Prod.ext (by linarith) (by linarith))
    have hx0 : x.1 - a.1 = 0 := by
      have hzero : (b.2 - a.2) * (x.1 - a.1) = 0 := by rw [hx] at hd; linarith
      exact (mul_eq_zero.1 hzero).resolve_left hy
    refine ⟨(x.2 - a.2) / (b.2 - a.2), ?_, ?_⟩
    · rw [hx, mul_zero, add_zero]; linarith
    · rw [div_mul_cancel₀ _ hy]; ring
  · refine ⟨(x.1 - a.1) / (b.1 - a.1), ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hx]; ring
    · field_simp [hx]; linarith

/-- Key 4-point lemma (Preprint 1, Lemma 4.1, paragraph 1): two points strictly on two distinct
    sidelines of a noncollinear triple `(a, b, c)`, together with `{b, c}`, form a projective frame. -/
private theorem frame_from_two_strict_sides {P : Placement ℝ} {a b c p q : V}
    (habc : det3 (lift1 P a) (lift1 P b) (lift1 P c) ≠ 0)
    (hp_line : det3 (lift1 P a) (lift1 P c) (lift1 P p) = 0) (hpa : P p ≠ P a) (hpc : P p ≠ P c)
    (hq_line : det3 (lift1 P a) (lift1 P b) (lift1 P q) = 0) (hqa : P q ≠ P a) (hqb : P q ≠ P b) :
    IsProjFrame (lift1 P b) (lift1 P c) (lift1 P p) (lift1 P q) := by
  have hac : P a ≠ P c := fun h => habc (by simp [det3, lift1, h, Matrix.det_fin_three])
  have hab : P a ≠ P b := fun h => habc (by simp [det3, lift1, h, Matrix.det_fin_three])
  obtain ⟨s, hs1, hs2⟩ := collinear_param hac hp_line
  obtain ⟨t, ht1, ht2⟩ := collinear_param hab hq_line
  have hs0 : s ≠ 0 := fun h0 => hpa (Prod.ext (by rw [h0, zero_mul, add_zero] at hs1; exact hs1)
    (by rw [h0, zero_mul, add_zero] at hs2; exact hs2))
  have hs1' : 1 - s ≠ 0 := fun h1 => by
    have hs : s = 1 := by linarith
    exact hpc (Prod.ext (by rw [hs, one_mul] at hs1; linarith)
      (by rw [hs, one_mul] at hs2; linarith))
  have ht0 : t ≠ 0 := fun h0 => hqa (Prod.ext (by rw [h0, zero_mul, add_zero] at ht1; exact ht1)
    (by rw [h0, zero_mul, add_zero] at ht2; exact ht2))
  have ht1' : 1 - t ≠ 0 := fun h1 => by
    have ht : t = 1 := by linarith
    exact hqb (Prod.ext (by rw [ht, one_mul] at ht1; linarith)
      (by rw [ht, one_mul] at ht2; linarith))
  have h1 : det3 (lift1 P b) (lift1 P c) (lift1 P p) =
      (1 - s) * det3 (lift1 P a) (lift1 P b) (lift1 P c) := by
    simp [det3, lift1, Matrix.det_fin_three, hs1, hs2]; ring
  have h2 : det3 (lift1 P b) (lift1 P c) (lift1 P q) =
      (1 - t) * det3 (lift1 P a) (lift1 P b) (lift1 P c) := by
    simp [det3, lift1, Matrix.det_fin_three, ht1, ht2]; ring
  have h3 : det3 (lift1 P b) (lift1 P p) (lift1 P q) =
      s * (1 - t) * det3 (lift1 P a) (lift1 P b) (lift1 P c) := by
    simp [det3, lift1, Matrix.det_fin_three, hs1, hs2, ht1, ht2]; ring
  have h4 : det3 (lift1 P c) (lift1 P p) (lift1 P q) =
      ((1 - s) * t) * det3 (lift1 P a) (lift1 P b) (lift1 P c) := by
    simp [det3, lift1, Matrix.det_fin_three, hs1, hs2, ht1, ht2]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; exact mul_ne_zero hs1' habc
  · rw [h2]; exact mul_ne_zero ht1' habc
  · rw [h3]; exact mul_ne_zero (mul_ne_zero hs0 ht1') habc
  · rw [h4]; exact mul_ne_zero (mul_ne_zero hs1' ht0) habc

/-- Every frameless placement `P : Placement ℝ` is either collinear or has a unique off-line
    location `q` with all remaining labels on one line `a x + b y + c = 0`. -/
private theorem frameless_structure (P : Placement ℝ)
    (hnf : ¬ ∃ a b c d : V, IsProjFrame (lift1 P a) (lift1 P b) (lift1 P c) (lift1 P d)) :
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ v : V, a * (P v).1 + b * (P v).2 + c = 0) ∨
    (∃ q : ℝ × ℝ, ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * q.1 + b * q.2 + c ≠ 0 ∧
      (∃ v0 : V, P v0 = q) ∧ ∀ v : V, P v = q ∨ a * (P v).1 + b * (P v).2 + c = 0) := by
  by_cases hcoll3 : ∀ i j k : V, det3 (lift1 P i) (lift1 P j) (lift1 P k) = 0
  · left
    by_cases hall : ∀ v : V, P v = P 0
    · refine ⟨1, 0, -(P 0).1, Or.inl one_ne_zero, fun v => ?_⟩
      rw [hall v]; ring
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      let a := (P 0).2 - (P j).2
      let b := (P j).1 - (P 0).1
      let c := (P 0).1 * (P j).2 - (P 0).2 * (P j).1
      have hab : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h
        push Not at h
        apply hj
        exact Prod.ext (by linarith [h.2]) (by linarith [h.1])
      refine ⟨a, b, c, hab, fun v => ?_⟩
      have hdet := hcoll3 0 j v
      simp [det3, lift1, Matrix.det_fin_three] at hdet
      dsimp [a, b, c]; linarith
  · right
    push Not at hcoll3
    obtain ⟨i, j, k, hijk⟩ := hcoll3
    have line_of : ∀ u v : V, P u ≠ P v →
        ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
          ∀ w : V, a * (P w).1 + b * (P w).2 + c = det3 (lift1 P u) (lift1 P v) (lift1 P w) := by
      intro u v huv
      let a := (P u).2 - (P v).2
      let b := (P v).1 - (P u).1
      let c := (P u).1 * (P v).2 - (P u).2 * (P v).1
      have hab : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h; push Not at h; exact huv (Prod.ext (by linarith [h.2]) (by linarith [h.1]))
      exact ⟨a, b, c, hab, fun w => by simp [a, b, c, det3, lift1, Matrix.det_fin_three]; ring⟩
    have hij_ne : P i ≠ P j := fun h => hijk (by simp [det3, lift1, h, Matrix.det_fin_three])
    have hik_ne : P i ≠ P k := fun h => hijk (by simp [det3, lift1, h, Matrix.det_fin_three])
    have hjk_ne : P j ≠ P k := fun h => hijk (by simp [det3, lift1, h, Matrix.det_fin_three])
    have hk_off : det3 (lift1 P i) (lift1 P j) (lift1 P k) ≠ 0 := hijk
    have hj_off : det3 (lift1 P i) (lift1 P k) (lift1 P j) ≠ 0 := by
      intro h; apply hijk; simp [det3, lift1, Matrix.det_fin_three] at h ⊢; linarith
    have hi_off : det3 (lift1 P j) (lift1 P k) (lift1 P i) ≠ 0 := by
      intro h; apply hijk; simp [det3, lift1, Matrix.det_fin_three] at h ⊢; linarith
    by_cases h1 : ∀ v : V, P v = P k ∨ det3 (lift1 P i) (lift1 P j) (lift1 P v) = 0
    · obtain ⟨a, b, c, hab, heq⟩ := line_of i j hij_ne
      exact ⟨P k, a, b, c, hab, heq k ▸ hk_off, ⟨k, rfl⟩,
        fun v => (h1 v).imp_right fun hv => (heq v).trans hv⟩
    · by_cases h2 : ∀ v : V, P v = P j ∨ det3 (lift1 P i) (lift1 P k) (lift1 P v) = 0
      · obtain ⟨a, b, c, hab, heq⟩ := line_of i k hik_ne
        exact ⟨P j, a, b, c, hab, heq j ▸ hj_off, ⟨j, rfl⟩,
          fun v => (h2 v).imp_right fun hv => (heq v).trans hv⟩
      · by_cases h3 : ∀ v : V, P v = P i ∨ det3 (lift1 P j) (lift1 P k) (lift1 P v) = 0
        · obtain ⟨a, b, c, hab, heq⟩ := line_of j k hjk_ne
          exact ⟨P i, a, b, c, hab, heq i ▸ hi_off, ⟨i, rfl⟩,
            fun v => (h3 v).imp_right fun hv => (heq v).trans hv⟩
        · push Not at h1 h2 h3
          obtain ⟨u1, hu1k, hu1ij⟩ := h1
          obtain ⟨u2, hu2j, hu2ik⟩ := h2
          obtain ⟨u3, hu3i, hu3jk⟩ := h3
          have hu1_sides : (det3 (lift1 P i) (lift1 P k) (lift1 P u1) = 0 ∧ P u1 ≠ P i ∧ P u1 ≠ P k) ∨
              (det3 (lift1 P j) (lift1 P k) (lift1 P u1) = 0 ∧ P u1 ≠ P j ∧ P u1 ≠ P k) := by
            have hnf1 : ¬ IsProjFrame (lift1 P i) (lift1 P j) (lift1 P k) (lift1 P u1) :=
              fun hf => hnf ⟨i, j, k, u1, hf⟩
            have hi1 : P u1 ≠ P i := fun h => hu1ij (by simp [det3, lift1, h, Matrix.det_fin_three])
            have hj1 : P u1 ≠ P j := fun h => hu1ij (by simp [det3, lift1, h, Matrix.det_fin_three])
            simp only [IsProjFrame, not_and_or, not_not] at hnf1
            rcases hnf1 with h | h | h | h
            · exact absurd h hijk
            · exact absurd h hu1ij
            · exact Or.inl ⟨h, hi1, hu1k⟩
            · exact Or.inr ⟨h, hj1, hu1k⟩
          have hu2_sides : (det3 (lift1 P i) (lift1 P j) (lift1 P u2) = 0 ∧ P u2 ≠ P i ∧ P u2 ≠ P j) ∨
              (det3 (lift1 P j) (lift1 P k) (lift1 P u2) = 0 ∧ P u2 ≠ P j ∧ P u2 ≠ P k) := by
            have hnf2 : ¬ IsProjFrame (lift1 P i) (lift1 P j) (lift1 P k) (lift1 P u2) :=
              fun hf => hnf ⟨i, j, k, u2, hf⟩
            have hi2 : P u2 ≠ P i := fun h => hu2ik (by simp [det3, lift1, h, Matrix.det_fin_three])
            have hk2 : P u2 ≠ P k := fun h => hu2ik (by simp [det3, lift1, h, Matrix.det_fin_three])
            simp only [IsProjFrame, not_and_or, not_not] at hnf2
            rcases hnf2 with h | h | h | h
            · exact absurd h hijk
            · exact Or.inl ⟨h, hi2, hu2j⟩
            · exact absurd h hu2ik
            · exact Or.inr ⟨h, hu2j, hk2⟩
          have hu3_sides : (det3 (lift1 P i) (lift1 P j) (lift1 P u3) = 0 ∧ P u3 ≠ P i ∧ P u3 ≠ P j) ∨
              (det3 (lift1 P i) (lift1 P k) (lift1 P u3) = 0 ∧ P u3 ≠ P i ∧ P u3 ≠ P k) := by
            have hnf3 : ¬ IsProjFrame (lift1 P i) (lift1 P j) (lift1 P k) (lift1 P u3) :=
              fun hf => hnf ⟨i, j, k, u3, hf⟩
            have hj3 : P u3 ≠ P j := fun h => hu3jk (by simp [det3, lift1, h, Matrix.det_fin_three])
            have hk3 : P u3 ≠ P k := fun h => hu3jk (by simp [det3, lift1, h, Matrix.det_fin_three])
            simp only [IsProjFrame, not_and_or, not_not] at hnf3
            rcases hnf3 with h | h | h | h
            · exact absurd h hijk
            · exact Or.inl ⟨h, hu3i, hj3⟩
            · exact Or.inr ⟨h, hu3i, hk3⟩
            · exact absurd h hu3jk
          exfalso
          rcases hu1_sides with ⟨h1ik, h1i, h1k⟩ | ⟨h1jk, h1j, h1k⟩
          · rcases hu2_sides with ⟨h2ij, h2i, h2j⟩ | ⟨h2jk, h2j, h2k⟩
            · exact hnf ⟨j, k, u1, u2, frame_from_two_strict_sides hijk h1ik h1i h1k h2ij h2i h2j⟩
            · have h_ikj : det3 (lift1 P k) (lift1 P i) (lift1 P j) ≠ 0 := by
                intro h; apply hijk; simp [det3, lift1, Matrix.det_fin_three] at h ⊢; linarith
              have h_kju : det3 (lift1 P k) (lift1 P j) (lift1 P u2) = 0 := by
                simp [det3, lift1, Matrix.det_fin_three] at h2jk ⊢; linarith
              have h_kiu : det3 (lift1 P k) (lift1 P i) (lift1 P u1) = 0 := by
                simp [det3, lift1, Matrix.det_fin_three] at h1ik ⊢; linarith
              exact hnf ⟨i, j, u2, u1, frame_from_two_strict_sides h_ikj h_kju h2k h2j h_kiu h1k h1i⟩
          · rcases hu3_sides with ⟨h3ij, h3i, h3j⟩ | ⟨h3ik, h3i, h3k⟩
            · have h_jik : det3 (lift1 P j) (lift1 P i) (lift1 P k) ≠ 0 := by
                intro h; apply hijk; simp [det3, lift1, Matrix.det_fin_three] at h ⊢; linarith
              have h_jiu : det3 (lift1 P j) (lift1 P i) (lift1 P u3) = 0 := by
                simp [det3, lift1, Matrix.det_fin_three] at h3ij ⊢; linarith
              exact hnf ⟨i, k, u1, u3, frame_from_two_strict_sides h_jik h1jk h1j h1k h_jiu h3j h3i⟩
            · have h_kij : det3 (lift1 P k) (lift1 P i) (lift1 P j) ≠ 0 := by
                intro h; apply hijk; simp [det3, lift1, Matrix.det_fin_three] at h ⊢; linarith
              have h_kju : det3 (lift1 P k) (lift1 P j) (lift1 P u1) = 0 := by
                simp [det3, lift1, Matrix.det_fin_three] at h1jk ⊢; linarith
              have h_kiu : det3 (lift1 P k) (lift1 P i) (lift1 P u3) = 0 := by
                simp [det3, lift1, Matrix.det_fin_three] at h3ik ⊢; linarith
              exact hnf ⟨i, j, u1, u3, frame_from_two_strict_sides h_kij h_kju h1k h1j h_kiu h3k h3i⟩

/-- Auxiliary: if `rank (rigidityMatrix P) < 17`, then there exists a nonzero stress `s ∈ StressSpace P`. -/
theorem exists_stress_of_rank_lt {K : Type*} [Field K] (P : Placement K)
    (hrk : (rigidityMatrix P).rank < 17) : ∃ s : E → K, s ≠ 0 ∧ s ∈ StressSpaceK P := by
  have htr : (rigidityMatrix P)ᵀ.rank < 17 := by simpa [Matrix.rank_transpose] using hrk
  have htr' : Module.finrank K (LinearMap.range (Matrix.mulVecLin (rigidityMatrix P)ᵀ)) < 17 := htr
  have hdim := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (rigidityMatrix P)ᵀ)
  have hfin : Module.finrank K (E → K) = 17 := Module.finrank_fin_fun K
  have hker : 0 < Module.finrank K (LinearMap.ker (Matrix.mulVecLin (rigidityMatrix P)ᵀ)) := by omega
  have hker_ne : LinearMap.ker (Matrix.mulVecLin (rigidityMatrix P)ᵀ) ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hker; exact Nat.not_lt_zero 0 hker
  obtain ⟨s, hs, hsne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨s, hsne, ?_⟩
  simpa [StressSpaceK, LinearMap.mem_ker, Matrix.mulVecLin_apply] using hs

/-- Auxiliary: span of a subset of vectors bounded by `card` of an explicit generating `Finset`. -/
private theorem finrank_span_le_card_gens {K V' : Type*} [Field K] [AddCommGroup V'] [Module K V']
    {S : Set V'} {G : Finset V'} (hG : S ⊆ (Submodule.span K (G : Set V') : Set V')) :
    Module.finrank K (Submodule.span K S) ≤ G.card := by
  refine le_trans (Submodule.finrank_mono (Submodule.span_le.2 hG)) ?_
  exact le_trans (finrank_span_le_card (R := K) (G : Set V')) (by simp)

/-- Helper: vertex-vector `u(v) = (x, y)` placed into `Fin 20 → ℝ`. -/
private def vVec (v : V) (w : ℝ × ℝ) : Fin 20 → ℝ := fun c =>
  if (⟨c.1 / 2, by omega⟩ : V) = v then
    if (⟨c.1 % 2, by omega⟩ : Fin 2) = 0 then w.1 else w.2
  else 0

private theorem vVec_zero (v : V) : vVec v (0, 0) = 0 := by
  ext c; dsimp [vVec]; split_ifs <;> rfl

private theorem row_eq_vVec_diff (P : Placement ℝ) (e : E) :
    (rigidityMatrix P).row e =
      vVec (edgeFn e).1 (P (edgeFn e).1 - P (edgeFn e).2) +
      vVec (edgeFn e).2 (P (edgeFn e).2 - P (edgeFn e).1) := by
  ext c
  let vc : V := ⟨c.1 / 2, by omega⟩
  let cc : Fin 2 := ⟨c.1 % 2, by omega⟩
  have hne : (edgeFn e).1 ≠ (edgeFn e).2 := edge_ne e
  change rigidityEntry P e c = vVec (edgeFn e).1 _ c + vVec (edgeFn e).2 _ c
  dsimp [rigidityEntry, vVec]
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

private theorem vVec_add (v : V) (w1 w2 : ℝ × ℝ) : vVec v (w1 + w2) = vVec v w1 + vVec v w2 := by
  ext c; dsimp [vVec]; split_ifs <;> simp

private theorem vVec_smul (v : V) (t x y : ℝ) :
    vVec v (t * x, t * y) = t • vVec v (x, y) := by
  ext c; dsimp [vVec]; split_ifs <;> simp

private theorem adj_of_edge (e : E) : adj (edgeFn e).1 (edgeFn e).2 = true := by
  revert e; decide

private theorem adj_of_edge_symm (e : E) : adj (edgeFn e).2 (edgeFn e).1 = true := by
  revert e; decide

private theorem edge_of_adj {u v : V} (h : adj u v = true) :
    ∃ e : E, edgeFn e = (u, v) ∨ edgeFn e = (v, u) := by
  simp only [adj, List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨e, h1 | h2⟩
  · exact ⟨e, Or.inl (Prod.ext h1.1 h1.2)⟩
  · exact ⟨e, Or.inr (Prod.ext h2.1 h2.2)⟩

private theorem isIndep_card_le_five (S : Finset V) (hInd : isIndep S) : S.card ≤ 5 := by
  let pair : Fin 5 → Finset V := fun k => {⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩}
  have hadj_pair : ∀ k : Fin 5, adj ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ = true := by
    intro k; fin_cases k <;> decide
  have hle1 : ∀ k : Fin 5, (S ∩ pair k).card ≤ 1 := by
    intro k
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_inter, pair, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
    · rfl
    · exact absurd (hInd _ ha.1 _ hb.1) (by simp [hadj_pair k])
    · exact absurd (hInd _ hb.1 _ ha.1) (by simp [hadj_pair k])
    · rfl
  have hcov : (Finset.univ : Finset V) = (Finset.univ : Finset (Fin 5)).biUnion pair := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    refine ⟨⟨v.1 / 2, by omega⟩, ?_⟩
    dsimp only [pair]; rw [Finset.mem_insert, Finset.mem_singleton]
    rcases Nat.mod_two_eq_zero_or_one v.1 with h0 | h1
    · left; ext; dsimp; omega
    · right; ext; dsimp; omega
  have hS_sub : S = (Finset.univ : Finset (Fin 5)).biUnion (fun k => S ∩ pair k) := by
    conv_lhs => rw [← Finset.inter_univ S, hcov, Finset.inter_biUnion]
  rw [hS_sub]
  refine le_trans Finset.card_biUnion_le ?_
  calc ∑ k : Fin 5, (S ∩ pair k).card ≤ ∑ _k : Fin 5, 1 := Finset.sum_le_sum fun k _ => hle1 k
    _ = 5 := by simp

/-- **Lemma 4.1** (Preprint 1, Section 4.3): Every placement of `G` without a projective frame
    has a nonzero self-stress, equivalently `evalF P = 0`. -/
theorem no_frame_implies_stressed (P : Placement ℝ)
    (hnf : ¬ ∃ a b c d : V, IsProjFrame (lift1 P a) (lift1 P b) (lift1 P c) (lift1 P d)) :
    evalF P = 0 := by
  rw [evalF_eq_zero_iff_exists_stress]
  rcases frameless_structure P hnf with
    ⟨a, b, c, hab, hline⟩ | ⟨q, a, b, c, hab, hq, ⟨v0, hv0⟩, hsplit⟩
  · -- Case 1: All 10 points lie on the line `a x + b y + c = 0`, so `rank R ≤ 9 < 17`.
    refine exists_stress_of_rank_lt P ?_
    -- Show `rank ≤ 9` by bounding `span(range (rigidityMatrix P))` by a 9-element generating set!
    have hperp : ∀ i j : V, a * ((P i).1 - (P j).1) + b * ((P i).2 - (P j).2) = 0 := by
      intro i j; linarith [hline i, hline j]
    have hdir : ∀ i j : V, ∃ t : ℝ, (P i).1 - (P j).1 = t * (-b) ∧ (P i).2 - (P j).2 = t * a := by
      intro i j
      rcases hab with ha | hb
      · refine ⟨((P i).2 - (P j).2) / a, ?_, ?_⟩
        · have : a * ((P i).1 - (P j).1) = -(b * ((P i).2 - (P j).2)) := by linarith [hperp i j]
          field_simp [ha]; linarith
        · rw [div_mul_cancel₀ _ ha]
      · refine ⟨-((P i).1 - (P j).1) / b, ?_, ?_⟩
        · field_simp [hb]
        · have : b * ((P i).2 - (P j).2) = -(a * ((P i).1 - (P j).1)) := by linarith [hperp i j]
          field_simp [hb]; linarith
    let gens : Finset (Fin 20 → ℝ) :=
      ((Finset.univ : Finset V).erase 0).image fun v => vVec v (-b, a) - vVec 0 (-b, a)
    have hgens_card : gens.card ≤ 9 := by
      refine le_trans Finset.card_image_le ?_
      simp [Finset.card_erase_of_mem]
    have hrow_in : ∀ e : E, (rigidityMatrix P).row e ∈ Submodule.span ℝ (gens : Set (Fin 20 → ℝ)) := by
      intro e
      rw [row_eq_vVec_diff P e]
      rcases hdir (edgeFn e).1 (edgeFn e).2 with ⟨t, ht1, ht2⟩
      have h1 : (P (edgeFn e).1 - P (edgeFn e).2) = (t * (-b), t * a) := Prod.ext ht1 ht2
      have h2 : (P (edgeFn e).2 - P (edgeFn e).1) = (-t * (-b), -t * a) := by
        ext <;> [simp; simp] <;> linarith
      rw [h1, h2, vVec_smul, vVec_smul]
      have hdiff : t • vVec (edgeFn e).1 (-b, a) + (-t) • vVec (edgeFn e).2 (-b, a) =
          t • (vVec (edgeFn e).1 (-b, a) - vVec 0 (-b, a)) -
          t • (vVec (edgeFn e).2 (-b, a) - vVec 0 (-b, a)) := by
        rw [neg_smul, smul_sub, smul_sub]; abel
      rw [hdiff]
      have hmem : ∀ v : V, (vVec v (-b, a) - vVec 0 (-b, a)) ∈ Submodule.span ℝ (gens : Set (Fin 20 → ℝ)) := by
        intro v
        by_cases hv : v = 0
        · rw [hv, sub_self]; exact Submodule.zero_mem _
        · exact Submodule.subset_span (Finset.mem_image.2 ⟨v, Finset.mem_erase.2 ⟨hv, Finset.mem_univ _⟩, rfl⟩)
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hmem _)) (Submodule.smul_mem _ _ (hmem _))
    have hsub : Set.range (rigidityMatrix P).row ⊆ (Submodule.span ℝ (gens : Set (Fin 20 → ℝ)) : Set (Fin 20 → ℝ)) := by
      rintro _ ⟨e, rfl⟩; exact hrow_in e
    have hle := finrank_span_le_card_gens hsub
    rw [Matrix.rank_eq_finrank_span_row]
    omega
  · -- Case 2: Unique off-line location `q`, `S := {v | P v = q}`, `L := {v | v ∉ S}`.
    let S : Finset V := Finset.univ.filter fun v => P v = q
    let L : Finset V := Finset.univ \ S
    have hL_on_line : ∀ v ∈ L, a * (P v).1 + b * (P v).2 + c = 0 := by
      intro v hv
      simp only [L, Finset.mem_sdiff, Finset.mem_univ, S, Finset.mem_filter, true_and] at hv
      exact (hsplit v).resolve_left hv
    -- If `S` is not independent, a bar within `S` has both endpoints at `q` and gives a nonzero stress!
    by_cases hS_ind : isIndep S
    swap
    · simp only [isIndep, not_forall] at hS_ind
      rcases hS_ind with ⟨u, hu, v, hv, huv⟩
      have huvt : adj u v = true := by cases h : adj u v <;> simp_all
      obtain ⟨e, he | he⟩ := edge_of_adj huvt
      · have he' : edgeOf e = (u, v) := he
        have h1 : P (edgeOf e).1 = q := by
          rw [(Prod.ext_iff.1 he').1]; exact (Finset.mem_filter.1 hu).2
        have h2 : P (edgeOf e).2 = q := by
          rw [(Prod.ext_iff.1 he').2]; exact (Finset.mem_filter.1 hv).2
        refine ⟨Pi.single e 1, ?_, ?_⟩
        · intro h0; have := congrFun h0 e; simp at this
        · rw [mem_stressSpaceK_iff]; intro w
          constructor <;>
          · rw [Finset.sum_eq_single e]
            · simp only [Pi.single_eq_same, one_mul]
              split_ifs with h1w h2w
              · simp [← h1w, h1, h2]
              · simp [← h2w, h1, h2]
              · rfl
            · intro e' _ he1; simp [Pi.single_eq_of_ne he1]
            · intro h; exact absurd (Finset.mem_univ _) h
      · have he' : edgeOf e = (v, u) := he
        have h1 : P (edgeOf e).1 = q := by
          rw [(Prod.ext_iff.1 he').1]; exact (Finset.mem_filter.1 hv).2
        have h2 : P (edgeOf e).2 = q := by
          rw [(Prod.ext_iff.1 he').2]; exact (Finset.mem_filter.1 hu).2
        refine ⟨Pi.single e 1, ?_, ?_⟩
        · intro h0; have := congrFun h0 e; simp at this
        · rw [mem_stressSpaceK_iff]; intro w
          constructor <;>
          · rw [Finset.sum_eq_single e]
            · simp only [Pi.single_eq_same, one_mul]
              split_ifs with h1w h2w
              · simp [← h1w, h1, h2]
              · simp [← h2w, h1, h2]
              · rfl
            · intro e' _ he1; simp [Pi.single_eq_of_ne he1]
            · intro h; exact absurd (Finset.mem_univ _) h
    have hS_ne : S.Nonempty := ⟨v0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv0⟩⟩
    -- Split edges into internal `E_L` (`∉` crossing) and crossing `E_X`.
    let E_X : Finset E := Finset.univ.filter fun e => (edgeFn e).1 ∈ S ∨ (edgeFn e).2 ∈ S
    let E_L : Finset E := Finset.univ \ E_X
    have hE_union : E_L ∪ E_X = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ E_X)
    have hEX_card : E_X.card = crossingCount S := by
      dsimp [crossingCount, E_X]; congr 1
    have hEL_EX_sum : E_L.card + E_X.card = 17 := by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E_X)
      simpa [E_L, Fintype.card_fin] using hc
    -- Rank bound 1: `finrank span(E_L) ≤ |L| - 1` (or `|L| - 2` if `∃ v0 ∈ L` isolated in `E_L`).
    have hperpL : ∀ u ∈ L, ∀ v ∈ L, a * ((P u).1 - (P v).1) + b * ((P u).2 - (P v).2) = 0 := by
      intro u hu v hv; linarith [hL_on_line u hu, hL_on_line v hv]
    have hdirL : ∀ u ∈ L, ∀ v ∈ L, ∃ t : ℝ, (P u).1 - (P v).1 = t * (-b) ∧ (P u).2 - (P v).2 = t * a := by
      intro u hu v hv
      rcases hab with ha | hb
      · refine ⟨((P u).2 - (P v).2) / a, ?_, ?_⟩
        · have : a * ((P u).1 - (P v).1) = -(b * ((P u).2 - (P v).2)) := by linarith [hperpL u hu v hv]
          field_simp [ha]; linarith
        · rw [div_mul_cancel₀ _ ha]
      · refine ⟨-((P u).1 - (P v).1) / b, ?_, ?_⟩
        · rw [neg_div, neg_mul_neg, div_mul_cancel₀ _ hb]
        · have : b * ((P u).2 - (P v).2) = -(a * ((P u).1 - (P v).1)) := by linarith [hperpL u hu v hv]
          field_simp [hb]; linarith
    have hL_card : L.card + S.card = 10 := by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      simpa [L, Fintype.card_fin] using hc
    have hS_le_5 : S.card ≤ 5 := isIndep_card_le_five S hS_ind
    have rank_EL_le : ∀ (excl : Finset V),
        (∀ v ∈ excl, v ∈ L ∧ ∀ e ∈ E_L, (edgeFn e).1 ≠ v ∧ (edgeFn e).2 ≠ v) →
        L.card - excl.card ≥ 1 →
        Module.finrank ℝ (Submodule.span ℝ ((rigidityMatrix P).row '' (E_L : Set E))) ≤ L.card - excl.card - 1 := by
      intro excl hexcl hrem
      let Lrem := L \ excl
      have hLrem_ne : Lrem.Nonempty := by
        rw [← Finset.card_pos]
        have hsub : excl ⊆ L := fun v hv => (hexcl v hv).1
        have hc := Finset.card_sdiff_add_card_eq_card hsub
        change Lrem.card + excl.card = L.card at hc
        omega
      obtain ⟨v0, hv0⟩ := hLrem_ne
      let gensL : Finset (Fin 20 → ℝ) := (Lrem.erase v0).image fun v => vVec v (-b, a) - vVec v0 (-b, a)
      have hgensL_card : gensL.card ≤ L.card - excl.card - 1 := by
        refine le_trans Finset.card_image_le ?_
        have hsub : excl ⊆ L := fun v hv => (hexcl v hv).1
        have hc := Finset.card_sdiff_add_card_eq_card hsub
        change Lrem.card + excl.card = L.card at hc
        rw [Finset.card_erase_of_mem hv0]
        omega
      refine le_trans (finrank_span_le_card_gens ?_) hgensL_card
      rintro _ ⟨e, he, rfl⟩
      rw [row_eq_vVec_diff P e]
      have heX : e ∉ E_X := (Finset.mem_sdiff.1 he).2
      simp only [E_X, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at heX
      have h1L : (edgeFn e).1 ∈ L := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, heX.1⟩
      have h2L : (edgeFn e).2 ∈ L := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, heX.2⟩
      have h1_excl : (edgeFn e).1 ∉ excl := fun hx => ((hexcl _ hx).2 e he).1 rfl
      have h2_excl : (edgeFn e).2 ∉ excl := fun hx => ((hexcl _ hx).2 e he).2 rfl
      have h1_rem : (edgeFn e).1 ∈ Lrem := Finset.mem_sdiff.2 ⟨h1L, h1_excl⟩
      have h2_rem : (edgeFn e).2 ∈ Lrem := Finset.mem_sdiff.2 ⟨h2L, h2_excl⟩
      rcases hdirL _ h1L _ h2L with ⟨t, ht1, ht2⟩
      have h1 : (P (edgeFn e).1 - P (edgeFn e).2) = (t * (-b), t * a) := Prod.ext ht1 ht2
      have h2 : (P (edgeFn e).2 - P (edgeFn e).1) = (-t * (-b), -t * a) := by
        ext <;> [simp; simp] <;> linarith
      rw [h1, h2, vVec_smul, vVec_smul]
      have hdiff : t • vVec (edgeFn e).1 (-b, a) + (-t) • vVec (edgeFn e).2 (-b, a) =
          t • (vVec (edgeFn e).1 (-b, a) - vVec v0 (-b, a)) -
          t • (vVec (edgeFn e).2 (-b, a) - vVec v0 (-b, a)) := by
        rw [neg_smul, smul_sub, smul_sub]; abel
      rw [hdiff]
      have hmem : ∀ v ∈ Lrem, (vVec v (-b, a) - vVec v0 (-b, a)) ∈ Submodule.span ℝ (gensL : Set (Fin 20 → ℝ)) := by
        intro v hv
        by_cases hvv : v = v0
        · rw [hvv, sub_self]; exact Submodule.zero_mem _
        · exact Submodule.subset_span (Finset.mem_image.2 ⟨v, Finset.mem_erase.2 ⟨hvv, hv⟩, rfl⟩)
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hmem _ h1_rem))
        (Submodule.smul_mem _ _ (hmem _ h2_rem))
    -- Rank bound 2: `finrank span(E_X) ≤ (incidentInL S).card + 2 * S.card - 2`.
    have rank_EX_le : Module.finrank ℝ (Submodule.span ℝ ((rigidityMatrix P).row '' (E_X : Set E))) ≤
        (incidentInL S).card + 2 * S.card - 2 := by
      obtain ⟨s0, hs0⟩ := hS_ne
      let genL : Finset (Fin 20 → ℝ) := (incidentInL S).image fun w =>
        vVec s0 (q - P w) + vVec w (P w - q)
      let genS0 : Finset (Fin 20 → ℝ) := (S.erase s0).image fun s =>
        vVec s (1, 0) + vVec s0 (-1, 0)
      let genS1 : Finset (Fin 20 → ℝ) := (S.erase s0).image fun s =>
        vVec s (0, 1) + vVec s0 (0, -1)
      let gensX := genL ∪ (genS0 ∪ genS1)
      have hgensX_card : gensX.card ≤ (incidentInL S).card + 2 * S.card - 2 := by
        have h1 : genL.card ≤ (incidentInL S).card := Finset.card_image_le
        have h2 : genS0.card ≤ S.card - 1 := by
          refine le_trans Finset.card_image_le ?_; rw [Finset.card_erase_of_mem hs0]
        have h3 : genS1.card ≤ S.card - 1 := by
          refine le_trans Finset.card_image_le ?_; rw [Finset.card_erase_of_mem hs0]
        have hu1 := Finset.card_union_le genL (genS0 ∪ genS1)
        have hu2 := Finset.card_union_le genS0 genS1
        have hSk : 1 ≤ S.card := Finset.Nonempty.card_pos ⟨s0, hs0⟩
        dsimp only [gensX]
        omega
      refine le_trans (finrank_span_le_card_gens ?_) hgensX_card
      rintro _ ⟨e, he, rfl⟩
      rw [row_eq_vVec_diff P e]
      have heX := (Finset.mem_filter.1 he).2
      have h_decomp : ∀ s ∈ S, ∀ w : V, w ∉ S →
          ((edgeFn e).1 = s ∧ (edgeFn e).2 = w ∨ (edgeFn e).1 = w ∧ (edgeFn e).2 = s) →
          w ∈ incidentInL S →
          vVec (edgeFn e).1 (P (edgeFn e).1 - P (edgeFn e).2) +
            vVec (edgeFn e).2 (P (edgeFn e).2 - P (edgeFn e).1) ∈
            Submodule.span ℝ (gensX : Set (Fin 20 → ℝ)) := by
        intro s hs w _ hw_eq hw_inc
        have hPs : P s = q := (Finset.mem_filter.1 hs).2
        have hbase : vVec s (q - P w) + vVec w (P w - q) =
            (vVec s0 (q - P w) + vVec w (P w - q)) +
            ((q.1 - (P w).1) • (vVec s (1, 0) + vVec s0 (-1, 0)) +
             (q.2 - (P w).2) • (vVec s (0, 1) + vVec s0 (0, -1))) := by
          ext c; dsimp [vVec]; split_ifs <;> simp
        have hmem_comb : vVec s (q - P w) + vVec w (P w - q) ∈ Submodule.span ℝ (gensX : Set (Fin 20 → ℝ)) := by
          rw [hbase]
          refine Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ ?_)
          · exact Submodule.subset_span (Finset.mem_union_left _ (Finset.mem_image.2 ⟨w, hw_inc, rfl⟩))
          · by_cases hss0 : s = s0
            · rw [hss0]
              have h0 : vVec s0 (1, 0) + vVec s0 (-1, 0) = 0 := by
                rw [← vVec_add]; simp [vVec_zero]
              rw [h0, smul_zero]; exact Submodule.zero_mem _
            · refine Submodule.smul_mem _ _ (Submodule.subset_span
                (Finset.mem_union_right _ (Finset.mem_union_left _
                  (Finset.mem_image.2 ⟨s, Finset.mem_erase.2 ⟨hss0, hs⟩, rfl⟩))))
          · by_cases hss0 : s = s0
            · rw [hss0]
              have h0 : vVec s0 (0, 1) + vVec s0 (0, -1) = 0 := by
                rw [← vVec_add]; simp [vVec_zero]
              rw [h0, smul_zero]; exact Submodule.zero_mem _
            · refine Submodule.smul_mem _ _ (Submodule.subset_span
                (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_image.2 ⟨s, Finset.mem_erase.2 ⟨hss0, hs⟩, rfl⟩))))
        rcases hw_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simpa [h1, h2, hPs] using hmem_comb
        · simpa [h1, h2, hPs, add_comm] using hmem_comb
      rcases heX with h1S | h2S
      · have h2not : (edgeFn e).2 ∉ S := fun h2S => by
          have := hS_ind _ h1S _ h2S
          rw [adj_of_edge e] at this
          exact Bool.noConfusion this
        have h2inc : (edgeFn e).2 ∈ incidentInL S := by
          simp only [incidentInL, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact ⟨h2not, (edgeFn e).1, h1S, adj_of_edge_symm e⟩
        exact h_decomp _ h1S _ h2not (Or.inl ⟨rfl, rfl⟩) h2inc
      · have h1not : (edgeFn e).1 ∉ S := fun h1S => by
          have := hS_ind _ h1S _ h2S
          rw [adj_of_edge e] at this
          exact Bool.noConfusion this
        have h1inc : (edgeFn e).1 ∈ incidentInL S := by
          simp only [incidentInL, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact ⟨h1not, (edgeFn e).2, h2S, adj_of_edge e⟩
        exact h_decomp _ h2S _ h1not (Or.inr ⟨rfl, rfl⟩) h1inc
    -- Combine the row-rank bounds with `Graph.lemma4_1_combinatorial`!
    refine exists_stress_of_rank_lt P ?_
    rw [Matrix.rank_eq_finrank_span_row]
    have hspan_eq : Submodule.span ℝ (Set.range (rigidityMatrix P).row) =
        Submodule.span ℝ ((rigidityMatrix P).row '' (E_L : Set E)) ⊔
        Submodule.span ℝ ((rigidityMatrix P).row '' (E_X : Set E)) := by
      have hrange : Set.range (rigidityMatrix P).row = (rigidityMatrix P).row '' Set.univ := by
        ext x; simp
      rw [← Submodule.span_union, ← Set.image_union, ← Finset.coe_union, hE_union, Finset.coe_univ,
        hrange]
    rw [hspan_eq]
    have hsup : Module.finrank ℝ ↥(Submodule.span ℝ ((rigidityMatrix P).row '' (E_L : Set E)) ⊔
        Submodule.span ℝ ((rigidityMatrix P).row '' (E_X : Set E))) ≤
        Module.finrank ℝ (Submodule.span ℝ ((rigidityMatrix P).row '' (E_L : Set E))) +
        Module.finrank ℝ (Submodule.span ℝ ((rigidityMatrix P).row '' (E_X : Set E))) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span ℝ ((rigidityMatrix P).row '' (E_L : Set E)))
        (Submodule.span ℝ ((rigidityMatrix P).row '' (E_X : Set E)))
      omega
    have hEL_le : Module.finrank ℝ (Submodule.span ℝ ((rigidityMatrix P).row '' (E_L : Set E))) ≤ E_L.card := by
      refine le_trans (finrank_span_le_card_gens (G := E_L.image (rigidityMatrix P).row) ?_) Finset.card_image_le
      rintro _ ⟨e, he, rfl⟩
      exact Submodule.subset_span (Finset.mem_image.2 ⟨e, he, rfl⟩)
    have hEX_le : Module.finrank ℝ (Submodule.span ℝ ((rigidityMatrix P).row '' (E_X : Set E))) ≤ E_X.card := by
      refine le_trans (finrank_span_le_card_gens (G := E_X.image (rigidityMatrix P).row) ?_) Finset.card_image_le
      rintro _ ⟨e, he, rfl⟩
      exact Submodule.subset_span (Finset.mem_image.2 ⟨e, he, rfl⟩)
    obtain ⟨hmX, _hbk, hEq⟩ := lemma4_1_combinatorial S hS_ind hS_ne
    rw [← hEX_card] at hmX hEq
    have hinc_le : (incidentInL S).card ≤ L.card := by
      refine Finset.card_le_card fun w hw => ?_
      exact (Finset.mem_filter.1 hw).1
    rcases lt_trichotomy E_X.card (8 + S.card) with hlt | heq | hgt
    · -- `E_X.card < 8 + S.card`: combine `rank(E_L) ≤ L.card - 1` and `rank(E_X) ≤ E_X.card`.
      have hL1 := rank_EL_le ∅ (fun _ h => absurd h (Finset.notMem_empty _))
        (by simp only [Finset.card_empty, Nat.sub_zero]; omega)
      simp only [Finset.card_empty, Nat.sub_zero] at hL1
      omega
    · -- `E_X.card = 8 + S.card`: apply the tight combinatorial classification from `Graph`.
      rcases hEq heq with ⟨h4, _h0, hinc5⟩ | ⟨h3, _h2, hS138 | hS579⟩
      · have hL1 := rank_EL_le ∅ (fun _ h => absurd h (Finset.notMem_empty _))
          (by simp only [Finset.card_empty, Nat.sub_zero]; omega)
        simp only [Finset.card_empty, Nat.sub_zero] at hL1
        have hinc_lt : (incidentInL S).card < L.card := by simpa [L] using hinc5
        omega
      · have h9L : (9 : V) ∈ L := by
          rw [Finset.mem_sdiff, hS138]
          exact ⟨Finset.mem_univ _, by decide⟩
        have hL2 := rank_EL_le {9} (fun v hv => by
          rw [Finset.mem_singleton.1 hv]
          refine ⟨h9L, fun e he => ?_⟩
          have heX := (Finset.mem_sdiff.1 he).2
          simp only [E_X, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at heX
          have h1L : (edgeFn e).1 ∈ Finset.univ \ ({1, 3, 8} : Finset V) :=
            hS138 ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ _, heX.1⟩
          have h2L : (edgeFn e).2 ∈ Finset.univ \ ({1, 3, 8} : Finset V) :=
            hS138 ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ _, heX.2⟩
          refine ⟨fun h1 => ?_, fun h2 => ?_⟩
          · have ha := isolated_9_in_L_138 _ h2L
            rw [← h1, adj_of_edge e] at ha; exact Bool.noConfusion ha
          · have ha := isolated_9_in_L_138 _ h1L
            rw [← h2, adj_of_edge_symm e] at ha; exact Bool.noConfusion ha)
          (by simp only [Finset.card_singleton]; omega)
        simp only [Finset.card_singleton] at hL2
        omega
      · have h8L : (8 : V) ∈ L := by
          rw [Finset.mem_sdiff, hS579]
          exact ⟨Finset.mem_univ _, by decide⟩
        have hL2 := rank_EL_le {8} (fun v hv => by
          rw [Finset.mem_singleton.1 hv]
          refine ⟨h8L, fun e he => ?_⟩
          have heX := (Finset.mem_sdiff.1 he).2
          simp only [E_X, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at heX
          have h1L : (edgeFn e).1 ∈ Finset.univ \ ({5, 7, 9} : Finset V) :=
            hS579 ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ _, heX.1⟩
          have h2L : (edgeFn e).2 ∈ Finset.univ \ ({5, 7, 9} : Finset V) :=
            hS579 ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ _, heX.2⟩
          refine ⟨fun h1 => ?_, fun h2 => ?_⟩
          · have ha := isolated_8_in_L_579 _ h2L
            rw [← h1, adj_of_edge e] at ha; exact Bool.noConfusion ha
          · have ha := isolated_8_in_L_579 _ h1L
            rw [← h2, adj_of_edge_symm e] at ha; exact Bool.noConfusion ha)
          (by simp only [Finset.card_singleton]; omega)
        simp only [Finset.card_singleton] at hL2
        omega
    · -- `E_X.card > 8 + S.card`: combine `rank(E_L) ≤ E_L.card` and `rank(E_X) ≤ h0 + 2 * S.card - 2`.
      omega

/-- **Theorem 1.1(1)** (Preprint 1): The self-stress locus `{P | ∃ s ≠ 0, s ∈ StressSpace P}`
    is `{P | evalF P = 0}` and is cut out exactly by the finite system `system2730` of
    2730 strong geometric equations. -/
theorem strongEquations_theorem :
    system2730.length = 2730 ∧
    solutionSet system2730 = {P : Placement ℝ | evalF P = 0} ∧
    {P : Placement ℝ | evalF P = 0} = {P : Placement ℝ | ∃ s : E → ℝ, s ≠ 0 ∧ s ∈ StressSpace P} := by
  refine ⟨system2730_length, ?_, ?_⟩
  · ext P
    by_cases hframe : ∃ a b c d : V, IsProjFrame (lift1 P a) (lift1 P b) (lift1 P c) (lift1 P d)
    · exact system2730_iff_of_has_frame P hframe
    · have hev0 : evalF P = 0 := no_frame_implies_stressed P hframe
      have hsol : P ∈ solutionSet system2730 := by
        intro eq heq
        simp only [system2730, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at heq
        rcases heq with ⟨⟨S, hS⟩, _, k, rfl⟩
        let ext4 := extract4 S hS
        have hnf : ¬ IsProjFrame (lift1 P ext4.1.1) (lift1 P ext4.1.2.1)
            (lift1 P ext4.1.2.2.1) (lift1 P ext4.1.2.2.2) :=
          fun hf => hframe ⟨ext4.1.1, ext4.1.2.1, ext4.1.2.2.1, ext4.1.2.2.2, hf⟩
        exact chartEqWithExpr_zero_of_noFrame hnf
      simp [hev0, hsol]
  · ext P
    exact evalF_eq_zero_iff_exists_stress P

end Lemma41

end Karpenkov.StrongEquations
