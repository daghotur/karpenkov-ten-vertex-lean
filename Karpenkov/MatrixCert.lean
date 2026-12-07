import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Matrix Certificate Kernel

Exact, `native_decide`-free verification of:
1. Determinants of `n × n` integer matrices via `L * A.submatrix σ id = U` (PLU certificates).
2. Determinants of `n × n` matrices over `ZMod 1000003` via unit-lower PLU certificates.
3. Nonvanishing of integer/rational determinants from `ZMod 1000003` certificates.
4. Singularity (`det = 0`) from a zero row or an explicit nonzero right-kernel vector.
-/

namespace Karpenkov.MatrixCert

def q : ℕ := 1000003

theorem q_prime : Nat.Prime q := by norm_num [q]

instance : Fact (Nat.Prime q) := ⟨q_prime⟩

section UnrolledDots

variable {R : Type*} [CommRing R]

def dot3 (u v : Fin 3 → R) : R :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

theorem dot3_eq_sum (u v : Fin 3 → R) : dot3 u v = ∑ i : Fin 3, u i * v i := by
  simp [dot3, Fin.sum_univ_three, add_assoc]

def dotF (n : ℕ) (u v : Fin n → R) : R :=
  (List.finRange n).foldl (fun acc i => acc + u i * v i) 0

private theorem foldl_add_eq_sum {α : Type*} (l : List α) (g : α → R) (init : R) :
    l.foldl (fun a x => a + g x) init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + g x), add_assoc]

theorem dotF_eq_sum (n : ℕ) (u v : Fin n → R) : dotF n u v = ∑ i : Fin n, u i * v i := by
  unfold dotF
  rw [foldl_add_eq_sum, zero_add, ← Fin.sum_univ_def]

def prodF (n : ℕ) (u : Fin n → R) : R :=
  (List.finRange n).foldl (fun acc i => acc * u i) 1

private theorem foldl_mul_eq_prod_ring {α : Type*} (l : List α) (g : α → R) (init : R) :
    l.foldl (fun a x => a * g x) init = init * (l.map g).prod := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih (init * g x), mul_assoc]

theorem prodF_eq_prod (n : ℕ) (u : Fin n → R) : prodF n u = ∏ i : Fin n, u i := by
  unfold prodF
  rw [foldl_mul_eq_prod_ring, one_mul, ← Fin.prod_univ_def]

end UnrolledDots

section PermSwaps

/-- Swap two indices `a % n, b % n` in `Fin n`. -/
def finMod (n : ℕ) [NeZero n] (k : ℕ) : Fin n :=
  ⟨k % n, Nat.mod_lt _ (NeZero.pos n)⟩

def swapPerm (n : ℕ) [NeZero n] (ab : ℕ × ℕ) : Equiv.Perm (Fin n) :=
  Equiv.swap (finMod n ab.1) (finMod n ab.2)

def permOfSwaps (n : ℕ) [NeZero n] (swaps : List (ℕ × ℕ)) : Equiv.Perm (Fin n) :=
  (swaps.map (swapPerm n)).prod

/-- Fast computable application of a list of swaps on `Fin n` (matches `permOfSwaps`). -/
def applySwaps (n : ℕ) [NeZero n] (swaps : List (ℕ × ℕ)) (i : Fin n) : Fin n :=
  match swaps with
  | [] => i
  | (a, b) :: rest =>
    let x := applySwaps n rest i
    let fa := finMod n a
    let fb := finMod n b
    if x == fa then fb else if x == fb then fa else x

theorem applySwaps_eq (n : ℕ) [NeZero n] (swaps : List (ℕ × ℕ)) (i : Fin n) :
    applySwaps n swaps i = permOfSwaps n swaps i := by
  induction swaps generalizing i with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [applySwaps, permOfSwaps, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih]
    dsimp [swapPerm, Equiv.swap_apply_def]
    simp only [beq_iff_eq]

theorem sign_permOfSwaps (n : ℕ) [NeZero n] (swaps : List (ℕ × ℕ))
    (hne : swaps.all (fun ab => finMod n ab.1 != finMod n ab.2) = true) :
    ((Equiv.Perm.sign (permOfSwaps n swaps) : ℤˣ) : ℤ) = (-1 : ℤ) ^ swaps.length := by
  rw [permOfSwaps, Equiv.Perm.sign_prod_list_swap]
  · simp [List.length_map]
  · intro g hg
    rcases List.mem_map.1 hg with ⟨ab, hab, rfl⟩
    rw [List.all_eq_true] at hne
    have h0 := hne ab hab
    simp only [bne_iff_ne] at h0
    exact ⟨finMod n ab.1, finMod n ab.2, h0, rfl⟩

end PermSwaps

section TriangularDet

open Matrix

/-- Determinant of a lower-triangular matrix over a commutative ring. -/
theorem det_lower_triangular {n : ℕ} {R : Type*} [CommRing R] (L : Matrix (Fin n) (Fin n) R)
    (hL : ∀ i j : Fin n, i < j → L i j = 0) :
    L.det = ∏ i : Fin n, L i i :=
  Matrix.det_of_isLowerTriangular L hL

/-- Determinant of an upper-triangular matrix over a commutative ring. -/
theorem det_upper_triangular {n : ℕ} {R : Type*} [CommRing R] (U : Matrix (Fin n) (Fin n) R)
    (hU : ∀ i j : Fin n, j < i → U i j = 0) :
    U.det = ∏ i : Fin n, U i i :=
  Matrix.det_of_isUpperTriangular hU

/-- PLU identity: if `L * A.submatrix σ id = U` with `L` lower-triangular and `U` upper-triangular,
    then `(∏ i, L i i) * Equiv.Perm.sign σ * A.det = ∏ i, U i i`. -/
theorem plu_det_identity {n : ℕ} {R : Type*} [CommRing R]
    (A L U : Matrix (Fin n) (Fin n) R) (σ : Equiv.Perm (Fin n))
    (hL : ∀ i j : Fin n, i < j → L i j = 0)
    (hU : ∀ i j : Fin n, j < i → U i j = 0)
    (hMul : L * A.submatrix σ id = U) :
    (∏ i : Fin n, L i i) * ((Equiv.Perm.sign σ : ℤ) : R) * A.det = ∏ i : Fin n, U i i := by
  have h1 := congr_arg Matrix.det hMul
  rw [Matrix.det_mul, det_lower_triangular L hL, det_upper_triangular U hU] at h1
  have hperm : (A.submatrix σ id).det = ((Equiv.Perm.sign σ : ℤ) : R) * A.det := by
    simpa [Matrix.submatrix_id_id] using Matrix.det_permute σ A
  rw [hperm] at h1
  simpa [mul_assoc] using h1

/-- Exact integer determinant from a PLU certificate, given `prodL ≠ 0` and `prodU = prodL * sign * d`. -/
theorem det_int_of_plu {n : ℕ} (A L U : Matrix (Fin n) (Fin n) ℤ) (σ : Equiv.Perm (Fin n))
    (d : ℤ)
    (hL : ∀ i j : Fin n, i < j → L i j = 0)
    (hU : ∀ i j : Fin n, j < i → U i j = 0)
    (hMul : L * A.submatrix σ id = U)
    (hProdL : (∏ i : Fin n, L i i) ≠ 0)
    (hEq : (∏ i : Fin n, U i i) = (∏ i : Fin n, L i i) * (Equiv.Perm.sign σ : ℤ) * d) :
    A.det = d := by
  have hid := plu_det_identity A L U σ hL hU hMul
  rw [hEq] at hid
  have hsign : ((Equiv.Perm.sign σ : ℤ)) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hcoeff : (∏ i : Fin n, L i i) * (Equiv.Perm.sign σ : ℤ) ≠ 0 := mul_ne_zero hProdL hsign
  exact mul_left_cancel₀ hcoeff hid

/-- `ZMod q` determinant from an integer PLU certificate checked mod `q` (`L` unit lower triangular). -/
theorem det_zmod_of_plu {n : ℕ} (A L U : Matrix (Fin n) (Fin n) ℤ) (σ : Equiv.Perm (Fin n))
    (d : ZMod q)
    (hLdiag : ∀ i : Fin n, L i i = 1)
    (hL : ∀ i j : Fin n, i < j → L i j = 0)
    (hU : ∀ i j : Fin n, j < i → U i j = 0)
    (hMul : ∀ i j : Fin n, (∑ t : Fin n, L i t * A (σ t) j - U i j) % (q : ℤ) = 0)
    (hEq : (∏ i : Fin n, ((U i i : ℤ) : ZMod q)) = ((Equiv.Perm.sign σ : ℤ) : ZMod q) * d) :
    (A.map (Int.cast : ℤ → ZMod q)).det = d := by
  let Aq : Matrix (Fin n) (Fin n) (ZMod q) := A.map Int.cast
  let Lq : Matrix (Fin n) (Fin n) (ZMod q) := L.map Int.cast
  let Uq : Matrix (Fin n) (Fin n) (ZMod q) := U.map Int.cast
  have hLq : ∀ i j : Fin n, i < j → Lq i j = 0 := fun i j hij => by
    simp [Lq, hL i j hij]
  have hUq : ∀ i j : Fin n, j < i → Uq i j = 0 := fun i j hij => by
    simp [Uq, hU i j hij]
  have hMulq : Lq * Aq.submatrix σ id = Uq := by
    ext i j
    simp only [Matrix.mul_apply, Aq, Lq, Uq, Matrix.submatrix_apply, Matrix.map_apply, id_eq]
    have h0 := hMul i j
    have hdvd : ((q : ℕ) : ℤ) ∣ (∑ t : Fin n, L i t * A (σ t) j - U i j) :=
      Int.dvd_of_emod_eq_zero h0
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
    push_cast at hdvd
    exact sub_eq_zero.mp hdvd
  have hid := plu_det_identity Aq Lq Uq σ hLq hUq hMulq
  have hprodL : (∏ i : Fin n, Lq i i) = 1 := by
    simp [Lq, hLdiag]
  have hprodU : (∏ i : Fin n, Uq i i) = ∏ i : Fin n, ((U i i : ℤ) : ZMod q) := rfl
  rw [hprodL, one_mul, hprodU, hEq] at hid
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ZMod q) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  exact mul_left_cancel₀ hsign hid

/-- If `det(A mod q) ≠ 0`, then `det(A : Matrix _ _ ℤ) ≠ 0`. -/
theorem int_det_ne_zero_of_zmod {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : (A.map (Int.cast : ℤ → ZMod q)).det ≠ 0) :
    A.det ≠ 0 := by
  intro h0
  apply h
  have : (A.map (Int.cast : ℤ → ZMod q)).det = ((A.det : ℤ) : ZMod q) := by
    simpa using (RingHom.map_det (Int.castRingHom (ZMod q)) A).symm
  rw [this, h0, Int.cast_zero]

/-- If a rational matrix `Q` satisfies `(D₀ : ℚ) • Q = A.map Int.cast` with `(D₀ : ZMod q) ≠ 0`,
    and `(A.map (Int.cast : ℤ → ZMod q)).det ≠ 0`, then `Q.det ≠ 0`. -/
theorem rat_det_ne_zero_of_zmod {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) (A : Matrix (Fin n) (Fin n) ℤ)
    (D₀ : ℤ) (_hD : (D₀ : ZMod q) ≠ 0) (hQA : (D₀ : ℚ) • Q = A.map Int.cast)
    (hdet : (A.map (Int.cast : ℤ → ZMod q)).det ≠ 0) :
    Q.det ≠ 0 := by
  have hA : A.det ≠ 0 := int_det_ne_zero_of_zmod A hdet
  have h1 : ((D₀ : ℚ) • Q).det = (A.map (Int.cast : ℤ → ℚ)).det := congr_arg Matrix.det hQA
  have hmap : (A.map (Int.cast : ℤ → ℚ)).det = (A.det : ℚ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℚ) A).symm
  rw [Matrix.det_smul, hmap] at h1
  intro hQ
  rw [hQ, mul_zero] at h1
  have : ((A.det : ℤ) : ℚ) = 0 := h1.symm
  exact hA (Int.cast_eq_zero.mp this)

/-- If `A` has a nonzero right-kernel vector over an integral domain, then `A.det = 0`. -/
theorem det_eq_zero_of_mulVec_eq_zero {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (hv : v ≠ 0) (hAv : A.mulVec v = 0) :
    A.det = 0 := by
  by_contra hdet
  have h1 := congr_arg (Matrix.adjugate A).mulVec hAv
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero] at h1
  rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  rcases smul_eq_zero.mp h1 with h | h
  · exact hdet h
  · exact hv h

end TriangularDet

section ArrayCheckers

/-- Lookup entry `(i, j)` in an `Array (Array ℤ)`. -/
def arrMat {n : ℕ} (M : Array (Array ℤ)) (i j : Fin n) : ℤ :=
  (M.getD i.1 #[]).getD j.1 0

/-- Lookup entry `i` in an `Array ℕ` modulo `n` (with `[NeZero n]`). -/
def arrPerm (n : ℕ) [NeZero n] (p : Array ℕ) (i : Fin n) : Fin n :=
  ⟨(p.getD i.1 0) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- Check that `A : Fin n → Fin n → ℤ` matches `A_arr : Array (Array ℤ)`. -/
def checkMatEq (n : ℕ) (A : Fin n → Fin n → ℤ) (A_arr : Array (Array ℤ)) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j => A i j == arrMat A_arr i j

def checkLower (n : ℕ) (L : Array (Array ℤ)) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      if i < j then arrMat L i j == 0 else true

def checkLowerUnit (n : ℕ) (L : Array (Array ℤ)) : Bool :=
  (List.finRange n).all fun i =>
    arrMat L i i == 1 &&
    (List.finRange n).all fun j =>
      if i < j then arrMat L i j == 0 else true

def checkUpper (n : ℕ) (U : Array (Array ℤ)) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      if j < i then arrMat U i j == 0 else true

def checkSwaps (n : ℕ) [NeZero n] (p : Array ℕ) (swaps : List (ℕ × ℕ)) : Bool :=
  swaps.all (fun ab => finMod n ab.1 != finMod n ab.2) &&
  (List.finRange n).all (fun i => applySwaps n swaps i == arrPerm n p i)

/-- Direct integer PLU checker accepting `A : Fin n → Fin n → ℤ`, cached `A_arr`, and swap list. -/
def checkPLUInt (n : ℕ) [NeZero n] (A : Fin n → Fin n → ℤ)
    (A_arr L U : Array (Array ℤ)) (p : Array ℕ) (swaps : List (ℕ × ℕ)) (d : ℤ) : Bool :=
  checkMatEq n A A_arr &&
  checkSwaps n p swaps &&
  checkLower n L &&
  checkUpper n U &&
  ((List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      dotF n (fun t => arrMat L i t) (fun t => arrMat A_arr (arrPerm n p t) j) == arrMat U i j) &&
  (prodF n (fun i => arrMat L i i) != 0) &&
  (prodF n (fun i => arrMat U i i) ==
    prodF n (fun i => arrMat L i i) * ((-1 : ℤ) ^ swaps.length) * d)

/-- Direct `ZMod q` PLU checker accepting `A : Fin n → Fin n → ℤ`, cached `A_arr`, and swap list. -/
def checkPLUZMod (n : ℕ) [NeZero n] (A : Fin n → Fin n → ℤ)
    (A_arr L U : Array (Array ℤ)) (p : Array ℕ) (swaps : List (ℕ × ℕ)) (d : ℤ) : Bool :=
  checkMatEq n A A_arr &&
  checkSwaps n p swaps &&
  checkLowerUnit n L &&
  checkUpper n U &&
  ((List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      (dotF n (fun t => arrMat L i t) (fun t => arrMat A_arr (arrPerm n p t) j) - arrMat U i j) % (q : ℤ) == 0) &&
  ((prodF n (fun i => arrMat U i i) - ((-1 : ℤ) ^ swaps.length) * d) % (q : ℤ) == 0)

theorem det_of_checkPLUInt {n : ℕ} [NeZero n]
    (A : Fin n → Fin n → ℤ) (A_arr L U : Array (Array ℤ)) (p : Array ℕ)
    (swaps : List (ℕ × ℕ)) (d : ℤ)
    (h : checkPLUInt n A A_arr L U p swaps d = true) :
    (Matrix.of A).det = d := by
  simp only [checkPLUInt, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hAeq, hsw⟩, hL⟩, hU⟩, hMul⟩, hProdL⟩, hEq⟩
  rw [checkMatEq, List.all_eq_true] at hAeq
  have hAeq' : ∀ i j : Fin n, A i j = arrMat (n := n) A_arr i j := by
    intro i j
    have hi := hAeq i (List.mem_finRange i)
    rw [List.all_eq_true] at hi
    simpa [beq_iff_eq] using hi j (List.mem_finRange j)
  have hmatA : Matrix.of A = Matrix.of (arrMat (n := n) A_arr) := by
    ext i j; exact hAeq' i j
  rw [hmatA]
  rw [checkSwaps, Bool.and_eq_true] at hsw
  rcases hsw with ⟨hne, hp⟩
  rw [List.all_eq_true] at hp
  have hp' : ∀ i : Fin n, permOfSwaps n swaps i = arrPerm n p i := by
    intro i
    rw [← applySwaps_eq]
    simpa [beq_iff_eq] using hp i (List.mem_finRange i)
  let σ : Equiv.Perm (Fin n) := permOfSwaps n swaps
  rw [checkLower, List.all_eq_true] at hL
  have hL' : ∀ i j : Fin n, i < j → arrMat (n := n) L i j = 0 := by
    intro i j hij
    have hi := hL i (List.mem_finRange i)
    rw [List.all_eq_true] at hi
    have hj := hi j (List.mem_finRange j)
    simpa [hij] using hj
  rw [checkUpper, List.all_eq_true] at hU
  have hU' : ∀ i j : Fin n, j < i → arrMat (n := n) U i j = 0 := by
    intro i j hij
    have hi := hU i (List.mem_finRange i)
    rw [List.all_eq_true] at hi
    have hj := hi j (List.mem_finRange j)
    simpa [hij] using hj
  rw [List.all_eq_true] at hMul
  have hMul' : Matrix.of (arrMat (n := n) L) * (Matrix.of (arrMat (n := n) A_arr)).submatrix σ id =
      Matrix.of (arrMat (n := n) U) := by
    ext i j
    have hi := hMul i (List.mem_finRange i)
    rw [List.all_eq_true] at hi
    have hj : dotF n (fun t => arrMat L i t) (fun t => arrMat A_arr (arrPerm n p t) j) = arrMat U i j := by
      simpa [beq_iff_eq] using hi j (List.mem_finRange j)
    rw [Matrix.mul_apply, ← dotF_eq_sum]
    have hrow : (fun t => (Matrix.of (arrMat (n := n) A_arr)).submatrix σ id t j) =
        fun t => arrMat A_arr (arrPerm n p t) j := funext fun t => by simp [σ, hp' t]
    rw [hrow]
    exact hj
  simp only [prodF_eq_prod] at hProdL hEq
  rw [← sign_permOfSwaps n swaps hne] at hEq
  exact det_int_of_plu (Matrix.of (arrMat A_arr)) (Matrix.of (arrMat L)) (Matrix.of (arrMat U))
    σ d hL' hU' hMul' hProdL hEq

theorem det_of_checkPLUZMod {n : ℕ} [NeZero n]
    (A : Fin n → Fin n → ℤ) (A_arr L U : Array (Array ℤ)) (p : Array ℕ)
    (swaps : List (ℕ × ℕ)) (d : ℤ)
    (h : checkPLUZMod n A A_arr L U p swaps d = true) :
    ((Matrix.of A).map (Int.cast : ℤ → ZMod q)).det = (d : ZMod q) := by
  simp only [checkPLUZMod, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hAeq, hsw⟩, hL⟩, hU⟩, hMul⟩, hEq⟩
  rw [checkMatEq, List.all_eq_true] at hAeq
  have hAeq' : ∀ i j : Fin n, A i j = arrMat (n := n) A_arr i j := by
    intro i j
    have hi := hAeq i (List.mem_finRange i)
    rw [List.all_eq_true] at hi
    simpa [beq_iff_eq] using hi j (List.mem_finRange j)
  have hmatA : Matrix.of A = Matrix.of (arrMat (n := n) A_arr) := by
    ext i j; exact hAeq' i j
  rw [hmatA]
  rw [checkSwaps, Bool.and_eq_true] at hsw
  rcases hsw with ⟨hne, hp⟩
  rw [List.all_eq_true] at hp
  have hp' : ∀ i : Fin n, permOfSwaps n swaps i = arrPerm n p i := by
    intro i
    rw [← applySwaps_eq]
    simpa [beq_iff_eq] using hp i (List.mem_finRange i)
  let σ : Equiv.Perm (Fin n) := permOfSwaps n swaps
  rw [checkLowerUnit, List.all_eq_true] at hL
  have hLdiag : ∀ i : Fin n, arrMat (n := n) L i i = 1 := by
    intro i
    have hi := hL i (List.mem_finRange i)
    rw [Bool.and_eq_true, beq_iff_eq] at hi
    exact hi.1
  have hL' : ∀ i j : Fin n, i < j → arrMat (n := n) L i j = 0 := by
    intro i j hij
    have hi := hL i (List.mem_finRange i)
    rw [Bool.and_eq_true, List.all_eq_true] at hi
    have hj := hi.2 j (List.mem_finRange j)
    simpa [hij] using hj
  rw [checkUpper, List.all_eq_true] at hU
  have hU' : ∀ i j : Fin n, j < i → arrMat (n := n) U i j = 0 := by
    intro i j hij
    have hi := hU i (List.mem_finRange i)
    rw [List.all_eq_true] at hi
    have hj := hi j (List.mem_finRange j)
    simpa [hij] using hj
  rw [List.all_eq_true] at hMul
  have hMul' : ∀ i j : Fin n,
      (∑ t : Fin n, arrMat (n := n) L i t * arrMat (n := n) A_arr (σ t) j - arrMat (n := n) U i j) % (q : ℤ) = 0 := by
    intro i j
    have hi := hMul i (List.mem_finRange i)
    rw [List.all_eq_true] at hi
    have hj : (dotF n (fun t => arrMat L i t) (fun t => arrMat A_arr (arrPerm n p t) j) - arrMat U i j) % (q : ℤ) = 0 := by
      simpa [beq_iff_eq] using hi j (List.mem_finRange j)
    rw [← dotF_eq_sum]
    have hrow : (fun t => arrMat (n := n) A_arr (σ t) j) = fun t => arrMat A_arr (arrPerm n p t) j :=
      funext fun t => by simp [σ, hp' t]
    rw [hrow]
    exact hj
  have hEq' : (∏ i : Fin n, ((arrMat (n := n) U i i : ℤ) : ZMod q)) =
      ((Equiv.Perm.sign σ : ℤ) : ZMod q) * (d : ZMod q) := by
    rw [prodF_eq_prod] at hEq
    rw [← sign_permOfSwaps n swaps hne] at hEq
    have hdvd : ((q : ℕ) : ℤ) ∣ (∏ i : Fin n, arrMat (n := n) U i i - (Equiv.Perm.sign σ : ℤ) * d) :=
      Int.dvd_of_emod_eq_zero hEq
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
    push_cast at hdvd
    exact sub_eq_zero.mp hdvd
  exact det_zmod_of_plu (Matrix.of (arrMat A_arr)) (Matrix.of (arrMat L)) (Matrix.of (arrMat U))
    σ (d : ZMod q) hLdiag hL' hU' hMul' hEq'

end ArrayCheckers

section GraphMatrices

/-- Edge list of Karpenkov's 10-vertex graph `G` in order (1.1). -/
def edgeArr : Array (Fin 10 × Fin 10) :=
  #[(0,1), (1,2), (2,3), (3,4), (4,5), (5,6), (6,7), (0,7),
    (0,5), (1,4), (2,7), (3,6),
    (5,8), (7,8), (1,9), (3,9), (8,9)]

def edgeFn (e : Fin 17) : Fin 10 × Fin 10 :=
  edgeArr.getD e.1 (0, 0)

def pinnedColArr : Array (Fin 20) :=
  #[0, 1, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

def pinnedColFn (c : Fin 17) : Fin 20 :=
  pinnedColArr.getD c.1 0

def jColArr : Array (Fin 20) :=
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16]

def jColFn (c : Fin 16) : Fin 20 :=
  jColArr.getD c.1 0

def rigidityEntry {R : Type*} [Ring R] (P : Fin 10 → R × R) (e : Fin 17) (col : Fin 20) : R :=
  let (i, j) := edgeFn e
  let v : Fin 10 := ⟨col.1 / 2, by omega⟩
  let coord : Fin 2 := ⟨col.1 % 2, by omega⟩
  if v == i then (if coord == 0 then (P i).1 - (P j).1 else (P i).2 - (P j).2)
  else if v == j then (if coord == 0 then (P j).1 - (P i).1 else (P j).2 - (P i).2)
  else 0

def pinnedMat {R : Type*} [Ring R] (P : Fin 10 → R × R) : Fin 17 → Fin 17 → R :=
  fun e c => rigidityEntry P e (pinnedColFn c)

def cofactorSub {R : Type*} [Ring R] (P : Fin 10 → R × R) (e : Fin 17) : Fin 16 → Fin 16 → R :=
  fun r c => rigidityEntry P (e.succAbove r) (jColFn c)

end GraphMatrices

end Karpenkov.MatrixCert
