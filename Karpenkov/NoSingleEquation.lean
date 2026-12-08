import Karpenkov.CertData5
import Karpenkov.Counterexample
import Karpenkov.Irreducibility

/-!
# Non-Existence of a Single Strong Geometric Equation and Cayley Factorization

Proves the following theorem and its corollaries for Karpenkov's 10-vertex graph `G`:

1. **Main Theorem (`no_single_strong_equation_strong`)**:
   There does NOT exist a single strong geometric equation `eq : StrongEq` (built from vertices
   `0..9` using join and meet under Karpenkov's `⊤`/`true` convention, of arbitrary depth and
   degree) such that:
   - `¬ eq.satisfies P` for every unstressed placement `P : Placement ℝ` (`evalF P ≠ 0`), and
   - `eq.satisfies (P_family 20)`.
   The proof is purely combinatorial-algebraic and does not require Lemma 5.1: every subterm of
   `eq` must be *admissible* (nonvanishing on all unstressed placements), structural induction
   classifies all admissible point/line subterms up to sign into the 36 terms `L1 ∪ L4` and 19
   terms `L2` (eliminating all 756 remaining join/meet pairs via 47 compressed unstressed integer
   witnesses certified modulo `101`), and all 8,793 resulting terminal roots either vanish
   identically on `P_sq` or are nonzero modulo `1000003` at `H20`.

2. **Corollary 1 (`no_single_strong_equation_for_stress_locus`)**:
   No single strong geometric equation defines `{P | evalF P = 0}` (equivalently `{P | W(P) ≠ 0}`),
   so passing to a *system* of strong equations (as in Theorem 1.1(1)) is strictly necessary.

3. **Corollary 2 (`no_cayley_factorization_Fh`, `no_cayley_factorization_F`)**:
   Over ANY field `K` of characteristic 0 (in particular `ℂ` and `ℝ`), neither the homogeneous pure
   condition `Fh_K K` nor its affine specialization `F_K K` admits an exact or radical Cayley
   factorization `cayleyPoly_K K eq = C c * (Fh_K K) ^ k` (`c ≠ 0`, `k ≥ 1`).

4. **Corollary 3 (`no_cayley_product_factorization_Fh`, `no_cayley_product_factorization_F`)**:
   Combined with Lemma 5.1 (`Fh_K_irreducible` / `F_K_irreducible`), `C c * (Fh_K K) ^ k` (and
   `C c * (F_K K) ^ k`) cannot even be written as a finite product of Cayley expressions
   `∏ i, cayleyPoly_K K (eqs i)` over any characteristic-zero field `K`.
-/

namespace Karpenkov.NoSingleEquation

open Karpenkov.Graph Karpenkov.MatrixCert Karpenkov.CertData1 Karpenkov.CertData4 Karpenkov.CertData5
open Karpenkov.Rigidity Karpenkov.StrongEquations Karpenkov.Counterexample Karpenkov.Irreducibility
open Matrix MvPolynomial

/-! ## Section 1: Soundness of Sparse Mod-101 Inverse Certificates (`evalF ≠ 0` on all 47 witnesses) -/

private theorem pinnedRowCols_nodup (r : Fin 17) : (pinnedRowCols r).Nodup := by
  fin_cases r <;> decide

private theorem pinnedRowCols_complete (r k : Fin 17) (hk : k ∉ pinnedRowCols r) :
    (⟨(pinnedColFn k).1 / 2, by omega⟩ : Fin 10) ≠ (edgeFn r).1 ∧
    (⟨(pinnedColFn k).1 / 2, by omega⟩ : Fin 10) ≠ (edgeFn r).2 := by
  revert r k hk
  decide

private theorem pinnedMat_eq_zero_of_not_mem (P : Fin 10 → ℤ × ℤ) (r k : Fin 17)
    (hk : k ∉ pinnedRowCols r) : pinnedMat P r k = 0 := by
  have ⟨h1, h2⟩ := pinnedRowCols_complete r k hk
  simp only [pinnedMat, rigidityEntry]
  have hb1 : ((⟨(pinnedColFn k).1 / 2, by omega⟩ : Fin 10) == (edgeFn r).1) = false :=
    beq_false_of_ne h1
  have hb2 : ((⟨(pinnedColFn k).1 / 2, by omega⟩ : Fin 10) == (edgeFn r).2) = false :=
    beq_false_of_ne h2
  simp [hb1, hb2]

private theorem mod101Int_cast (x : ℤ) :
    ((mod101Int x : ℕ) : ZMod p101) = (x : ZMod p101) := by
  have hnn : 0 ≤ (x % 101 + 101) % 101 := Int.emod_nonneg _ (by decide)
  have htoNat : ((mod101Int x : ℕ) : ℤ) = (x % 101 + 101) % 101 := Int.toNat_of_nonneg hnn
  have hdvd : ((p101 : ℕ) : ℤ) ∣ (((x % 101 + 101) % 101) - x) := by
    dsimp [p101]; omega
  rw [← Int.cast_natCast (R := ZMod p101), htoNat]
  exact ((ZMod.intCast_eq_intCast_iff_dvd_sub x _ p101).2 hdvd).symm

private theorem foldl_mod101_cast {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    ((l.foldl (fun acc x => (acc + f x) % 101) init : ℕ) : ZMod p101) =
      (init : ZMod p101) + (l.map fun x => (f x : ZMod p101)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    have hmod : (((init + f a) % 101 : ℕ) : ZMod p101) = (init : ZMod p101) + (f a : ZMod p101) := by
      have h1 : (((init + f a) % 101 : ℕ) : ZMod p101) = ((init + f a : ℕ) : ZMod p101) := by
        simpa [p101] using ZMod.natCast_mod (init + f a) p101
      rw [h1, Nat.cast_add]
    rw [hmod, add_assoc]

private theorem sparseDot101_cast (P : Fin 10 → ℤ × ℤ) (B : Array (Array ℕ)) (r c : Fin 17) :
    ((sparseDot101 P B r c : ℕ) : ZMod p101) =
      ∑ k : Fin 17, ((pinnedMat P r k : ℤ) : ZMod p101) *
        (((B.getD k.1 #[]).getD c.1 0 : ℕ) : ZMod p101) := by
  unfold sparseDot101
  rw [foldl_mod101_cast (pinnedRowCols r)
    (fun k => mod101Int (pinnedMat P r k) * ((B.getD k.1 #[]).getD c.1 0)) 0]
  simp only [Nat.cast_zero, zero_add, Nat.cast_mul, mod101Int_cast]
  rw [← List.sum_toFinset _ (pinnedRowCols_nodup r)]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
  have hnot : k ∉ pinnedRowCols r := by simpa using hk
  rw [pinnedMat_eq_zero_of_not_mem P r k hnot]
  simp

/-- Every compressed witness placement `witPlacement w` has nonzero pinned determinant mod `101`,
    hence nonzero integer pinned determinant, hence `evalF (witPlacement w) ≠ 0` in `ℤ`. -/
theorem evalF_witPlacement_ne_zero (w : Fin numWitnesses) :
    evalF (witPlacement w) ≠ 0 := by
  have hchk := checkWitInv_all w
  simp only [checkWitInv, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hchk
  let M : Matrix (Fin 17) (Fin 17) (ZMod p101) :=
    (Int.castRingHom (ZMod p101)).mapMatrix (Matrix.of (pinnedMat (witPlacement w)))
  let B : Matrix (Fin 17) (Fin 17) (ZMod p101) :=
    Matrix.of fun k c => (((witInvOf w).getD k.1 #[]).getD c.1 0 : ZMod p101)
  have hMB : M * B = 1 := by
    ext r c
    have hr := hchk r c
    have hcast : ((sparseDot101 (witPlacement w) (witInvOf w) r c : ℕ) : ZMod p101) =
        ((if r = c then 1 else 0 : ℕ) : ZMod p101) := congrArg (Nat.cast : ℕ → ZMod p101) hr
    rw [sparseDot101_cast] at hcast
    simp only [M, B, Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Int.coe_castRingHom, Matrix.one_apply]
    rw [hcast]
    by_cases hrc : r = c <;> simp [hrc]
  have hdet_mul : M.det * B.det = 1 := by
    rw [← Matrix.det_mul, hMB, Matrix.det_one]
  have hdet_zmod_ne : M.det ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hdet_mul
    exact zero_ne_one hdet_mul
  have hdet_Z_ne : (Matrix.of (pinnedMat (witPlacement w))).det ≠ 0 := by
    intro h0
    apply hdet_zmod_ne
    dsimp only [M]
    rw [← RingHom.map_det, h0, map_zero]
  have hD := eval_D_eq_mul_evalF (witPlacement w)
  rw [pinnedMatrixAt_1_3_eq_pinnedMat] at hD
  intro hF0
  rw [hF0, mul_zero] at hD
  exact hdet_Z_ne hD

/-- `P_sq` is unstressed in `ℤ`: `evalF P_sq ≠ 0`. -/
theorem evalF_P_sq_ne_zero : evalF P_sq ≠ 0 := by
  have hD := eval_D_eq_mul_evalF P_sq
  rw [pinnedMatrixAt_1_3_eq_pinnedMat, table1_det] at hD
  have h13 : (P_sq 3).1 - (P_sq 1).1 = 1 := rfl
  rw [h13, one_mul] at hD
  omega

/-! ## Section 2: General Ring Semantics `evalStrong`, Canonical Representatives, and Vector Bridges -/

/-- Homogeneous integer lifting `(x, y) ↦ ![x, y, 1]` of an integer placement. -/
def lift1Z (P : Placement ℤ) : HomogPlacement ℤ :=
  fun v => ![(P v).1, (P v).2, 1]

/-- Integer homogeneous coordinates of `P(20)` (with vertex 0 cleared by `D20 = 1773059`). -/
def H20Homog : HomogPlacement ℤ :=
  fun v => ![(H20Z v).1, (H20Z v).2.1, (H20Z v).2.2]

/-- Algebraic terminal evaluation of a `StrongEq` over ANY commutative ring `R`. -/
def evalStrong {R : Type*} [CommRing R] (eq : StrongEq) (P : HomogPlacement R) : R :=
  match eq with
  | .onLine pt ln => dot3 (evalVec pt P) (evalVec ln P)
  | .collinear p1 p2 p3 => det3 (evalVec p1 P) (evalVec p2 P) (evalVec p3 P)
  | .concurrent l1 l2 l3 => det3 (evalVec l1 P) (evalVec l2 P) (evalVec l3 P)

theorem satisfies_iff_evalStrong_eq_zero (eq : StrongEq) (P : Placement ℝ) :
    eq.satisfies P ↔ evalStrong eq (lift1 P) = 0 := by
  cases eq <;> rfl

theorem evalVec_mapRingHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : HomogPlacement R) :
    ∀ {b : Bool} (e : GeomExpr b) (i : Fin 3),
      evalVec e (fun v c => f (P v c)) i = f (evalVec e P i)
  | false, .var _, _ => rfl
  | true, .join p q, i => by
    fin_cases i <;> simp [evalVec, cross3, evalVec_mapRingHom f P p, evalVec_mapRingHom f P q]
  | false, .meet l1 l2, i => by
    fin_cases i <;> simp [evalVec, cross3, evalVec_mapRingHom f P l1, evalVec_mapRingHom f P l2]

theorem evalStrong_mapRingHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (eq : StrongEq) (P : HomogPlacement R) :
    evalStrong eq (fun v c => f (P v c)) = f (evalStrong eq P) := by
  cases eq with
  | onLine pt ln =>
    simp [evalStrong, dot3, evalVec_mapRingHom]
  | collinear p1 p2 p3 =>
    simp [evalStrong, det3_eq_dot_cross, dot3, cross3, evalVec_mapRingHom]
  | concurrent l1 l2 l3 =>
    simp [evalStrong, det3_eq_dot_cross, dot3, cross3, evalVec_mapRingHom]

theorem evalStrong_intCast {R : Type*} [CommRing R] (eq : StrongEq) (P : HomogPlacement ℤ) :
    evalStrong eq (fun v c => (P v c : R)) = ((evalStrong eq P : ℤ) : R) :=
  evalStrong_mapRingHom (Int.castRingHom R) eq P

/-- The 19 canonical admissible line expressions (`L2`). -/
def lineRep (i : Fin 19) : GeomExpr true :=
  .join (.var (l2Pair i).1) (.var (l2Pair i).2)

/-- The 36 canonical admissible point expressions (`L1 ∪ L4`):
    `0..9` are vertices `var v`, and `10..35` are the 26 line meets of `L4`. -/
def ptRep (k : Fin 36) : GeomExpr false :=
  if h : k.1 < 10 then .var ⟨k.1, h⟩
  else
    let p := l4Pair ⟨k.1 - 10, by omega⟩
    .meet (lineRep p.1) (lineRep p.2)

private def ofTup (t : ℤ × ℤ × ℤ) : Fin 3 → ℤ := ![t.1, t.2.1, t.2.2]

private theorem cross3_ofTup (a b : ℤ × ℤ × ℤ) :
    cross3 (ofTup a) (ofTup b) = ofTup (cross3T a b) := by
  ext i; fin_cases i <;> rfl

private theorem dot3_ofTup (a b : ℤ × ℤ × ℤ) :
    dot3 (ofTup a) (ofTup b) = dot3T a b := rfl

private theorem det3_ofTup (a b c : ℤ × ℤ × ℤ) :
    det3 (ofTup a) (ofTup b) (ofTup c) = det3T a b c := by
  rw [det3_eq_dot_cross, cross3_ofTup, dot3_ofTup]; rfl

private theorem evalVec_lineRep_eq (P : Placement ℤ) (i : Fin 19) :
    evalVec (lineRep i) (lift1Z P) = ofTup (evalLineZ P i) := by
  simp only [lineRep, evalVec, lift1Z, evalLineZ]
  exact cross3_ofTup ((P (l2Pair i).1).1, (P (l2Pair i).1).2, 1)
    ((P (l2Pair i).2).1, (P (l2Pair i).2).2, 1)

private theorem evalVec_ptRep_eq (P : Placement ℤ) (k : Fin 36) :
    evalVec (ptRep k) (lift1Z P) = ofTup (evalPtZ P k) := by
  unfold ptRep evalPtZ
  split_ifs with h
  · rfl
  · simp only [evalVec, evalVec_lineRep_eq]
    exact cross3_ofTup _ _

private def ofTupQ (t : ℕ × ℕ × ℕ) : Fin 3 → ZMod q :=
  ![(t.1 : ZMod q), (t.2.1 : ZMod q), (t.2.2 : ZMod q)]

private theorem modQ_toNat_cast (x : ℤ) :
    ((((x % (1000003 : ℤ) + 1000003) % 1000003).toNat : ℕ) : ZMod q) = (x : ZMod q) := by
  have hnn : 0 ≤ (x % 1000003 + 1000003) % 1000003 := Int.emod_nonneg _ (by decide)
  have htoNat : ((((x % 1000003 + 1000003) % 1000003).toNat : ℕ) : ℤ) =
      (x % 1000003 + 1000003) % 1000003 := Int.toNat_of_nonneg hnn
  have hdvd : ((q : ℕ) : ℤ) ∣ (((x % 1000003 + 1000003) % 1000003) - x) := by
    dsimp [q]; omega
  rw [← Int.cast_natCast (R := ZMod q), htoNat]
  exact ((ZMod.intCast_eq_intCast_iff_dvd_sub x _ q).2 hdvd).symm

private theorem cross3_ofTupQ (a b : ℕ × ℕ × ℕ) :
    cross3 (ofTupQ a) (ofTupQ b) = ofTupQ (cross3ModQ a b) := by
  ext i
  fin_cases i
  · dsimp [cross3, ofTupQ, cross3ModQ]
    rw [modQ_toNat_cast]; push_cast; rfl
  · dsimp [cross3, ofTupQ, cross3ModQ]
    rw [modQ_toNat_cast]; push_cast; rfl
  · dsimp [cross3, ofTupQ, cross3ModQ]
    rw [modQ_toNat_cast]; push_cast; rfl

private theorem dot3_ofTupQ (a b : ℕ × ℕ × ℕ) :
    dot3 (ofTupQ a) (ofTupQ b) = (dot3ModQ a b : ZMod q) := by
  have hmod : (((a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2) % 1000003 : ℕ) : ZMod q) =
      ((a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2 : ℕ) : ZMod q) := by
    simpa [q] using ZMod.natCast_mod (a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2) q
  dsimp [dot3, ofTupQ, dot3ModQ]
  rw [hmod]; push_cast; rfl

private theorem det3_ofTupQ (a b c : ℕ × ℕ × ℕ) :
    det3 (ofTupQ a) (ofTupQ b) (ofTupQ c) = (det3ModQ a b c : ZMod q) := by
  rw [det3_eq_dot_cross, cross3_ofTupQ, dot3_ofTupQ]; rfl

private theorem H20Homog_cast_eq (v : Fin 10) :
    (fun c => ((H20Homog v c : ℤ) : ZMod q)) = ofTupQ (H20Q v) := by
  ext c
  fin_cases c <;>
    (simp only [H20Homog, H20Q, ofTupQ]
     exact (modQ_toNat_cast _).symm)

private theorem evalVec_lineRep_H20Q (i : Fin 19) :
    (fun c => ((evalVec (lineRep i) H20Homog c : ℤ) : ZMod q)) =
      ofTupQ (lines20Q.getD i.1 (0, 0, 0)) := by
  rw [lines20Q_eq i]
  have hmap : (fun c => ((evalVec (lineRep i) H20Homog c : ℤ) : ZMod q)) =
      evalVec (lineRep i) (fun v c => ((H20Homog v c : ℤ) : ZMod q)) := by
    ext c; exact (evalVec_mapRingHom (Int.castRingHom (ZMod q)) H20Homog (lineRep i) c).symm
  rw [hmap]
  simp only [lineRep, evalVec, evalLine20Q, H20Homog_cast_eq]
  exact cross3_ofTupQ _ _

private theorem evalVec_ptRep_H20Q (k : Fin 36) :
    (fun c => ((evalVec (ptRep k) H20Homog c : ℤ) : ZMod q)) =
      ofTupQ (pts20Q.getD k.1 (0, 0, 0)) := by
  rw [pts20Q_eq k]
  unfold ptRep evalPt20Q
  split_ifs with h
  · simp only [evalVec]; exact H20Homog_cast_eq ⟨k.1, h⟩
  · have hmap : (fun c => ((evalVec (.meet (lineRep (l4Pair ⟨k.1 - 10, by omega⟩).1)
        (lineRep (l4Pair ⟨k.1 - 10, by omega⟩).2)) H20Homog c : ℤ) : ZMod q)) =
      cross3 (fun c => ((evalVec (lineRep (l4Pair ⟨k.1 - 10, by omega⟩).1) H20Homog c : ℤ) : ZMod q))
             (fun c => ((evalVec (lineRep (l4Pair ⟨k.1 - 10, by omega⟩).2) H20Homog c : ℤ) : ZMod q)) := by
      ext c; fin_cases c <;> simp [evalVec, cross3]
    rw [hmap, evalVec_lineRep_H20Q, evalVec_lineRep_H20Q, lines20Q_eq, lines20Q_eq]
    exact cross3_ofTupQ _ _

/-! ## Section 3: Structural Induction Classifying All Admissible Subterms -/

/-- A geometric expression is *admissible* over `ℤ` if it never evaluates to `0` (`⊤`) on any
    unstressed integer placement (`evalF P ≠ 0`). -/
def AdmissibleZ {b : Bool} (e : GeomExpr b) : Prop :=
  ∀ P : Placement ℤ, evalF P ≠ 0 → evalVec e (lift1Z P) ≠ 0

private theorem admissibleZ_join_left {p q : GeomExpr false} (h : AdmissibleZ (.join p q)) :
    AdmissibleZ p := fun P hF hp0 =>
  h P hF (by simp [evalVec, hp0, cross3_zero_left])

private theorem admissibleZ_join_right {p q : GeomExpr false} (h : AdmissibleZ (.join p q)) :
    AdmissibleZ q := fun P hF hq0 =>
  h P hF (by simp [evalVec, hq0, cross3_zero_right])

private theorem admissibleZ_meet_left {l1 l2 : GeomExpr true} (h : AdmissibleZ (.meet l1 l2)) :
    AdmissibleZ l1 := fun P hF h10 =>
  h P hF (by simp [evalVec, h10, cross3_zero_left])

private theorem admissibleZ_meet_right {l1 l2 : GeomExpr true} (h : AdmissibleZ (.meet l1 l2)) :
    AdmissibleZ l2 := fun P hF h20 =>
  h P hF (by simp [evalVec, h20, cross3_zero_right])

private theorem isL2Pair_spec {a b : Fin 36} (h : isL2Pair a b = true) :
    ∃ i : Fin 19, ∀ P : HomogPlacement ℤ,
      cross3 (evalVec (ptRep a) P) (evalVec (ptRep b) P) = evalVec (lineRep i) P := by
  simp only [isL2Pair, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    beq_iff_eq] at h
  rcases h with ⟨i, ha, hb⟩
  refine ⟨i, fun P => ?_⟩
  have ha10 : a.1 < 10 := by rw [← ha]; exact (l2Pair i).1.isLt
  have hb10 : b.1 < 10 := by rw [← hb]; exact (l2Pair i).2.isLt
  have ha_eq : (⟨a.1, ha10⟩ : Fin 10) = (l2Pair i).1 := Fin.ext ha.symm
  have hb_eq : (⟨b.1, hb10⟩ : Fin 10) = (l2Pair i).2 := Fin.ext hb.symm
  simp [ptRep, ha10, hb10, ha_eq, hb_eq, lineRep, evalVec]

private theorem isL4Pair_spec {i j : Fin 19} (h : isL4Pair i j = true) :
    ∃ k : Fin 36, ∀ P : HomogPlacement ℤ,
      cross3 (evalVec (lineRep i) P) (evalVec (lineRep j) P) = evalVec (ptRep k) P := by
  simp only [isL4Pair, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    beq_iff_eq] at h
  rcases h with ⟨m, hi, hj⟩
  refine ⟨⟨10 + m.1, by omega⟩, fun P => ?_⟩
  have hnot10 : ¬ (10 + m.1 < 10) := by omega
  simp [ptRep, hnot10, hi, hj, evalVec]

private theorem join_killed_witness {a b : Fin 36} (hlt : a.1 < b.1) (hnot : isL2Pair a b = false) :
    ∃ w : Fin numWitnesses,
      cross3 (evalVec (ptRep a) (lift1Z (witPlacement w)))
             (evalVec (ptRep b) (lift1Z (witPlacement w))) = 0 := by
  have hrow := checkJoinRow_all a
  simp only [checkJoinRow, List.all_eq_true, List.mem_finRange, true_implies] at hrow
  have hb := hrow b
  have hcond : (a.1 < b.1 && !isL2Pair a b) = true := by simp [hlt, hnot]
  simp only [hcond, ↓reduceIte] at hb
  split_ifs at hb with hidx
  refine ⟨⟨(joinWitTable.getD a.1 #[]).getD b.1 numWitnesses, hidx⟩, ?_⟩
  rw [beq_iff_eq] at hb
  rw [evalVec_ptRep_eq, evalVec_ptRep_eq, cross3_ofTup, hb]
  ext c; fin_cases c <;> rfl

private theorem meet_killed_witness {i j : Fin 19} (hlt : i.1 < j.1) (hnot : isL4Pair i j = false) :
    ∃ w : Fin numWitnesses,
      cross3 (evalVec (lineRep i) (lift1Z (witPlacement w)))
             (evalVec (lineRep j) (lift1Z (witPlacement w))) = 0 := by
  have hrow := checkMeetRow_all i
  simp only [checkMeetRow, List.all_eq_true, List.mem_finRange, true_implies] at hrow
  have hj := hrow j
  have hcond : (i.1 < j.1 && !isL4Pair i j) = true := by simp [hlt, hnot]
  simp only [hcond, ↓reduceIte] at hj
  split_ifs at hj with hidx
  refine ⟨⟨(meetWitTable.getD i.1 #[]).getD j.1 numWitnesses, hidx⟩, ?_⟩
  rw [beq_iff_eq] at hj
  rw [evalVec_lineRep_eq, evalVec_lineRep_eq, cross3_ofTup, hj]
  ext c; fin_cases c <;> rfl

/-- **Structural classification of all admissible subterms**:
    Up to a global sign `±1`, every admissible point expression equals one of the 36 canonical
    terms `ptRep k` (`L1 ∪ L4`), and every admissible line expression equals one of the 19
    canonical terms `lineRep j` (`L2`). -/
theorem admissibleZ_classification :
    ∀ {b : Bool} (e : GeomExpr b), AdmissibleZ e →
      match b with
      | false => ∃ (k : Fin 36) (s : ℤˣ), ∀ P : HomogPlacement ℤ,
          evalVec e P = (s : ℤ) • evalVec (ptRep k) P
      | true => ∃ (j : Fin 19) (s : ℤˣ), ∀ P : HomogPlacement ℤ,
          evalVec e P = (s : ℤ) • evalVec (lineRep j) P := by
  intro b e
  induction e with
  | var v =>
    intro _
    refine ⟨⟨v.1, by omega⟩, 1, fun P => ?_⟩
    simp [ptRep, v.isLt, evalVec]
  | join p q ihp ihq =>
    intro hadm
    obtain ⟨kp, sp, hp⟩ := ihp (admissibleZ_join_left hadm)
    obtain ⟨kq, sq, hq⟩ := ihq (admissibleZ_join_right hadm)
    have hmul : ∀ P : HomogPlacement ℤ,
        evalVec (.join p q) P =
          ((sp * sq : ℤˣ) : ℤ) • cross3 (evalVec (ptRep kp) P) (evalVec (ptRep kq) P) := fun P => by
      simp only [evalVec, hp P, hq P, cross3_smul_left, cross3_smul_right, smul_smul, Units.val_mul,
        mul_comm]
    rcases lt_trichotomy kp.1 kq.1 with hlt | heq | hgt
    · cases hL2 : isL2Pair kp kq
      · exfalso
        obtain ⟨w, hw⟩ := join_killed_witness hlt hL2
        have hne := hadm (witPlacement w) (evalF_witPlacement_ne_zero w)
        rw [hmul, hw, smul_zero] at hne
        exact hne rfl
      · obtain ⟨i, hi⟩ := isL2Pair_spec hL2
        exact ⟨i, sp * sq, fun P => by rw [hmul P, hi P]⟩
    · exfalso
      have hkeq : kp = kq := Fin.ext heq
      have hne := hadm P_sq evalF_P_sq_ne_zero
      rw [hmul, hkeq, cross3_self, smul_zero] at hne
      exact hne rfl
    · cases hL2 : isL2Pair kq kp
      · exfalso
        obtain ⟨w, hw⟩ := join_killed_witness hgt hL2
        have hne := hadm (witPlacement w) (evalF_witPlacement_ne_zero w)
        rw [hmul, cross3_antisymm, hw, neg_zero, smul_zero] at hne
        exact hne rfl
      · obtain ⟨i, hi⟩ := isL2Pair_spec hL2
        refine ⟨i, -(sp * sq), fun P => ?_⟩
        rw [hmul P, cross3_antisymm, hi P]
        simp [smul_neg, neg_smul]
  | meet l1 l2 ih1 ih2 =>
    intro hadm
    obtain ⟨j1, s1, h1⟩ := ih1 (admissibleZ_meet_left hadm)
    obtain ⟨j2, s2, h2⟩ := ih2 (admissibleZ_meet_right hadm)
    have hmul : ∀ P : HomogPlacement ℤ,
        evalVec (.meet l1 l2) P =
          ((s1 * s2 : ℤˣ) : ℤ) • cross3 (evalVec (lineRep j1) P) (evalVec (lineRep j2) P) := fun P => by
      simp only [evalVec, h1 P, h2 P, cross3_smul_left, cross3_smul_right, smul_smul, Units.val_mul,
        mul_comm]
    rcases lt_trichotomy j1.1 j2.1 with hlt | heq | hgt
    · cases hL4 : isL4Pair j1 j2
      · exfalso
        obtain ⟨w, hw⟩ := meet_killed_witness hlt hL4
        have hne := hadm (witPlacement w) (evalF_witPlacement_ne_zero w)
        rw [hmul, hw, smul_zero] at hne
        exact hne rfl
      · obtain ⟨k, hk⟩ := isL4Pair_spec hL4
        exact ⟨k, s1 * s2, fun P => by rw [hmul P, hk P]⟩
    · exfalso
      have hjeq : j1 = j2 := Fin.ext heq
      have hne := hadm P_sq evalF_P_sq_ne_zero
      rw [hmul, hjeq, cross3_self, smul_zero] at hne
      exact hne rfl
    · cases hL4 : isL4Pair j2 j1
      · exfalso
        obtain ⟨w, hw⟩ := meet_killed_witness hgt hL4
        have hne := hadm (witPlacement w) (evalF_witPlacement_ne_zero w)
        rw [hmul, cross3_antisymm, hw, neg_zero, smul_zero] at hne
        exact hne rfl
      · obtain ⟨k, hk⟩ := isL4Pair_spec hL4
        refine ⟨k, -(s1 * s2), fun P => ?_⟩
        rw [hmul P, cross3_antisymm, hk P]
        simp [smul_neg, neg_smul]

/-! ## Section 4: Root Elimination over `ℤ` (`no_single_strong_equation_Z`) -/

private theorem dot3_smul_both {R : Type*} [CommRing R] (c1 c2 : R) (u v : Fin 3 → R) :
    dot3 (c1 • u) (c2 • v) = (c1 * c2) * dot3 u v := by
  simp [dot3]; ring

private theorem det3_smul_all {R : Type*} [CommRing R] (c1 c2 c3 : R) (u v w : Fin 3 → R) :
    det3 (c1 • u) (c2 • v) (c3 • w) = (c1 * c2 * c3) * det3 u v w := by
  simp [det3_eq_dot_cross, dot3, cross3]; ring

private theorem det3_self_12 {R : Type*} [CommRing R] (u w : Fin 3 → R) : det3 u u w = 0 := by
  simp [det3_eq_dot_cross, dot3, cross3]; ring

private theorem det3_self_13 {R : Type*} [CommRing R] (u v : Fin 3 → R) : det3 u v u = 0 := by
  simp [det3_eq_dot_cross, dot3, cross3]; ring

private theorem det3_self_23 {R : Type*} [CommRing R] (u v : Fin 3 → R) : det3 u v v = 0 := by
  simp [det3_eq_dot_cross, dot3, cross3]; ring

private theorem sort3_det3_eq_zero_iff {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y z : Fin n, x.1 < y.1 ∧ y.1 < z.1 ∧
      ∀ (f : Fin n → Fin 3 → ℤ),
        (det3 (f a) (f b) (f c) = 0 ↔ det3 (f x) (f y) (f z) = 0) ∧
        (((det3 (f a) (f b) (f c) : ℤ) : ZMod q) = 0 ↔
         ((det3 (f x) (f y) (f z) : ℤ) : ZMod q) = 0) := by
  have hab' : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  have hac' : a.1 ≠ c.1 := fun h => hac (Fin.ext h)
  have hbc' : b.1 ≠ c.1 := fun h => hbc (Fin.ext h)
  have hswap12 : ∀ u v w : Fin 3 → ℤ, det3 u v w = -det3 v u w := fun u v w => by
    simp [det3_eq_dot_cross, dot3, cross3]; ring
  have hswap23 : ∀ u v w : Fin 3 → ℤ, det3 u v w = -det3 u w v := fun u v w => by
    simp [det3_eq_dot_cross, dot3, cross3]; ring
  have hcyc1 : ∀ u v w : Fin 3 → ℤ, det3 u v w = det3 v w u := fun u v w => by
    simp [det3_eq_dot_cross, dot3, cross3]; ring
  have hcyc2 : ∀ u v w : Fin 3 → ℤ, det3 u v w = det3 w u v := fun u v w => by
    simp [det3_eq_dot_cross, dot3, cross3]; ring
  have hswap13 : ∀ u v w : Fin 3 → ℤ, det3 u v w = -det3 w v u := fun u v w => by
    simp [det3_eq_dot_cross, dot3, cross3]; ring
  by_cases h1 : a.1 < b.1
  · by_cases h2 : b.1 < c.1
    · exact ⟨a, b, c, h1, h2, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩
    · by_cases h3 : a.1 < c.1
      · exact ⟨a, c, b, h3, by omega, fun f => by rw [hswap23]; simp⟩
      · exact ⟨c, a, b, by omega, h1, fun f => by rw [hcyc2]; simp⟩
  · by_cases h2 : a.1 < c.1
    · exact ⟨b, a, c, by omega, h2, fun f => by rw [hswap12]; simp⟩
    · by_cases h3 : b.1 < c.1
      · exact ⟨b, c, a, h3, by omega, fun f => by rw [hcyc1]; simp⟩
      · exact ⟨c, b, a, by omega, by omega, fun f => by rw [hswap13]; simp⟩

private theorem det3_cast_ZMod (u v w : Fin 3 → ℤ) :
    ((det3 u v w : ℤ) : ZMod q) =
      det3 (fun c => (u c : ZMod q)) (fun c => (v c : ZMod q)) (fun c => (w c : ZMod q)) := by
  simp [det3_eq_dot_cross, dot3, cross3]

private theorem dot3_cast_ZMod (u v : Fin 3 → ℤ) :
    ((dot3 u v : ℤ) : ZMod q) =
      dot3 (fun c => (u c : ZMod q)) (fun c => (v c : ZMod q)) := by
  simp [dot3]

private theorem zmod_nat_ne_zero_of_lt {n : ℕ} (hpos : n ≠ 0) (hlt : n < q) :
    (n : ZMod q) ≠ 0 := by
  intro h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact hpos (Nat.eq_zero_of_dvd_of_lt h0 hlt)

/-- **Pure integer master theorem**:
    No strong geometric equation `eq : StrongEq` can be nonvanishing on all unstressed integer
    placements (`evalF P ≠ 0`) while vanishing at `H20Homog` (`P(20)`). -/
theorem no_single_strong_equation_Z (eq : StrongEq)
    (h_un : ∀ P : Placement ℤ, evalF P ≠ 0 → evalStrong eq (lift1Z P) ≠ 0) :
    evalStrong eq H20Homog ≠ 0 := by
  cases eq with
  | onLine pt ln =>
    have hpt_adm : AdmissibleZ pt := fun P hF h0 =>
      h_un P hF (by simp [evalStrong, h0, dot3])
    have hln_adm : AdmissibleZ ln := fun P hF h0 =>
      h_un P hF (by simp [evalStrong, h0, dot3])
    obtain ⟨p, sp, hpt⟩ := admissibleZ_classification pt hpt_adm
    obtain ⟨l, sl, hln⟩ := admissibleZ_classification ln hln_adm
    have heval : ∀ P : HomogPlacement ℤ,
        evalStrong (.onLine pt ln) P =
          ((sp : ℤ) * (sl : ℤ)) * dot3 (evalVec (ptRep p) P) (evalVec (lineRep l) P) := fun P => by
      simp only [evalStrong, hpt P, hln P, dot3_smul_both]
    have hchk := checkOnLineRoot_all p
    simp only [checkOnLineRoot, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hchk
    rcases hchk l with hsq0 | h20ne
    · exfalso
      have hPsq := h_un P_sq evalF_P_sq_ne_zero
      rw [heval (lift1Z P_sq), evalVec_ptRep_eq, evalVec_lineRep_eq, dot3_ofTup,
        ← ptsSqZ_eq p, ← linesSqZ_eq l, hsq0, mul_zero] at hPsq
      exact hPsq rfl
    · intro hH0
      have hdot0 : dot3 (evalVec (ptRep p) H20Homog) (evalVec (lineRep l) H20Homog) = 0 := by
        rw [heval H20Homog] at hH0
        have hsne : (sp : ℤ) * (sl : ℤ) ≠ 0 := mul_ne_zero sp.ne_zero sl.ne_zero
        exact (mul_eq_zero.1 hH0).resolve_left hsne
      have hmod0 : (dot3ModQ (pts20Q.getD p.1 (0, 0, 0)) (lines20Q.getD l.1 (0, 0, 0)) : ZMod q) = 0 := by
        rw [← dot3_ofTupQ, ← evalVec_ptRep_H20Q, ← evalVec_lineRep_H20Q, ← dot3_cast_ZMod, hdot0]
        simp
      have hlt : dot3ModQ (pts20Q.getD p.1 (0, 0, 0)) (lines20Q.getD l.1 (0, 0, 0)) < q :=
        Nat.mod_lt _ (by decide)
      exact zmod_nat_ne_zero_of_lt h20ne hlt hmod0
  | collinear p1 p2 p3 =>
    have h1_adm : AdmissibleZ p1 := fun P hF h0 =>
      h_un P hF (by simp [evalStrong, det3_eq_dot_cross, h0, dot3])
    have h2_adm : AdmissibleZ p2 := fun P hF h0 =>
      h_un P hF (by simp [evalStrong, det3_eq_dot_cross, h0, cross3_zero_left, dot3])
    have h3_adm : AdmissibleZ p3 := fun P hF h0 =>
      h_un P hF (by simp [evalStrong, det3_eq_dot_cross, h0, cross3_zero_right, dot3])
    obtain ⟨a, sa, ha⟩ := admissibleZ_classification p1 h1_adm
    obtain ⟨b, sb, hb⟩ := admissibleZ_classification p2 h2_adm
    obtain ⟨c, sc, hc⟩ := admissibleZ_classification p3 h3_adm
    have heval : ∀ P : HomogPlacement ℤ,
        evalStrong (.collinear p1 p2 p3) P =
          ((sa : ℤ) * (sb : ℤ) * (sc : ℤ)) *
            det3 (evalVec (ptRep a) P) (evalVec (ptRep b) P) (evalVec (ptRep c) P) := fun P => by
      simp only [evalStrong, ha P, hb P, hc P, det3_smul_all]
    have hab : a ≠ b := fun h => by
      have hPsq := h_un P_sq evalF_P_sq_ne_zero
      rw [heval, h, det3_self_12, mul_zero] at hPsq; exact hPsq rfl
    have hac : a ≠ c := fun h => by
      have hPsq := h_un P_sq evalF_P_sq_ne_zero
      rw [heval, h, det3_self_13, mul_zero] at hPsq; exact hPsq rfl
    have hbc : b ≠ c := fun h => by
      have hPsq := h_un P_sq evalF_P_sq_ne_zero
      rw [heval, h, det3_self_23, mul_zero] at hPsq; exact hPsq rfl
    obtain ⟨x, y, z, hxy, hyz, hsort⟩ := sort3_det3_eq_zero_iff a b c hab hac hbc
    have hchk := checkCollinearRoot_all x
    simp only [checkCollinearRoot, List.all_eq_true, List.mem_finRange, true_implies] at hchk
    have hchk2 := hchk y
    simp only [hxy, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at hchk2
    have hchk3 := hchk2 z
    simp only [hyz, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hchk3
    rcases hchk3 with hsq0 | h20ne
    · exfalso
      have hPsq := h_un P_sq evalF_P_sq_ne_zero
      have hdet0 : det3 (evalVec (ptRep x) (lift1Z P_sq))
          (evalVec (ptRep y) (lift1Z P_sq)) (evalVec (ptRep z) (lift1Z P_sq)) = 0 := by
        rw [evalVec_ptRep_eq, evalVec_ptRep_eq, evalVec_ptRep_eq, det3_ofTup,
          ← ptsSqZ_eq x, ← ptsSqZ_eq y, ← ptsSqZ_eq z]
        exact hsq0
      have hdet_abc0 := (hsort (fun k => evalVec (ptRep k) (lift1Z P_sq))).1.2 hdet0
      rw [heval (lift1Z P_sq), hdet_abc0, mul_zero] at hPsq
      exact hPsq rfl
    · intro hH0
      have hdet_abc0 : det3 (evalVec (ptRep a) H20Homog)
          (evalVec (ptRep b) H20Homog) (evalVec (ptRep c) H20Homog) = 0 := by
        rw [heval H20Homog] at hH0
        have hsne : (sa : ℤ) * (sb : ℤ) * (sc : ℤ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero sa.ne_zero sb.ne_zero) sc.ne_zero
        exact (mul_eq_zero.1 hH0).resolve_left hsne
      have hdet_xyz0 := (hsort (fun k => evalVec (ptRep k) H20Homog)).1.1 hdet_abc0
      have hmod0 : (det3ModQ (pts20Q.getD x.1 (0, 0, 0)) (pts20Q.getD y.1 (0, 0, 0))
          (pts20Q.getD z.1 (0, 0, 0)) : ZMod q) = 0 := by
        rw [← det3_ofTupQ, ← evalVec_ptRep_H20Q, ← evalVec_ptRep_H20Q, ← evalVec_ptRep_H20Q,
          ← det3_cast_ZMod, hdet_xyz0]
        simp
      have hlt : det3ModQ (pts20Q.getD x.1 (0, 0, 0)) (pts20Q.getD y.1 (0, 0, 0))
          (pts20Q.getD z.1 (0, 0, 0)) < q := Nat.mod_lt _ (by decide)
      exact zmod_nat_ne_zero_of_lt h20ne hlt hmod0
  | concurrent l1 l2 l3 =>
    have h1_adm : AdmissibleZ l1 := fun P hF h0 =>
      h_un P hF (by simp [evalStrong, det3_eq_dot_cross, h0, dot3])
    have h2_adm : AdmissibleZ l2 := fun P hF h0 =>
      h_un P hF (by simp [evalStrong, det3_eq_dot_cross, h0, cross3_zero_left, dot3])
    have h3_adm : AdmissibleZ l3 := fun P hF h0 =>
      h_un P hF (by simp [evalStrong, det3_eq_dot_cross, h0, cross3_zero_right, dot3])
    obtain ⟨a, sa, ha⟩ := admissibleZ_classification l1 h1_adm
    obtain ⟨b, sb, hb⟩ := admissibleZ_classification l2 h2_adm
    obtain ⟨c, sc, hc⟩ := admissibleZ_classification l3 h3_adm
    have heval : ∀ P : HomogPlacement ℤ,
        evalStrong (.concurrent l1 l2 l3) P =
          ((sa : ℤ) * (sb : ℤ) * (sc : ℤ)) *
            det3 (evalVec (lineRep a) P) (evalVec (lineRep b) P) (evalVec (lineRep c) P) := fun P => by
      simp only [evalStrong, ha P, hb P, hc P, det3_smul_all]
    have hab : a ≠ b := fun h => by
      have hPsq := h_un P_sq evalF_P_sq_ne_zero
      rw [heval, h, det3_self_12, mul_zero] at hPsq; exact hPsq rfl
    have hac : a ≠ c := fun h => by
      have hPsq := h_un P_sq evalF_P_sq_ne_zero
      rw [heval, h, det3_self_13, mul_zero] at hPsq; exact hPsq rfl
    have hbc : b ≠ c := fun h => by
      have hPsq := h_un P_sq evalF_P_sq_ne_zero
      rw [heval, h, det3_self_23, mul_zero] at hPsq; exact hPsq rfl
    obtain ⟨x, y, z, hxy, hyz, hsort⟩ := sort3_det3_eq_zero_iff a b c hab hac hbc
    have hchk := checkConcurrentRoot_all x
    simp only [checkConcurrentRoot, List.all_eq_true, List.mem_finRange, true_implies] at hchk
    have hchk2 := hchk y
    simp only [hxy, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at hchk2
    have hchk3 := hchk2 z
    simp only [hyz, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hchk3
    rcases hchk3 with hsq0 | h20ne
    · exfalso
      have hPsq := h_un P_sq evalF_P_sq_ne_zero
      have hdet0 : det3 (evalVec (lineRep x) (lift1Z P_sq))
          (evalVec (lineRep y) (lift1Z P_sq)) (evalVec (lineRep z) (lift1Z P_sq)) = 0 := by
        rw [evalVec_lineRep_eq, evalVec_lineRep_eq, evalVec_lineRep_eq, det3_ofTup,
          ← linesSqZ_eq x, ← linesSqZ_eq y, ← linesSqZ_eq z]
        exact hsq0
      have hdet_abc0 := (hsort (fun k => evalVec (lineRep k) (lift1Z P_sq))).1.2 hdet0
      rw [heval (lift1Z P_sq), hdet_abc0, mul_zero] at hPsq
      exact hPsq rfl
    · intro hH0
      have hdet_abc0 : det3 (evalVec (lineRep a) H20Homog)
          (evalVec (lineRep b) H20Homog) (evalVec (lineRep c) H20Homog) = 0 := by
        rw [heval H20Homog] at hH0
        have hsne : (sa : ℤ) * (sb : ℤ) * (sc : ℤ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero sa.ne_zero sb.ne_zero) sc.ne_zero
        exact (mul_eq_zero.1 hH0).resolve_left hsne
      have hdet_xyz0 := (hsort (fun k => evalVec (lineRep k) H20Homog)).1.1 hdet_abc0
      have hmod0 : (det3ModQ (lines20Q.getD x.1 (0, 0, 0)) (lines20Q.getD y.1 (0, 0, 0))
          (lines20Q.getD z.1 (0, 0, 0)) : ZMod q) = 0 := by
        rw [← det3_ofTupQ, ← evalVec_lineRep_H20Q, ← evalVec_lineRep_H20Q, ← evalVec_lineRep_H20Q,
          ← det3_cast_ZMod, hdet_xyz0]
        simp
      have hlt : det3ModQ (lines20Q.getD x.1 (0, 0, 0)) (lines20Q.getD y.1 (0, 0, 0))
          (lines20Q.getD z.1 (0, 0, 0)) < q := Nat.mod_lt _ (by decide)
      exact zmod_nat_ne_zero_of_lt h20ne hlt hmod0

/-! ## Section 5: Real Main Theorem and All Cayley Factorization Corollaries -/

private def z20Scale : V → ℝ := fun v => if v = 0 then (D20 : ℝ) else 1

private theorem z20Scale_ne_zero (v : V) : z20Scale v ≠ 0 := by
  dsimp only [z20Scale]
  split_ifs
  · exact D20_R_ne_zero
  · exact one_ne_zero

private theorem H20Homog_cast_R_eq_scale (v : V) :
    (fun c => (H20Homog v c : ℝ)) = z20Scale v • lift1 (P_family 20) v := by
  by_cases hv : v = 0
  · subst hv
    ext c
    fin_cases c
    · simp only [H20Homog, H20Z, z20Scale, lift1, Pi.smul_apply, smul_eq_mul, ↓reduceIte,
        P_family, P_with0_R, beq_self_eq_true, t_rat_20]
      change (37990083 : ℝ) = (D20 : ℝ) * ((x20_num : ℝ) / (D20 : ℝ))
      rw [mul_div_cancel₀ _ D20_R_ne_zero]; norm_num [x20_num]
    · simp only [H20Homog, H20Z, z20Scale, lift1, Pi.smul_apply, smul_eq_mul, ↓reduceIte,
        P_family, P_with0_R, beq_self_eq_true, y_rat_20]
      change (759801660 : ℝ) = (D20 : ℝ) * ((y20_num : ℝ) / (D20 : ℝ))
      rw [mul_div_cancel₀ _ D20_R_ne_zero]; norm_num [y20_num]
    · simp only [H20Homog, H20Z, z20Scale, lift1, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
      change (1773059 : ℝ) = (D20 : ℝ) * 1
      norm_num [D20]
  · ext c
    fin_cases v <;> (try exact absurd rfl hv) <;> fin_cases c <;>
      simp [H20Homog, H20Z, z20Scale, lift1, P_family, P_with0_R, P_with0]

private theorem evalStrong_H20Homog_eq_zero_iff (eq : StrongEq) :
    evalStrong eq H20Homog = 0 ↔ eq.satisfies (P_family 20) := by
  rw [satisfies_iff_evalStrong_eq_zero]
  have hcast : ((evalStrong eq H20Homog : ℤ) : ℝ) =
      evalStrong eq (fun v => z20Scale v • lift1 (P_family 20) v) := by
    rw [← evalStrong_intCast (R := ℝ) eq H20Homog]
    congr 1
    funext v
    exact H20Homog_cast_R_eq_scale v
  have hprod_ne : ∀ {b : Bool} (e : GeomExpr b), (∏ v : V, z20Scale v ^ varOcc v e) ≠ 0 := by
    intro _ e
    exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (z20Scale_ne_zero v)
  rw [← Int.cast_eq_zero (α := ℝ), hcast]
  cases eq with
  | onLine pt ln =>
    simp only [evalStrong, evalVec_scale, dot3_smul_both, mul_eq_zero, hprod_ne, false_or]
  | collinear p1 p2 p3 =>
    simp only [evalStrong, evalVec_scale, det3_smul_all, mul_eq_zero, hprod_ne, false_or]
  | concurrent l1 l2 l3 =>
    simp only [evalStrong, evalVec_scale, det3_smul_all, mul_eq_zero, hprod_ne, false_or]

private theorem intCast_aeval {σ R : Type*} [CommRing R] (g : σ → ℤ) (p : MvPolynomial σ ℤ) :
    ((MvPolynomial.aeval g p : ℤ) : R) = MvPolynomial.aeval (fun x => (g x : R)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, Int.cast_add, hp, hq, map_add]
  | mul_X p a hp =>
    rw [map_mul, Int.cast_mul, hp, map_mul]
    simp

private theorem evalF_cast_R (P : Placement ℤ) :
    ((evalF P : ℤ) : ℝ) = evalF (fun v => (((P v).1 : ℝ), ((P v).2 : ℝ))) := by
  simp only [evalF]
  rw [intCast_aeval (R := ℝ)]
  congr 2
  funext ⟨v, c⟩
  fin_cases c <;> rfl

/-- **Main Theorem (No Single Strong Geometric Equation)**:
    For Karpenkov's 10-vertex graph `G`, there is NO single strong geometric equation `eq : StrongEq`
    such that `¬ eq.satisfies P` for all unstressed placements `P : Placement ℝ` (`evalF P ≠ 0`)
    and `eq.satisfies (P_family 20)`. -/
theorem no_single_strong_equation_strong (eq : StrongEq)
    (h_un : ∀ P : Placement ℝ, evalF P ≠ 0 → ¬ eq.satisfies P) :
    ¬ eq.satisfies (P_family 20) := by
  rw [← evalStrong_H20Homog_eq_zero_iff]
  refine no_single_strong_equation_Z eq fun P hFP => ?_
  let PR : Placement ℝ := fun v => (((P v).1 : ℝ), ((P v).2 : ℝ))
  have hFPR : evalF PR ≠ 0 := by
    intro h0
    apply hFP
    have hc : ((evalF P : ℤ) : ℝ) = 0 := by rw [evalF_cast_R P]; exact h0
    exact Int.cast_eq_zero.1 hc
  have hnot := h_un PR hFPR
  rw [satisfies_iff_evalStrong_eq_zero] at hnot
  intro hZ0
  apply hnot
  have heq : lift1 PR = fun v c => ((lift1Z P v c : ℤ) : ℝ) := by
    funext v c; fin_cases c <;> simp [lift1, lift1Z, PR]
  rw [heq, evalStrong_intCast (R := ℝ), hZ0, Int.cast_zero]

/-- Every admissible point or line subterm is also nonzero (`≠ ⊤`) at `H20Homog` (`P(20)`).
    In particular, no point-coincidence (`p₁ = p₂`, i.e. `p₁ × p₂ = 0`) or line-coincidence
    (`l₁ = l₂`, i.e. `l₁ × l₂ = 0`) condition can be false on all unstressed placements while
    holding at `P(20)`. -/
theorem admissibleZ_evalVec_H20_ne_zero {b : Bool} (e : GeomExpr b) (hadm : AdmissibleZ e) :
    evalVec e H20Homog ≠ 0 := by
  have hlines : ∀ i : Fin 19,
      let t := lines20Q.getD i.1 (0, 0, 0)
      (t.1 ≠ 0 ∨ t.2.1 ≠ 0 ∨ t.2.2 ≠ 0) ∧ t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q := by
    decide
  have hpts : ∀ k : Fin 36,
      let t := pts20Q.getD k.1 (0, 0, 0)
      (t.1 ≠ 0 ∨ t.2.1 ≠ 0 ∨ t.2.2 ≠ 0) ∧ t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q := by
    decide
  have hcls := admissibleZ_classification e hadm
  cases b with
  | false =>
    obtain ⟨k, s, hk⟩ := hcls
    intro h0
    have hrep0 : evalVec (ptRep k) H20Homog = 0 := by
      have h1 := hk H20Homog
      rw [h0] at h1
      ext c
      have hc := congrFun h1.symm c
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
      exact (mul_eq_zero.1 hc).resolve_left s.ne_zero
    have hq0 : ofTupQ (pts20Q.getD k.1 (0, 0, 0)) = 0 := by
      rw [← evalVec_ptRep_H20Q k, hrep0]
      ext c; simp
    have ⟨hne, hlt0, hlt1, hlt2⟩ := hpts k
    rcases hne with h0' | h1' | h2'
    · exact zmod_nat_ne_zero_of_lt h0' hlt0 (congrFun hq0 0)
    · exact zmod_nat_ne_zero_of_lt h1' hlt1 (congrFun hq0 1)
    · exact zmod_nat_ne_zero_of_lt h2' hlt2 (congrFun hq0 2)
  | true =>
    obtain ⟨i, s, hi⟩ := hcls
    intro h0
    have hrep0 : evalVec (lineRep i) H20Homog = 0 := by
      have h1 := hi H20Homog
      rw [h0] at h1
      ext c
      have hc := congrFun h1.symm c
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
      exact (mul_eq_zero.1 hc).resolve_left s.ne_zero
    have hq0 : ofTupQ (lines20Q.getD i.1 (0, 0, 0)) = 0 := by
      rw [← evalVec_lineRep_H20Q i, hrep0]
      ext c; simp
    have ⟨hne, hlt0, hlt1, hlt2⟩ := hlines i
    rcases hne with h0' | h1' | h2'
    · exact zmod_nat_ne_zero_of_lt h0' hlt0 (congrFun hq0 0)
    · exact zmod_nat_ne_zero_of_lt h1' hlt1 (congrFun hq0 1)
    · exact zmod_nat_ne_zero_of_lt h2' hlt2 (congrFun hq0 2)

/-- **Corollary 1**: No single strong geometric equation cuts out the self-stress locus
    `{P | evalF P = 0} = {P | ∃ s ≠ 0, s ∈ StressSpace P}` in `(ℝ²)¹⁰`, nor `{P | evalFh P = 0}`
    in `(ℝP²)¹⁰` (homogeneous placements with nonzero vertex representatives). -/
theorem no_single_strong_equation_for_stress_locus :
    (¬ ∃ eq : StrongEq, {P : Placement ℝ | eq.satisfies P} = {P : Placement ℝ | evalF P = 0}) ∧
    (¬ ∃ eq : StrongEq, {P : Placement ℝ | eq.satisfies P} =
      {P : Placement ℝ | ∃ s : E → ℝ, s ≠ 0 ∧ s ∈ StressSpace P}) ∧
    (¬ ∃ eq : StrongEq,
      {P : HomogPlacement ℝ | (∀ v : V, P v ≠ 0) ∧ evalStrong eq P = 0} =
      {P : HomogPlacement ℝ | (∀ v : V, P v ≠ 0) ∧ evalFh P = 0}) := by
  have h1 : ¬ ∃ eq : StrongEq, {P : Placement ℝ | eq.satisfies P} = {P : Placement ℝ | evalF P = 0} := by
    rintro ⟨eq, hEq⟩
    have h_un : ∀ P : Placement ℝ, evalF P ≠ 0 → ¬ eq.satisfies P := fun P hne hsat => by
      have hmem : P ∈ {Q : Placement ℝ | evalF Q = 0} := hEq ▸ hsat
      exact hne hmem
    have h20 : eq.satisfies (P_family 20) := by
      have hmem : P_family 20 ∈ {Q : Placement ℝ | evalF Q = 0} := evalF_P_family denom_20_ne_zero
      rw [← hEq] at hmem
      exact hmem
    exact no_single_strong_equation_strong eq h_un h20
  have h2 : ¬ ∃ eq : StrongEq, {P : Placement ℝ | eq.satisfies P} =
      {P : Placement ℝ | ∃ s : E → ℝ, s ≠ 0 ∧ s ∈ StressSpace P} := by
    rintro ⟨eq, hEq⟩
    apply h1
    refine ⟨eq, hEq.trans ?_⟩
    ext P
    exact (evalF_eq_zero_iff_exists_stress P).symm
  refine ⟨h1, h2, ?_⟩
  rintro ⟨eq, hEq⟩
  apply h1
  refine ⟨eq, ?_⟩
  ext P
  have hlift_ne : ∀ v : V, lift1 P v ≠ 0 := fun v h0 => by
    have h2 := congrFun h0 2
    simp [lift1] at h2
  have hmem := Set.ext_iff.1 hEq (lift1 P)
  simp only [Set.mem_ofPred_eq] at hmem ⊢
  rw [satisfies_iff_evalStrong_eq_zero]
  have heq' : evalStrong eq (lift1 P) = 0 ↔ evalFh (lift1 P) = 0 :=
    ⟨fun h => (hmem.1 ⟨hlift_ne, h⟩).2, fun h => (hmem.2 ⟨hlift_ne, h⟩).2⟩
  rw [heq']
  exact show evalFh (lift1 P) = 0 ↔ evalF P = 0 by
    rw [show lift1 P = fun v => ![(P v).1, (P v).2, 1] from rfl, evalFh_lift_one]

/-! ### Grassmann–Cayley Polynomials and Non-Existence of Exact / Radical / Product Factorizations -/

/-- Symbolic Grassmann–Cayley vector polynomial of a `GeomExpr` in `MvPolynomial (Fin 10 × Fin 3) ℤ`. -/
noncomputable def evalVecPoly : {b : Bool} → GeomExpr b → (Fin 3 → MvPolynomial (Fin 10 × Fin 3) ℤ)
  | false, .var v => fun c => X (v, c)
  | true, .join p q => cross3 (evalVecPoly p) (evalVecPoly q)
  | false, .meet l1 l2 => cross3 (evalVecPoly l1) (evalVecPoly l2)

/-- Homogeneous Grassmann–Cayley polynomial `Ẽ ∈ ℤ[p̂₀, ..., p̂₉]` of a strong geometric equation. -/
noncomputable def cayleyPoly (eq : StrongEq) : MvPolynomial (Fin 10 × Fin 3) ℤ :=
  match eq with
  | .onLine pt ln => dot3 (evalVecPoly pt) (evalVecPoly ln)
  | .collinear p1 p2 p3 => det3 (evalVecPoly p1) (evalVecPoly p2) (evalVecPoly p3)
  | .concurrent l1 l2 l3 => det3 (evalVecPoly l1) (evalVecPoly l2) (evalVecPoly l3)

/-- Homogeneous Grassmann–Cayley polynomial over a field `K`. -/
noncomputable def cayleyPoly_K (K : Type*) [Field K] (eq : StrongEq) :
    MvPolynomial (Fin 10 × Fin 3) K :=
  MvPolynomial.map (Int.castRingHom K) (cayleyPoly eq)

/-- Affine specialization (`z_v = 1`) of the Grassmann–Cayley polynomial over `ℤ`. -/
noncomputable def cayleyPolyAff (eq : StrongEq) : MvPolynomial (Fin 10 × Fin 2) ℤ :=
  MvPolynomial.aeval (fun vc : Fin 10 × Fin 3 =>
    match vc.2 with
    | 0 => (X (vc.1, 0) : MvPolynomial (Fin 10 × Fin 2) ℤ)
    | 1 => X (vc.1, 1)
    | 2 => 1) (cayleyPoly eq)

/-- Affine specialization of the Grassmann–Cayley polynomial over a field `K`. -/
noncomputable def cayleyPolyAff_K (K : Type*) [Field K] (eq : StrongEq) :
    MvPolynomial (Fin 10 × Fin 2) K :=
  MvPolynomial.map (Int.castRingHom K) (cayleyPolyAff eq)

private theorem aeval_evalVecPoly {R : Type*} [CommRing R] (P : HomogPlacement R) :
    ∀ {b : Bool} (e : GeomExpr b) (c : Fin 3),
      aeval (Function.uncurry P) (evalVecPoly e c) = evalVec e P c
  | false, .var _, _ => by simp [evalVecPoly, evalVec]
  | true, .join p q, c => by
    fin_cases c <;> simp [evalVecPoly, evalVec, cross3, aeval_evalVecPoly P p, aeval_evalVecPoly P q]
  | false, .meet l1 l2, c => by
    fin_cases c <;> simp [evalVecPoly, evalVec, cross3, aeval_evalVecPoly P l1, aeval_evalVecPoly P l2]

theorem aeval_cayleyPoly {R : Type*} [CommRing R] (eq : StrongEq) (P : HomogPlacement R) :
    aeval (Function.uncurry P) (cayleyPoly eq) = evalStrong eq P := by
  cases eq with
  | onLine pt ln => simp [cayleyPoly, evalStrong, dot3, aeval_evalVecPoly]
  | collinear p1 p2 p3 => simp [cayleyPoly, evalStrong, det3_eq_dot_cross, dot3, cross3, aeval_evalVecPoly]
  | concurrent l1 l2 l3 => simp [cayleyPoly, evalStrong, det3_eq_dot_cross, dot3, cross3, aeval_evalVecPoly]

theorem eval_cayleyPoly_K {K : Type*} [Field K] (eq : StrongEq) (P : HomogPlacement K) :
    MvPolynomial.eval (Function.uncurry P) (cayleyPoly_K K eq) = evalStrong eq P := by
  rw [cayleyPoly_K, MvPolynomial.eval_map]
  simpa [MvPolynomial.aeval_def] using aeval_cayleyPoly eq P

theorem eval_cayleyPolyAff_K {K : Type*} [Field K] (eq : StrongEq) (P : Placement K) :
    MvPolynomial.eval (coordVec P) (cayleyPolyAff_K K eq) =
      evalStrong eq (fun v => ![(P v).1, (P v).2, 1]) := by
  rw [cayleyPolyAff_K, cayleyPolyAff, MvPolynomial.eval_map]
  have hcomp : ∀ p : MvPolynomial (Fin 10 × Fin 3) ℤ,
      MvPolynomial.eval₂ (Int.castRingHom K) (coordVec P)
        (MvPolynomial.aeval (fun vc : Fin 10 × Fin 3 =>
          match vc.2 with
          | 0 => (X (vc.1, 0) : MvPolynomial (Fin 10 × Fin 2) ℤ)
          | 1 => X (vc.1, 1)
          | 2 => 1) p) =
      MvPolynomial.aeval (Function.uncurry (fun v : V => ![(P v).1, (P v).2, 1])) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      change MvPolynomial.eval₂ (Int.castRingHom K) (coordVec P) (MvPolynomial.C a) = (a : K)
      rw [MvPolynomial.eval₂_C]
      rfl
    | add p q hp hq => simp [hp, hq]
    | mul_X p vc hp =>
      rcases vc with ⟨v, c⟩
      fin_cases c <;> simp [hp, coordVec]
  rw [hcomp (cayleyPoly eq), aeval_cayleyPoly]

private theorem evalFh_H20Homog_zero : evalFh H20Homog = 0 := by
  rw [← Int.cast_eq_zero (α := ℝ)]
  have hcast : ((evalFh H20Homog : ℤ) : ℝ) = evalFh (fun v c => (H20Homog v c : ℝ)) := by
    simp only [evalFh]
    exact intCast_aeval (R := ℝ) (Function.uncurry H20Homog) Fh_poly
  rw [hcast]
  have hscale : (fun v c => (H20Homog v c : ℝ)) = fun v => z20Scale v • lift1 (P_family 20) v :=
    funext H20Homog_cast_R_eq_scale
  rw [hscale, evalFh_scale_vertex,
    show lift1 (P_family 20) = fun v => ![(P_family 20 v).1, (P_family 20 v).2, 1] from rfl,
    evalFh_lift_one, evalF_P_family denom_20_ne_zero, mul_zero]

private theorem eval_Fh_K_H20 {K : Type*} [Field K] :
    MvPolynomial.eval (Function.uncurry fun v c => (H20Homog v c : K)) (Fh_K K) = 0 := by
  rw [Fh_K, MvPolynomial.eval_map]
  have h1 : MvPolynomial.eval₂ (Int.castRingHom K) (Function.uncurry fun v c => (H20Homog v c : K)) Fh_poly =
      ((evalFh H20Homog : ℤ) : K) := by
    have h := intCast_aeval (R := K) (Function.uncurry H20Homog) Fh_poly
    have hfun : (Function.uncurry fun v c => (H20Homog v c : K)) =
        fun x => ((Function.uncurry H20Homog x : ℤ) : K) := by
      funext ⟨v, c⟩; rfl
    rw [hfun]
    simpa [evalFh, MvPolynomial.aeval_def] using h.symm
  rw [h1, evalFh_H20Homog_zero, Int.cast_zero]

private theorem eval_Fh_K_lift1Z {K : Type*} [Field K] (P : Placement ℤ) :
    MvPolynomial.eval (Function.uncurry fun v c => (lift1Z P v c : K)) (Fh_K K) = ((evalF P : ℤ) : K) := by
  rw [Fh_K, MvPolynomial.eval_map]
  have h1 : MvPolynomial.eval₂ (Int.castRingHom K) (Function.uncurry fun v c => (lift1Z P v c : K)) Fh_poly =
      ((evalFh (lift1Z P) : ℤ) : K) := by
    have h := intCast_aeval (R := K) (Function.uncurry (lift1Z P)) Fh_poly
    have hfun : (Function.uncurry fun v c => (lift1Z P v c : K)) =
        fun x => ((Function.uncurry (lift1Z P) x : ℤ) : K) := by
      funext ⟨v, c⟩; rfl
    rw [hfun]
    simpa [evalFh, MvPolynomial.aeval_def] using h.symm
  rw [h1]
  have h2 : evalFh (lift1Z P) = evalF P := evalFh_lift_one P
  rw [h2]

private theorem eval_F_K_cast {K : Type*} [Field K] (P : Placement ℤ) :
    MvPolynomial.eval (coordVec fun v => (((P v).1 : K), ((P v).2 : K))) (F_K K) = ((evalF P : ℤ) : K) := by
  rw [F_K, MvPolynomial.eval_map]
  have h1 : ((evalF P : ℤ) : K) =
      MvPolynomial.eval₂ (Int.castRingHom K) (fun x => ((coordVec P x : ℤ) : K)) F_poly := by
    have h := intCast_aeval (R := K) (coordVec P) F_poly
    simpa [evalF, MvPolynomial.aeval_def] using h
  rw [h1]
  congr 1
  funext ⟨v, c⟩
  fin_cases c <;> rfl

private theorem eval_F_K_P20 {K : Type*} [Field K] [CharZero K] :
    MvPolynomial.eval
      (coordVec fun v =>
        if v = 0 then ((x20_num : K) / (D20 : K), (y20_num : K) / (D20 : K))
        else (((P_with0 0 0 v).1 : K), ((P_with0 0 0 v).2 : K))) (F_K K) = 0 := by
  let P20K : Placement K := fun v =>
    if v = 0 then ((x20_num : K) / (D20 : K), (y20_num : K) / (D20 : K))
    else (((P_with0 0 0 v).1 : K), ((P_with0 0 0 v).2 : K))
  have hD20_ne : (D20 : K) ≠ 0 := by
    intro h0; exact (by decide : D20 ≠ 0) (Int.cast_eq_zero.1 h0)
  have hhom : evalFh (fun v c => (H20Homog v c : K)) =
      (∏ v : V, (H20Homog v 2 : K) ^ blockDeg v) * evalF P20K := by
    have hz : ∀ v : V, (H20Homog v 2 : K) ≠ 0 := fun v => by
      fin_cases v <;> simp [H20Homog, H20Z]
    have h := evalFh_eq_prod_mul_evalF (fun v c => (H20Homog v c : K)) hz
    rw [h]
    congr 1
    congr 1
    funext v
    fin_cases v <;> simp [P20K, H20Homog, H20Z, P_with0, x20_num, y20_num, D20]
  have h0 : evalFh (fun v c => (H20Homog v c : K)) = 0 := by
    simpa [evalFh, Fh_K, MvPolynomial.eval_map, MvPolynomial.aeval_def] using eval_Fh_K_H20 (K := K)
  have hprod_ne : (∏ v : V, (H20Homog v 2 : K) ^ blockDeg v) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (by
      fin_cases v <;> simp [H20Homog, H20Z])
  have hF0 : evalF P20K = 0 := (mul_eq_zero.1 (hhom.symm.trans h0)).resolve_left hprod_ne
  simpa [evalF, F_K, MvPolynomial.eval_map, MvPolynomial.aeval_def] using hF0

private theorem eval_cayleyPolyAff_K_P20_iff {K : Type*} [Field K] [CharZero K] (eq : StrongEq) :
    MvPolynomial.eval
      (coordVec fun v =>
        if v = 0 then ((x20_num : K) / (D20 : K), (y20_num : K) / (D20 : K))
        else (((P_with0 0 0 v).1 : K), ((P_with0 0 0 v).2 : K))) (cayleyPolyAff_K K eq) = 0 ↔
      evalStrong eq H20Homog = 0 := by
  let P20K : Placement K := fun v =>
    if v = 0 then ((x20_num : K) / (D20 : K), (y20_num : K) / (D20 : K))
    else (((P_with0 0 0 v).1 : K), ((P_with0 0 0 v).2 : K))
  rw [eval_cayleyPolyAff_K]
  let zK : V → K := fun v => if v = 0 then (D20 : K) else 1
  have hD20_ne : (D20 : K) ≠ 0 := fun h0 => (by decide : D20 ≠ 0) (Int.cast_eq_zero.1 h0)
  have hzK_ne : ∀ v : V, zK v ≠ 0 := fun v => by
    dsimp only [zK]; split_ifs
    · exact hD20_ne
    · exact one_ne_zero
  have hscale : (fun v c => (H20Homog v c : K)) =
      fun v => zK v • ![(P20K v).1, (P20K v).2, 1] := by
    funext v c
    by_cases hv : v = 0
    · subst hv
      fin_cases c
      · simp only [H20Homog, H20Z, zK, P20K, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
        change ((37990083 : ℤ) : K) = (D20 : K) * ((x20_num : K) / (D20 : K))
        rw [mul_div_cancel₀ _ hD20_ne]; rfl
      · simp only [H20Homog, H20Z, zK, P20K, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
        change ((759801660 : ℤ) : K) = (D20 : K) * ((y20_num : K) / (D20 : K))
        rw [mul_div_cancel₀ _ hD20_ne]; rfl
      · simp only [H20Homog, H20Z, zK, P20K, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
        change ((1773059 : ℤ) : K) = (D20 : K) * 1
        rw [mul_one]; rfl
    · fin_cases v <;> (try exact absurd rfl hv) <;> fin_cases c <;>
        simp [H20Homog, H20Z, zK, P20K, P_with0]
  have hcast : ((evalStrong eq H20Homog : ℤ) : K) =
      evalStrong eq (fun v => zK v • ![(P20K v).1, (P20K v).2, 1]) := by
    rw [← evalStrong_intCast (R := K) eq H20Homog, hscale]
  have hprod_ne : ∀ {b : Bool} (e : GeomExpr b), (∏ v : V, zK v ^ varOcc v e) ≠ 0 := by
    intro _ e
    exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hzK_ne v)
  rw [← Int.cast_eq_zero (α := K), hcast]
  change evalStrong eq (fun v => ![(P20K v).1, (P20K v).2, 1]) = 0 ↔ _
  cases eq with
  | onLine pt ln =>
    simp only [evalStrong, evalVec_scale, dot3_smul_both, mul_eq_zero, hprod_ne, false_or]
  | collinear p1 p2 p3 =>
    simp only [evalStrong, evalVec_scale, det3_smul_all, mul_eq_zero, hprod_ne, false_or]
  | concurrent l1 l2 l3 =>
    simp only [evalStrong, evalVec_scale, det3_smul_all, mul_eq_zero, hprod_ne, false_or]

/-- **Corollary 2 (No exact or radical Cayley factorization of `F^h`, independent of Lemma 5.1)**:
    Over ANY field `K` of characteristic 0 (in particular `ℂ` and `ℝ`), `F^h` admits no exact
    (`k = 1`) or radical (`k ≥ 1`) Cayley factorization `cayleyPoly_K K eq = C c * (Fh_K K) ^ k`. -/
theorem no_cayley_factorization_Fh (K : Type*) [Field K] [CharZero K] :
    ¬ ∃ (eq : StrongEq) (c : K) (k : ℕ),
      c ≠ 0 ∧ 1 ≤ k ∧ cayleyPoly_K K eq = MvPolynomial.C c * (Fh_K K) ^ k := by
  rintro ⟨eq, c, k, hc, hk, hEq⟩
  have hH20_zero : evalStrong eq H20Homog = 0 := by
    have hev := congrArg (MvPolynomial.eval (Function.uncurry fun v c => (H20Homog v c : K))) hEq
    rw [eval_cayleyPoly_K, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_pow,
      eval_Fh_K_H20, zero_pow (by omega), mul_zero] at hev
    have hev' : ((evalStrong eq H20Homog : ℤ) : K) = 0 := by
      rw [← evalStrong_intCast (R := K) eq H20Homog]; exact hev
    exact Int.cast_eq_zero.1 hev'
  have h_un : ∀ P : Placement ℤ, evalF P ≠ 0 → evalStrong eq (lift1Z P) ≠ 0 := by
    intro P hFP h0
    have hev := congrArg (MvPolynomial.eval (Function.uncurry fun v c => (lift1Z P v c : K))) hEq
    rw [eval_cayleyPoly_K, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_pow,
      eval_Fh_K_lift1Z] at hev
    have hleft : evalStrong eq (fun v c => (lift1Z P v c : K)) = 0 := by
      rw [evalStrong_intCast (R := K), h0, Int.cast_zero]
    rw [hleft] at hev
    have hFPK : ((evalF P : ℤ) : K) ≠ 0 := fun h => hFP (Int.cast_eq_zero.1 h)
    exact mul_ne_zero hc (pow_ne_zero k hFPK) hev.symm
  exact no_single_strong_equation_Z eq h_un hH20_zero

/-- **Corollary 3 (Homogeneous product non-factorizability, using Lemma 5.1)**:
    Over ANY field `K` of characteristic 0 (in particular `ℂ` and `ℝ`), `c · (F^h)^k` (`c ≠ 0, k ≥ 1`)
    cannot be written as a finite product of Grassmann–Cayley expressions `∏ i, cayleyPoly_K K (eqs i)`. -/
theorem no_cayley_product_factorization_Fh (K : Type*) [Field K] [CharZero K] :
    ¬ ∃ (r : ℕ) (eqs : Fin r → StrongEq) (c : K) (k : ℕ),
      c ≠ 0 ∧ 1 ≤ k ∧
      (∏ i : Fin r, cayleyPoly_K K (eqs i)) = MvPolynomial.C c * (Fh_K K) ^ k := by
  rintro ⟨r, eqs, c, k, hc, hk, hprod⟩
  have hprime : Prime (Fh_K K) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.1 (Fh_K_irreducible K)
  have hdvd_prod : Fh_K K ∣ ∏ i : Fin r, cayleyPoly_K K (eqs i) := by
    rw [hprod]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    refine ⟨MvPolynomial.C c * (Fh_K K) ^ m, ?_⟩
    rw [pow_succ]; ring
  obtain ⟨j, _, hFh_dvd⟩ := hprime.dvd_finsetProd_iff _ |>.1 hdvd_prod
  have hcj_dvd : cayleyPoly_K K (eqs j) ∣ MvPolynomial.C c * (Fh_K K) ^ k := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  -- `eqs j` vanishes at `H20Homog` (since `Fh_K K ∣ cayleyPoly_K K (eqs j)`)
  have hH20_zero : evalStrong (eqs j) H20Homog = 0 := by
    rcases hFh_dvd with ⟨qpoly, hqpoly⟩
    have hev := congrArg (MvPolynomial.eval (Function.uncurry fun v c => (H20Homog v c : K))) hqpoly
    rw [eval_cayleyPoly_K, MvPolynomial.eval_mul, eval_Fh_K_H20, zero_mul] at hev
    have hev' : ((evalStrong (eqs j) H20Homog : ℤ) : K) = 0 := by
      rw [← evalStrong_intCast (R := K) (eqs j) H20Homog]; exact hev
    exact Int.cast_eq_zero.1 hev'
  -- `eqs j` is nonvanishing on every unstressed integer placement `P`
  have h_un : ∀ P : Placement ℤ, evalF P ≠ 0 → evalStrong (eqs j) (lift1Z P) ≠ 0 := by
    intro P hFP h0
    rcases hcj_dvd with ⟨qpoly, hqpoly⟩
    have hev := congrArg (MvPolynomial.eval (Function.uncurry fun v c => (lift1Z P v c : K))) hqpoly
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_pow, eval_Fh_K_lift1Z,
      MvPolynomial.eval_mul, eval_cayleyPoly_K] at hev
    have hleft : evalStrong (eqs j) (fun v c => (lift1Z P v c : K)) = 0 := by
      rw [evalStrong_intCast (R := K), h0, Int.cast_zero]
    rw [hleft, zero_mul] at hev
    have hFPK : ((evalF P : ℤ) : K) ≠ 0 := fun h => hFP (Int.cast_eq_zero.1 h)
    exact mul_ne_zero hc (pow_ne_zero k hFPK) hev
  exact no_single_strong_equation_Z (eqs j) h_un hH20_zero

/-- **Corollary 2' (No exact or radical Cayley factorization of `F`, independent of Lemma 5.1)**. -/
theorem no_cayley_factorization_F (K : Type*) [Field K] [CharZero K] :
    ¬ ∃ (eq : StrongEq) (c : K) (k : ℕ),
      c ≠ 0 ∧ 1 ≤ k ∧ cayleyPolyAff_K K eq = MvPolynomial.C c * (F_K K) ^ k := by
  rintro ⟨eq, c, k, hc, hk, hEq⟩
  have hH20_zero : evalStrong eq H20Homog = 0 := by
    rw [← eval_cayleyPolyAff_K_P20_iff (K := K)]
    have hev := congrArg (MvPolynomial.eval (coordVec fun v =>
      if v = 0 then ((x20_num : K) / (D20 : K), (y20_num : K) / (D20 : K))
      else (((P_with0 0 0 v).1 : K), ((P_with0 0 0 v).2 : K)))) hEq
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_pow, eval_F_K_P20,
      zero_pow (by omega), mul_zero] at hev
    exact hev
  have h_un : ∀ P : Placement ℤ, evalF P ≠ 0 → evalStrong eq (lift1Z P) ≠ 0 := by
    intro P hFP h0
    have hev := congrArg (MvPolynomial.eval (coordVec fun v => (((P v).1 : K), ((P v).2 : K)))) hEq
    rw [eval_cayleyPolyAff_K, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_pow,
      eval_F_K_cast] at hev
    have hleft : evalStrong eq (fun v => ![((P v).1 : K), ((P v).2 : K), 1]) = 0 := by
      have heq : (fun v : V => ![((P v).1 : K), ((P v).2 : K), 1]) =
          fun v c => ((lift1Z P v c : ℤ) : K) := by
        funext v c; fin_cases c <;> simp [lift1Z]
      rw [heq, evalStrong_intCast (R := K), h0, Int.cast_zero]
    rw [hleft] at hev
    have hFPK : ((evalF P : ℤ) : K) ≠ 0 := fun h => hFP (Int.cast_eq_zero.1 h)
    exact mul_ne_zero hc (pow_ne_zero k hFPK) hev.symm
  exact no_single_strong_equation_Z eq h_un hH20_zero

/-- **Corollary 3' (Affine product non-factorizability, using Lemma 5.1)**:
    Over ANY field `K` of characteristic 0, `c · F^k` (`c ≠ 0, k ≥ 1`) cannot be written as a
    finite product of affine Cayley expressions `∏ i, cayleyPolyAff_K K (eqs i)`. -/
theorem no_cayley_product_factorization_F (K : Type*) [Field K] [CharZero K] :
    ¬ ∃ (r : ℕ) (eqs : Fin r → StrongEq) (c : K) (k : ℕ),
      c ≠ 0 ∧ 1 ≤ k ∧
      (∏ i : Fin r, cayleyPolyAff_K K (eqs i)) = MvPolynomial.C c * (F_K K) ^ k := by
  rintro ⟨r, eqs, c, k, hc, hk, hprod⟩
  have hprime : Prime (F_K K) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.1 (F_K_irreducible K)
  have hdvd_prod : F_K K ∣ ∏ i : Fin r, cayleyPolyAff_K K (eqs i) := by
    rw [hprod]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    refine ⟨MvPolynomial.C c * (F_K K) ^ m, ?_⟩
    rw [pow_succ]; ring
  obtain ⟨j, _, hF_dvd⟩ := hprime.dvd_finsetProd_iff _ |>.1 hdvd_prod
  have hcj_dvd : cayleyPolyAff_K K (eqs j) ∣ MvPolynomial.C c * (F_K K) ^ k := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hH20_zero : evalStrong (eqs j) H20Homog = 0 := by
    rw [← eval_cayleyPolyAff_K_P20_iff (K := K)]
    rcases hF_dvd with ⟨qpoly, hqpoly⟩
    have hev := congrArg (MvPolynomial.eval (coordVec fun v =>
      if v = 0 then ((x20_num : K) / (D20 : K), (y20_num : K) / (D20 : K))
      else (((P_with0 0 0 v).1 : K), ((P_with0 0 0 v).2 : K)))) hqpoly
    rw [MvPolynomial.eval_mul, eval_F_K_P20, zero_mul] at hev
    exact hev
  have h_un : ∀ P : Placement ℤ, evalF P ≠ 0 → evalStrong (eqs j) (lift1Z P) ≠ 0 := by
    intro P hFP h0
    rcases hcj_dvd with ⟨qpoly, hqpoly⟩
    have hev := congrArg (MvPolynomial.eval (coordVec fun v => (((P v).1 : K), ((P v).2 : K)))) hqpoly
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_pow, eval_F_K_cast,
      MvPolynomial.eval_mul, eval_cayleyPolyAff_K] at hev
    have hleft : evalStrong (eqs j) (fun v => ![((P v).1 : K), ((P v).2 : K), 1]) = 0 := by
      have heq : (fun v : V => ![((P v).1 : K), ((P v).2 : K), 1]) =
          fun v c => ((lift1Z P v c : ℤ) : K) := by
        funext v c; fin_cases c <;> simp [lift1Z]
      rw [heq, evalStrong_intCast (R := K), h0, Int.cast_zero]
    rw [hleft, zero_mul] at hev
    have hFPK : ((evalF P : ℤ) : K) ≠ 0 := fun h => hFP (Int.cast_eq_zero.1 h)
    exact mul_ne_zero hc (pow_ne_zero k hFPK) hev
  exact no_single_strong_equation_Z (eqs j) h_un hH20_zero

/-- Master bundle for the non-existence of a single strong equation and Cayley factorization. -/
theorem no_single_equation_master :
    (∀ eq : StrongEq, (∀ P : Placement ℝ, evalF P ≠ 0 → ¬ eq.satisfies P) →
      ¬ eq.satisfies (P_family 20)) ∧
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
    no_single_strong_equation_for_stress_locus.1,
    no_single_strong_equation_for_stress_locus.2.1,
    no_single_strong_equation_for_stress_locus.2.2,
    fun K _ _ => ⟨no_cayley_factorization_Fh K, no_cayley_product_factorization_Fh K,
      no_cayley_factorization_F K, no_cayley_product_factorization_F K⟩⟩

end Karpenkov.NoSingleEquation
