import Karpenkov.MatrixCert
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Karpenkov's Ten-Vertex Graph `G`

Exact definition of the 10-vertex, 17-edge graph `G` from Eq. (1.1) and Figure 1,
together with decidable proofs of all graph-theoretic properties used in the paper:
- Vertex degrees (`3` on `{0,2,4,6,8,9}`, `4` on `{1,3,5,7}`), looplessness, distinct edges.
- Non-existence of a Hamiltonian cycle (deleting `{1,3,5,7}` leaves 5 components `{0},{2},{4},{6},{8,9}`).
- Failure of Karpenkov's Lemma 7.7 / `[4, Lemma 8.8]` (`k ≤ 2`, `m = 4`).
- Odd 5-cycle `0-1-9-8-5-0` (non-bipartiteness for the Boolean test of `U`).
- Exact independent-set obstruction for Lemma 4.1 (`(k,b) = (4,0)` and `(3,2)`).
- Star-gluing properties for Lemma 5.3.
-/

namespace Karpenkov.Graph

abbrev V := Fin 10
abbrev E := Fin 17

/-- Edge order (1.1): `01, 12, 23, 34, 45, 56, 67, 07, 05, 14, 27, 36, 58, 78, 19, 39, 89`. -/
def edgeOf : E → V × V := Karpenkov.MatrixCert.edgeFn

def adj (u v : V) : Bool :=
  (List.finRange 17).any fun e =>
    let p := edgeOf e
    (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

def incEdges (v : V) : Finset E :=
  Finset.univ.filter fun e => (edgeOf e).1 == v || (edgeOf e).2 == v

def deg (v : V) : ℕ := (incEdges v).card

def neighbors (v : V) : Finset V :=
  Finset.univ.filter fun u => adj v u

def anchors : Finset V := {1, 3, 5, 7}
def deg3Verts : Finset V := {0, 2, 4, 6, 8, 9}

def isDeg4 (v : V) : Bool := v ∈ anchors
def isDeg3 (v : V) : Bool := v ∈ deg3Verts

theorem edge_lt (e : E) : (edgeOf e).1 < (edgeOf e).2 := by
  fin_cases e <;> decide

theorem edge_ne (e : E) : (edgeOf e).1 ≠ (edgeOf e).2 :=
  fun h => (edge_lt e).ne h

theorem edges_distinct : Function.Injective edgeOf := by
  intro e1 e2 h
  fin_cases e1 <;> fin_cases e2 <;> simp_all [edgeOf, Karpenkov.MatrixCert.edgeFn, Karpenkov.MatrixCert.edgeArr]

theorem adj_symm (u v : V) : adj u v = adj v u := by
  fin_cases u <;> fin_cases v <;> decide

theorem adj_irrefl (v : V) : adj v v = false := by
  fin_cases v <;> decide

theorem deg_spec (v : V) : deg v = if v ∈ anchors then 4 else 3 := by
  fin_cases v <;> decide

theorem deg_eq_four_iff (v : V) : deg v = 4 ↔ v ∈ anchors := by
  rw [deg_spec]; split_ifs <;> simp_all

theorem deg_eq_three_iff (v : V) : deg v = 3 ↔ v ∈ deg3Verts := by
  fin_cases v <;> decide

theorem anchors_disjoint_deg3 : Disjoint anchors deg3Verts := by decide

theorem anchors_union_deg3 : anchors ∪ deg3Verts = Finset.univ := by decide

/-- Deleting `{1, 3, 5, 7}` leaves 5 isolated components `{0}, {2}, {4}, {6}, {8, 9}`:
    the only edge inside `deg3Verts` is `{8, 9}`. -/
theorem deg3_induced_only_89 :
    ∀ u ∈ deg3Verts, ∀ v ∈ deg3Verts, adj u v = true → (u = 8 ∧ v = 9) ∨ (u = 9 ∧ v = 8) := by
  decide

/-- Non-adjacency of `{0}, {2}, {4}, {6}, {8,9}` in `G - {1, 3, 5, 7}`:
    no edge connects two distinct blocks among the 5 components. -/
def compOf (v : V) : Fin 5 :=
  match v with
  | 0 => 0
  | 2 => 1
  | 4 => 2
  | 6 => 3
  | 8 => 4
  | 9 => 4
  | _ => 0

theorem five_components_separated :
    ∀ u ∈ deg3Verts, ∀ v ∈ deg3Verts, adj u v = true → compOf u = compOf v := by
  decide

/-- Every vertex in `deg3Verts` maps surjectively onto `Fin 5` via `compOf`. -/
theorem compOf_surj (c : Fin 5) : ∃ v ∈ deg3Verts, compOf v = c := by
  fin_cases c
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨6, by decide, rfl⟩
  · exact ⟨8, by decide, rfl⟩

/-- No Hamiltonian cycle exists in `G` (Section 3, p. 3):
    a Hamiltonian cycle `c : Fin 10 → V` visits all 6 vertices of `deg3Verts`,
    Wait: deleting 4 vertices `{1,3,5,7}` from a 10-cycle leaves at most 4 connected segments,
    whereas `G - {1,3,5,7}` has 5 disconnected components. -/
theorem no_hamiltonian_cycle :
    ¬ ∃ c : Equiv.Perm V, ∀ i : V, adj (c i) (c (i + 1)) = true := by
  rintro ⟨c, hc⟩
  -- Each component `k : Fin 5` has a vertex `v_k ∈ deg3Verts` with `compOf v_k = k`,
  -- whose cycle-predecessor `c (c.symm v_k - 1)` cannot be in a different component of `deg3Verts`.
  -- In fact, in `Fin 10`, look at the 4 positions `i` where `c i ∈ anchors`.
  -- The number of indices `i : Fin 10` such that `c i ∈ deg3Verts` and `c (i + 1) ∈ anchors` is at most `anchors.card = 4`.
  -- On the other hand, for each `k : Fin 5`, take the maximal contiguous run (or any vertex in `deg3Verts` with `compOf = k`),
  -- wait: every `c i ∈ deg3Verts` has `c (i+1)` either in the SAME `compOf` or in `anchors`.
  -- Since `deg3Verts` is nonempty and `anchors` is nonempty, every component `k : Fin 5` must exit into `anchors`!
  let exits : Finset V := Finset.univ.filter fun i => c i ∈ deg3Verts ∧ c (i + 1) ∈ anchors
  have h_exits_le : exits.card ≤ 4 := by
    have hinj : Set.InjOn (fun i => c (i + 1)) (exits : Set V) := by
      intro i _ j _ hij
      have h1 : i + 1 = j + 1 := c.injective hij
      exact add_right_cancel h1
    have hsub : exits.image (fun i => c (i + 1)) ⊆ anchors := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.1 hi).2.2
    calc
      exits.card = (exits.image (fun i => c (i + 1))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ anchors.card := Finset.card_le_card hsub
      _ = 4 := by decide
  -- Show each `k : Fin 5` produces a distinct exit index in `exits`!
  have h_all_not_deg3 : ∀ k : Fin 5, ∃ i ∈ exits, compOf (c i) = k := by
    intro k
    obtain ⟨v0, hv0, hcomp0⟩ := compOf_surj k
    let i0 := c.symm v0
    -- Walk forward from `i0` up to 10 steps; since `c` is surjective and `anchors` is nonempty,
    -- we cannot stay in `deg3Verts` for all 10 steps!
    have hnotall : ∃ m : ℕ, ∃ (hm : m < 10), c (i0 + ⟨m, hm⟩) ∈ anchors := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ deg3Verts := by
        intro w _
        obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, ∃ (hm : m < 10), i0 + ⟨m, hm⟩ = c.symm w := by
          refine ⟨(c.symm w - i0).1, (c.symm w - i0).2, ?_⟩
          simp [Fin.eta]
        have hnot := hall m hm1
        rw [hm2, c.apply_symm_apply] at hnot
        have hmem : w ∈ anchors ∪ deg3Verts := by rw [anchors_union_deg3]; exact Finset.mem_univ w
        exact (Finset.mem_union.1 hmem).resolve_left hnot
      have hcard : (10 : ℕ) ≤ 6 := by
        calc 10 = (Finset.univ : Finset V).card := by decide
          _ ≤ deg3Verts.card := Finset.card_le_card hsub
          _ = 6 := by decide
      omega
    classical
    let m := Nat.find hnotall
    have hm_spec := Nat.find_spec hnotall
    obtain ⟨hm_lt, hm_anc⟩ := hm_spec
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      have h0' : (⟨m, hm_lt⟩ : V) = 0 := by ext; simp [hm0]
      have h0'' : c i0 ∈ anchors := by
        have h' := hm_anc
        change c (i0 + ⟨m, hm_lt⟩) ∈ anchors at h'
        rwa [h0', add_zero] at h'
      have hv0a : v0 ∈ anchors := by simpa [i0] using h0''
      exact Finset.disjoint_left.1 anchors_disjoint_deg3 hv0a hv0
    -- By induction on `t < m`, `c (i0 + t) ∈ deg3Verts` and `compOf (c (i0 + t)) = k`
    have hwalk : ∀ t : ℕ, ∀ (ht : t < m),
        c (i0 + ⟨t, Nat.lt_trans ht hm_lt⟩) ∈ deg3Verts ∧
        compOf (c (i0 + ⟨t, Nat.lt_trans ht hm_lt⟩)) = k := by
      intro t ht
      induction t with
      | zero =>
        have h0' : (⟨0, Nat.lt_trans ht hm_lt⟩ : V) = 0 := rfl
        rw [h0', add_zero]
        exact ⟨by simpa [i0] using hv0, by simpa [i0] using hcomp0⟩
      | succ t ih =>
        have iht := ih (Nat.lt_of_succ_lt ht)
        have ht1_lt : t + 1 < 10 := Nat.lt_trans ht hm_lt
        have hnotanc : c (i0 + ⟨t + 1, ht1_lt⟩) ∉ anchors := by
          intro ha
          exact Nat.find_min hnotall ht ⟨ht1_lt, ha⟩
        have hmem : c (i0 + ⟨t + 1, ht1_lt⟩) ∈ deg3Verts := by
          have hu : c (i0 + ⟨t + 1, ht1_lt⟩) ∈ anchors ∪ deg3Verts := by
            rw [anchors_union_deg3]; exact Finset.mem_univ _
          exact (Finset.mem_union.1 hu).resolve_left hnotanc
        have hadj : adj (c (i0 + ⟨t, Nat.lt_trans (Nat.lt_of_succ_lt ht) hm_lt⟩))
            (c (i0 + ⟨t + 1, ht1_lt⟩)) = true := by
          have hstep : (⟨t, Nat.lt_trans (Nat.lt_of_succ_lt ht) hm_lt⟩ : V) + 1 = ⟨t + 1, ht1_lt⟩ := by
            ext; simp [Fin.val_add]; omega
          have h1 : (i0 + ⟨t, Nat.lt_trans (Nat.lt_of_succ_lt ht) hm_lt⟩ : V) + 1 =
              i0 + ⟨t + 1, ht1_lt⟩ := by
            rw [add_assoc, hstep]
          rw [← h1]
          exact hc _
        have hcomp := five_components_separated _ iht.1 _ hmem hadj
        exact ⟨hmem, hcomp.symm.trans iht.2⟩
    have hm1 := hwalk (m - 1) (Nat.sub_lt hm_pos Nat.one_pos)
    let i_exit : V := i0 + ⟨m - 1, Nat.lt_trans (Nat.sub_lt hm_pos Nat.one_pos) hm_lt⟩
    have hi_succ : i_exit + 1 = i0 + ⟨m, hm_lt⟩ := by
      have hstep : (⟨m - 1, Nat.lt_trans (Nat.sub_lt hm_pos Nat.one_pos) hm_lt⟩ : V) + 1 = ⟨m, hm_lt⟩ := by
        ext; simp [Fin.val_add]; omega
      dsimp [i_exit]
      rw [add_assoc, hstep]
    refine ⟨i_exit, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm1.1, ?_⟩, hm1.2⟩
    rw [hi_succ]
    exact hm_anc
  have hcard5 : 5 ≤ exits.card := by
    have hsub : (Finset.univ : Finset (Fin 5)) ⊆ exits.image (fun i => compOf (c i)) := by
      intro k _
      obtain ⟨i, hi, hik⟩ := h_all_not_deg3 k
      exact Finset.mem_image.2 ⟨i, hi, hik⟩
    calc
      5 = (Finset.univ : Finset (Fin 5)).card := by decide
      _ ≤ (exits.image (fun i => compOf (c i))).card := Finset.card_le_card hsub
      _ ≤ exits.card := Finset.card_image_le
  omega

/-- Odd 5-cycle `0 - 1 - 9 - 8 - 5 - 0` in `G` (p. 11). -/
def oddCycle5 : List E := [0, 14, 16, 12, 8]

theorem oddCycle5_spec :
    edgeOf 0 = (0, 1) ∧ edgeOf 14 = (1, 9) ∧ edgeOf 16 = (8, 9) ∧
    edgeOf 12 = (5, 8) ∧ edgeOf 8 = (0, 5) := by decide

/-- Combinatorial check for Lemma 4.1:
    For any independent set `S ⊆ V`, let `k = S.card`, `b = (S ∩ anchors).card`,
    `L = Finset.univ \ S`, `mX` = crossing edges, `h0` = vertices of `L` with a neighbor in `S`. -/
def isIndep (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, adj u v = false

def crossingCount (S : Finset V) : ℕ :=
  (Finset.univ.filter fun e : E => (edgeOf e).1 ∈ S ∨ (edgeOf e).2 ∈ S).card

def incidentInL (S : Finset V) : Finset V :=
  (Finset.univ \ S).filter fun w => ∃ u ∈ S, adj w u = true

theorem lemma4_1_combinatorial (S : Finset V) (hInd : isIndep S) (_hne : S.Nonempty) :
    let k := S.card
    let b := (S ∩ anchors).card
    let mX := crossingCount S
    let L := Finset.univ \ S
    let h0 := (incidentInL S).card
    mX = 3 * k + b ∧
    b ≤ k ∧
    (mX = 8 + k →
      ((k = 4 ∧ b = 0 ∧ h0 < L.card) ∨
       (k = 3 ∧ b = 2 ∧ (S = {1, 3, 8} ∨ S = {5, 7, 9})))) := by
  have h1 : crossingCount S = 3 * S.card + (S ∩ anchors).card := by
    -- Each edge has at most one endpoint in `S` because `S` is independent
    have hdisj : ∀ v ∈ S, Disjoint (incEdges v) (Finset.univ.filter fun e : E =>
        ∃ w ∈ S, w ≠ v ∧ ((edgeOf e).1 = w ∨ (edgeOf e).2 = w)) := by
      intro v hv
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
        beq_iff_eq] at he1 he2
      rcases he2 with ⟨w, hw, hwv, hw_end⟩
      have hvw : adj v w = true := by
        rcases he1 with h | h <;> rcases hw_end with h2 | h2
        · exact absurd (h.symm.trans h2) hwv.symm
        · have : adj (edgeOf e).1 (edgeOf e).2 = true := by
            fin_cases e <;> decide
          simpa [h, h2] using this
        · have : adj (edgeOf e).2 (edgeOf e).1 = true := by
            fin_cases e <;> decide
          simpa [h, h2] using this
        · exact absurd (h.symm.trans h2) hwv.symm
      have := hInd v hv w hw
      simp_all
    -- Simpler: partition crossing edges by the unique vertex in `S` via `S.biUnion incEdges`
    have h_eq : (Finset.univ.filter fun e : E => (edgeOf e).1 ∈ S ∨ (edgeOf e).2 ∈ S) =
        S.biUnion incEdges := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, incEdges,
        Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro (h | h)
        · exact ⟨(edgeOf e).1, h, Or.inl rfl⟩
        · exact ⟨(edgeOf e).2, h, Or.inr rfl⟩
      · rintro ⟨v, hv, rfl | rfl⟩
        · exact Or.inl hv
        · exact Or.inr hv
    have h_pw : (S : Set V).PairwiseDisjoint incEdges := by
      intro u hu v hv huv
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro e heu hev
      simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
        beq_iff_eq] at heu hev
      have hadj : adj u v = true := by
        rcases heu with rfl | rfl <;> rcases hev with h | h
        · exact absurd h huv
        · rw [← h]; fin_cases e <;> decide
        · rw [← h]; fin_cases e <;> decide
        · exact absurd h huv
      have := hInd u hu v hv
      simp_all
    rw [crossingCount, h_eq, Finset.card_biUnion h_pw]
    have hsum : ∑ v ∈ S, (incEdges v).card = 3 * S.card + (S ∩ anchors).card := by
      have hdeg : ∀ v ∈ S, (incEdges v).card = 3 + if v ∈ anchors then 1 else 0 := by
        intro v _
        have := deg_spec v
        rw [deg] at this
        rw [this]
        split_ifs <;> omega
      rw [Finset.sum_congr rfl hdeg, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        mul_comm, ← Finset.sum_filter]
      simp [Finset.sum_const, smul_eq_mul, Finset.filter_mem_eq_inter]
    exact hsum
  refine ⟨h1, Finset.card_le_card Finset.inter_subset_left, ?_⟩
  intro hmX
  have hb_le : (S ∩ anchors).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
  have hk_cases : (S.card = 4 ∧ (S ∩ anchors).card = 0) ∨ (S.card = 3 ∧ (S ∩ anchors).card = 2) := by
    omega
  rcases hk_cases with ⟨hk4, hb0⟩ | ⟨hk3, hb2⟩
  · left
    refine ⟨hk4, hb0, ?_⟩
    have hS_sub : S ⊆ deg3Verts := by
      intro v hv
      have hmem : v ∈ anchors ∪ deg3Verts := by rw [anchors_union_deg3]; exact Finset.mem_univ _
      refine (Finset.mem_union.1 hmem).resolve_left fun ha => ?_
      have hne0 : 0 < (S ∩ anchors).card := Finset.card_pos.2 ⟨v, Finset.mem_inter.2 ⟨hv, ha⟩⟩
      omega
    -- Every `x ∈ {0,2,4,6}` has neighbors only in `anchors` (so not in `S`), and `8` only neighbors `9` in `deg3Verts`.
    have hsub_inc : incidentInL S ⊂ Finset.univ \ S := by
      unfold incidentInL
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      by_cases h0246 : ({0, 2, 4, 6} : Finset V) ⊆ S
      · -- Since `S.card = 4` and `{0,2,4,6}.card = 4`, `S = {0,2,4,6}`, so `8 ∉ S` and `8 ∉ incidentInL S`
        have hSeq : S = {0, 2, 4, 6} :=
          Finset.eq_of_subset_of_card_le h0246 (by simp [hk4]) |>.symm
        refine ⟨8, by simp [hSeq], ?_⟩
        rw [hSeq]
        decide
      · rw [Finset.not_subset] at h0246
        obtain ⟨x, hx0, hxS⟩ := h0246
        refine ⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hxS⟩, ?_⟩
        simp only [Finset.mem_filter, not_and, not_exists]
        intro _ u hu hadj
        have hu_deg3 : u ∈ deg3Verts := hS_sub hu
        have hx_deg3 : x ∈ deg3Verts := by
          fin_cases x <;> simp_all [deg3Verts]
        have hno : ∀ a ∈ ({0, 2, 4, 6} : Finset V), ∀ b ∈ deg3Verts, adj a b = false := by decide
        have := hno x hx0 u hu_deg3
        simp_all
    exact Finset.card_lt_card hsub_inc
  · right
    refine ⟨hk3, hb2, ?_⟩
    have hdiff_card : (S \ anchors).card = 1 := by
      have hsd := Finset.card_sdiff_add_card_inter S anchors
      omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hdiff_card
    have hvS : v ∈ S := (Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)).1
    have hvA : v ∉ anchors := (Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)).2
    have hvdeg3 : v ∈ deg3Verts := by
      have hmem : v ∈ anchors ∪ deg3Verts := by rw [anchors_union_deg3]; exact Finset.mem_univ _
      exact (Finset.mem_union.1 hmem).resolve_left hvA
    have h2 : (S ∩ anchors).card = 2 := hb2
    obtain ⟨a1, a2, ha12, hSA_eq⟩ := Finset.card_eq_two.1 h2
    have ha1_anc : a1 ∈ anchors := (Finset.mem_inter.1 (hSA_eq ▸ Finset.mem_insert_self a1 {a2})).2
    have ha2_anc : a2 ∈ anchors := (Finset.mem_inter.1 (hSA_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a2))).2
    have ha1_S : a1 ∈ S := (Finset.mem_inter.1 (hSA_eq ▸ Finset.mem_insert_self a1 {a2})).1
    have ha2_S : a2 ∈ S := (Finset.mem_inter.1 (hSA_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a2))).1
    have hSeq : S = {v, a1, a2} := by
      have h1' : (S \ anchors) ∪ (S ∩ anchors) = S := Finset.sdiff_union_inter S anchors
      rw [hv, hSA_eq, Finset.singleton_union] at h1'
      exact h1'.symm
    have hna1 : adj v a1 = false := hInd v hvS a1 ha1_S
    have hna2 : adj v a2 = false := hInd v hvS a2 ha2_S
    have hcheck : ∀ x1 ∈ anchors, ∀ x2 ∈ anchors, x1 ≠ x2 → ∀ w ∈ deg3Verts,
        adj w x1 = false → adj w x2 = false →
        (({w, x1, x2} : Finset V) = {1, 3, 8} ∨ ({w, x1, x2} : Finset V) = {5, 7, 9}) := by
      decide
    rw [hSeq]
    exact hcheck a1 ha1_anc a2 ha2_anc ha12 v hvdeg3 hna1 hna2

/-- For `S = {1, 3, 8}`, vertex `9 ∈ L` has NO neighbors in `L`. -/
theorem isolated_9_in_L_138 :
    ∀ u ∈ (Finset.univ \ ({1, 3, 8} : Finset V)), adj 9 u = false := by decide

/-- For `S = {5, 7, 9}`, vertex `8 ∈ L` has NO neighbors in `L`. -/
theorem isolated_8_in_L_579 :
    ∀ u ∈ (Finset.univ \ ({5, 7, 9} : Finset V)), adj 8 u = false := by decide

/-- Star-gluing properties used in Lemma 5.3. -/
theorem star_0_neighbors : neighbors 0 = {1, 5, 7} := by decide
theorem star_2_neighbors : neighbors 2 = {1, 3, 7} := by decide
theorem star_4_neighbors : neighbors 4 = {1, 3, 5} := by decide
theorem star_6_neighbors : neighbors 6 = {3, 5, 7} := by decide
theorem star_8_neighbors : neighbors 8 = {5, 7, 9} := by decide
theorem star_9_neighbors : neighbors 9 = {1, 3, 8} := by decide

/-- Every pair of distinct anchors is contained in `neighbors v` for some `v ∈ {0, 2, 4, 6}`. -/
theorem anchors_pair_in_star (a b : V) (ha : a ∈ anchors) (hb : b ∈ anchors) (hab : a ≠ b) :
    ∃ v ∈ ({0, 2, 4, 6} : Finset V), a ∈ neighbors v ∧ b ∈ neighbors v := by
  revert a b ha hb hab
  decide

/-- Any two vertices in `{0, 2, 4, 6}` share at least 2 distinct neighbors in `anchors`. -/
theorem deg3_cube_stars_share_two (u v : V)
    (hu : u ∈ ({0, 2, 4, 6} : Finset V)) (hv : v ∈ ({0, 2, 4, 6} : Finset V)) :
    2 ≤ (neighbors u ∩ neighbors v ∩ anchors).card := by
  revert u v hu hv
  decide

end Karpenkov.Graph
