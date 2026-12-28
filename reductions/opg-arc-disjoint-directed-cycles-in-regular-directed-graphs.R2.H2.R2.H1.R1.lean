import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2
import Mathlib

-- Reduction opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R2.H2.R2.H1.R1
-- Credit: @aasper03

/-
Eliminate the `k = 2` case of `R2.H2.R2.H1` and split the remaining `k ≥ 3` case by
the number of reciprocal pairs (digons):

- When `k = 2`, `(k + 1).choose 2 = 3`, so the hypotheses `1 ≤ digonCount` and
  `digonCount + 1 < 3` force a unique digon `{u, v}`. Removing both arcs of `{u, v}`
  leaves a balanced loopless digraph `A` with out-degree `2` at every vertex outside
  `{u, v}`. Since `|V| ≥ 5`, there exists `w ∉ {u, v}`. Extracting a directed cycle `c₁`
  from `A` and deleting its arcs yields a balanced loopless digraph `A'` where `w` still
  has out-degree at least `1`, so `A'` contains a second directed cycle `c₂`. Together
  with the 2-cycle `(u, v)`, this gives 3 arc-disjoint directed cycles.
- `H1`: residual case `3 ≤ k` with a single reciprocal pair (`ncard = 1`).
- `H2`: residual case `3 ≤ k` with at least two reciprocal pairs (`2 ≤ ncard`) and
  `ncard + 1 < (k + 1).choose 2`.
-/

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H1_R1

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
open Finset

private lemma finRotate_val {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    (finRotate m i).val = if i.val + 1 < m then i.val + 1 else 0 := by
  rcases m with _ | _ | m
  · omega
  · omega
  simp only [finRotate_apply]
  by_cases hi : i.val + 1 < m + 2
  · rw [if_pos hi]
    have hmod : (i + 1).val = (i.val + 1) % (m + 2) := by simp [Fin.val_add]
    rw [hmod, Nat.mod_eq_of_lt hi]
  · rw [if_neg hi]
    have hmod : (i + 1).val = (i.val + 1) % (m + 2) := by simp [Fin.val_add]
    rw [hmod, show i.val + 1 = m + 2 by omega, Nat.mod_self]

private theorem cycle_of_sequence {V : Type} [Fintype V] (G : Digraph V)
    (hloop : ∀ v, ¬ G.Adj v v) (f : ℕ → V) (hf : ∀ n, G.Adj (f n) (f (n + 1))) :
    ∃ d : ℕ, ∃ c : Fin d → V, IsDirectedCycle G c := by
  classical
  have hdup : ∃ d : ℕ, 1 ≤ d ∧ ∃ a : ℕ, f a = f (a + d) := by
    have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
    obtain ⟨i, j, hij, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card V + 1) => f i.val) hlt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨j.val - i.val, by omega, i.val, by rwa [show i.val + (j.val - i.val) = j.val by omega]⟩
    · exact ⟨i.val - j.val, by omega, j.val, by
        rw [show j.val + (i.val - j.val) = i.val by omega]; exact heq.symm⟩
  let d := Nat.find hdup
  obtain ⟨hd, a, ha⟩ := Nat.find_spec hdup
  have hd' : 2 ≤ d := by
    by_contra h
    have hOne : Nat.find hdup = 1 := by change ¬ 2 ≤ Nat.find hdup at h; omega
    rw [hOne] at ha
    exact hloop _ (ha ▸ hf a)
  refine ⟨d, fun i => f (a + i.val), hd', ?_, ?_⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · apply Nat.find_min hdup (show j.val - i.val < d by omega)
      refine ⟨by omega, a + i.val, ?_⟩
      rwa [show a + i.val + (j.val - i.val) = a + j.val by omega]
    · apply Nat.find_min hdup (show i.val - j.val < d by omega)
      refine ⟨by omega, a + j.val, ?_⟩
      rw [show a + j.val + (i.val - j.val) = a + i.val by omega]
      exact hij.symm
  · intro i
    change G.Adj (f (a + i.val)) (f (a + (finRotate d i).val))
    rw [finRotate_val hd' i]
    split_ifs with hi
    · rw [← Nat.add_assoc]
      exact hf (a + i.val)
    · have hLast : a + Nat.find hdup = (a + i.val) + 1 := by change a + d = _; omega
      rw [add_zero, ha, hLast]
      exact hf (a + i.val)

private theorem cycle_of_balanced {V : Type} [Fintype V] [DecidableEq V]
    (A : Digraph V) [DecidableRel A.Adj]
    (hloop : ∀ v, ¬ A.Adj v v)
    (hbal : ∀ v, (univ.filter fun w => A.Adj v w).card = (univ.filter fun w => A.Adj w v).card)
    (hne : ∃ a b, A.Adj a b) :
    ∃ d : ℕ, ∃ c : Fin d → V, IsDirectedCycle A c := by
  have step (v : V) (hv : (univ.filter fun w => A.Adj v w).Nonempty) :
      ∃ w, A.Adj v w ∧ (univ.filter fun u => A.Adj w u).Nonempty := by
    obtain ⟨w, hw⟩ := hv
    have hav : A.Adj v w := (mem_filter.mp hw).2
    have hinc : (univ.filter fun u => A.Adj u w).Nonempty := ⟨v, mem_filter.mpr ⟨mem_univ _, hav⟩⟩
    exact ⟨w, hav, card_pos.mp (by rw [hbal w]; exact card_pos.mpr hinc)⟩
  obtain ⟨a, b, hab⟩ := hne
  have ha : (univ.filter fun w => A.Adj a w).Nonempty := ⟨b, mem_filter.mpr ⟨mem_univ _, hab⟩⟩
  let seq : ℕ → { v : V // (univ.filter fun w => A.Adj v w).Nonempty } :=
    Nat.rec ⟨a, ha⟩ (fun _ cur =>
      ⟨(step cur.1 cur.2).choose, (step cur.1 cur.2).choose_spec.2⟩)
  exact cycle_of_sequence A hloop (fun n => (seq n).1)
    (fun n => (step (seq n).1 (seq n).2).choose_spec.1)

private theorem k2_single_digon {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v)
    (hout : ∀ v, (univ.filter fun w => G.Adj v w).card = 2)
    (hin : ∀ v, (univ.filter fun w => G.Adj w v).card = 2)
    (hcard : 5 ≤ Fintype.card V)
    (hdig : ∃ u v, G.Adj u v ∧ G.Adj v u)
    (huniq : ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard = 1) :
    ∃ (len : Fin ((2 + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
  classical
  obtain ⟨u, v, huv, hvu⟩ := hdig
  have huv_ne : u ≠ v := fun h => hloop u (h ▸ huv)
  have honly : ∀ x y, G.Adj x y → G.Adj y x → s(x, y) = s(u, v) := by
    intro x y hxy hyx
    let R : Set (Sym2 V) := {e | ∃ a b, e = s(a, b) ∧ G.Adj a b ∧ G.Adj b a}
    have hmem1 : s(u, v) ∈ R := ⟨u, v, rfl, huv, hvu⟩
    have hmem2 : s(x, y) ∈ R := ⟨x, y, rfl, hxy, hyx⟩
    have hsub : ({s(u, v), s(x, y)} : Set (Sym2 V)) ⊆ R := by
      intro e he; rcases he with rfl | rfl <;> assumption
    by_contra hne
    have htwo : ({s(u, v), s(x, y)} : Set (Sym2 V)).ncard = 2 := by
      rw [Set.ncard_pair (Ne.symm hne)]
    have hfin : R.Finite := Set.toFinite R
    have hle := Set.ncard_le_ncard hsub hfin
    have hR1 : R.ncard = 1 := huniq
    omega
  let A : Digraph V := { Adj := fun x y => G.Adj x y ∧ ¬ G.Adj y x }
  have hA_loop : ∀ x, ¬ A.Adj x x := fun x h => hloop x h.1
  have hA_bal : ∀ x, (univ.filter fun w => A.Adj x w).card = (univ.filter fun w => A.Adj w x).card := by
    intro x
    let O := univ.filter (G.Adj x)
    let I := univ.filter (fun w => G.Adj w x)
    have ho : (univ.filter fun w => A.Adj x w) = O \ I := by ext w; simp [A, O, I]
    have hi : (univ.filter fun w => A.Adj w x) = I \ O := by ext w; simp [A, O, I]
    rw [ho, hi]
    have hO := card_sdiff_add_card_inter O I
    have hI := card_sdiff_add_card_inter I O
    rw [inter_comm I O] at hI
    have hOc : O.card = 2 := hout x
    have hIc : I.card = 2 := hin x
    omega
  have hA_deg : ∀ w, w ≠ u → w ≠ v → (univ.filter fun y => A.Adj w y).card = 2 := by
    intro w hwu hwv
    have heq : (univ.filter fun y => A.Adj w y) = univ.filter (G.Adj w) := by
      ext y
      simp only [mem_filter, mem_univ, true_and, A, and_iff_left_iff_imp]
      intro hwy hyw
      have hsym := honly w y hwy hyw
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hwu h1
      · exact hwv h1
    rw [heq, hout w]
  have hex_w : ∃ w : V, w ≠ u ∧ w ≠ v := by
    have hsub : ({u, v} : Finset V).card ≤ 2 := card_le_two
    have hlt : ({u, v} : Finset V).card < (univ : Finset V).card := by
      simp only [card_univ]; omega
    obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card hlt
    exact ⟨w, by simpa [not_or] using hw⟩
  obtain ⟨w, hwu, hwv⟩ := hex_w
  have hw_deg : (univ.filter fun y => A.Adj w y).card = 2 := hA_deg w hwu hwv
  have hA_ne : ∃ a b, A.Adj a b := by
    obtain ⟨b, hb⟩ := card_pos.mp (by rw [hw_deg]; omega : 0 < (univ.filter fun y => A.Adj w y).card)
    exact ⟨w, b, (mem_filter.mp hb).2⟩
  obtain ⟨d1, c1, hc1⟩ := cycle_of_balanced A hA_loop hA_bal hA_ne
  let A' : Digraph V := { Adj := fun x y => A.Adj x y ∧ (x, y) ∉ arcSet c1 }
  have hA'_loop : ∀ x, ¬ A'.Adj x x := fun x h => hA_loop x h.1
  have hA'_out_card : ∀ x,
      (univ.filter fun y => A'.Adj x y).card + (if x ∈ Set.range c1 then 1 else 0) =
        (univ.filter fun y => A.Adj x y).card := by
    intro x
    by_cases hx : x ∈ Set.range c1
    · rw [if_pos hx]
      obtain ⟨i, rfl⟩ := hx
      have hmem : c1 (finRotate d1 i) ∈ univ.filter fun y => A.Adj (c1 i) y :=
        mem_filter.mpr ⟨mem_univ _, hc1.2.2 i⟩
      have hset : (univ.filter fun y => A'.Adj (c1 i) y) =
          (univ.filter fun y => A.Adj (c1 i) y).erase (c1 (finRotate d1 i)) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_erase, A', arcSet, Set.mem_range, Prod.mk.injEq, not_exists, not_and]
        constructor
        · rintro ⟨hay, hnot⟩
          exact ⟨fun heq => hnot i rfl heq.symm, hay⟩
        · rintro ⟨hne, hay⟩
          refine ⟨hay, ?_⟩
          intro j hj hyeq
          have : j = i := hc1.2.1 hj
          subst this
          exact hne hyeq.symm
      rw [hset, card_erase_add_one hmem]
    · rw [if_neg hx, add_zero]
      have hset : (univ.filter fun y => A'.Adj x y) = univ.filter fun y => A.Adj x y := by
        ext y
        simp only [mem_filter, mem_univ, true_and, A', arcSet, Set.mem_range, Prod.mk.injEq, not_exists, not_and, and_iff_left_iff_imp]
        intro _ j hj _
        exact hx ⟨j, hj⟩
      rw [hset]
  have hA'_in_card : ∀ x,
      (univ.filter fun y => A'.Adj y x).card + (if x ∈ Set.range c1 then 1 else 0) =
        (univ.filter fun y => A.Adj y x).card := by
    intro x
    by_cases hx : x ∈ Set.range c1
    · rw [if_pos hx]
      obtain ⟨i, rfl⟩ := hx
      have hsurj : Function.Surjective (finRotate d1) := (finRotate d1).surjective
      obtain ⟨i0, hi0⟩ := hsurj i
      have hmem : c1 i0 ∈ univ.filter fun y => A.Adj y (c1 i) :=
        mem_filter.mpr ⟨mem_univ _, hi0 ▸ hc1.2.2 i0⟩
      have hset : (univ.filter fun y => A'.Adj y (c1 i)) =
          (univ.filter fun y => A.Adj y (c1 i)).erase (c1 i0) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_erase, A', arcSet, Set.mem_range, Prod.mk.injEq, not_exists, not_and]
        constructor
        · rintro ⟨hay, hnot⟩
          exact ⟨fun heq => hnot i0 heq.symm (by rw [hi0]), hay⟩
        · rintro ⟨hne, hay⟩
          refine ⟨hay, ?_⟩
          intro j hyeq hj
          have hrot : finRotate d1 j = finRotate d1 i0 := hc1.2.1 (by rw [hi0]; exact hj)
          have hji : j = i0 := (finRotate d1).injective hrot
          subst hji
          exact hne hyeq.symm
      rw [hset, card_erase_add_one hmem]
    · rw [if_neg hx, add_zero]
      have hset : (univ.filter fun y => A'.Adj y x) = univ.filter fun y => A.Adj y x := by
        ext y
        simp only [mem_filter, mem_univ, true_and, A', arcSet, Set.mem_range, Prod.mk.injEq, not_exists, not_and, and_iff_left_iff_imp]
        intro _ j _ hj
        exact hx ⟨finRotate d1 j, hj⟩
      rw [hset]
  have hA'_bal : ∀ x, (univ.filter fun y => A'.Adj x y).card = (univ.filter fun y => A'.Adj y x).card := by
    intro x
    have ho := hA'_out_card x
    have hi := hA'_in_card x
    have hb := hA_bal x
    omega
  have hA'_ne : ∃ a b, A'.Adj a b := by
    have ho := hA'_out_card w
    have hpos : 0 < (univ.filter fun y => A'.Adj w y).card := by
      split_ifs at ho <;> omega
    obtain ⟨b, hb⟩ := card_pos.mp hpos
    exact ⟨w, b, (mem_filter.mp hb).2⟩
  obtain ⟨d2, c2, hc2⟩ := cycle_of_balanced A' hA'_loop hA'_bal hA'_ne
  let c0 : Fin 2 → V := ![u, v]
  have hc0 : IsDirectedCycle G c0 := by
    refine ⟨le_rfl, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [c0] at hij ⊢
      · exact (huv_ne hij).elim
      · exact (huv_ne hij.symm).elim
    · intro i
      fin_cases i
      · change G.Adj (c0 0) (c0 1); exact huv
      · change G.Adj (c0 1) (c0 0); exact hvu
  have hc0_arcs : ∀ p ∈ arcSet c0, G.Adj p.1 p.2 ∧ G.Adj p.2 p.1 := by
    rintro p ⟨i, rfl⟩
    fin_cases i
    · exact ⟨huv, hvu⟩
    · exact ⟨hvu, huv⟩
  have hc1_G : IsDirectedCycle G c1 := ⟨hc1.1, hc1.2.1, fun i => (hc1.2.2 i).1⟩
  have hc2_G : IsDirectedCycle G c2 := ⟨hc2.1, hc2.2.1, fun i => (hc2.2.2 i).1.1⟩
  have hdis01 : Disjoint (arcSet c0) (arcSet c1) := by
    rw [Set.disjoint_left]
    rintro p hp0 ⟨i, hi⟩
    have hsym := hc0_arcs p hp0
    have hnot : ¬ G.Adj p.2 p.1 := by
      have := (hc1.2.2 i).2
      rw [← hi]
      exact this
    exact hnot hsym.2
  have hdis02 : Disjoint (arcSet c0) (arcSet c2) := by
    rw [Set.disjoint_left]
    rintro p hp0 ⟨i, hi⟩
    have hsym := hc0_arcs p hp0
    have hnot : ¬ G.Adj p.2 p.1 := by
      have := (hc2.2.2 i).1.2
      rw [← hi]
      exact this
    exact hnot hsym.2
  have hdis12 : Disjoint (arcSet c1) (arcSet c2) := by
    rw [Set.disjoint_left]
    rintro p hp1 ⟨i, hi⟩
    have hnot : p ∉ arcSet c1 := by
      have := (hc2.2.2 i).2
      dsimp only at hi
      rwa [hi] at this
    exact hnot hp1
  let len : Fin 3 → ℕ := ![2, d1, d2]
  let cyc : ∀ j : Fin 3, Fin (len j) → V := fun j =>
    match j with
    | ⟨0, _⟩ => c0
    | ⟨1, _⟩ => c1
    | ⟨2, _⟩ => c2
  refine ⟨len, cyc, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact hc0
    · exact hc1_G
    · exact hc2_G
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdis01
    · exact hdis02
    · exact hdis01.symm
    · exact (hij rfl).elim
    · exact hdis12
    · exact hdis02.symm
    · exact hdis12.symm
    · exact (hij rfl).elim

/-- The residual case with degree `k ≥ 3` and exactly one reciprocal pair. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 3 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) → k + 3 ≤ Fintype.card V →
    ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard = 1 →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

/-- The residual case with degree `k ≥ 3` and at least two reciprocal pairs. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 3 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) → k + 3 ≤ Fintype.card V →
    2 ≤ ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard →
    ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard + 1 <
      (k + 1).choose 2 →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2.H1 := by
  intro h1 h2 V _ _ _ G _ k hk hloop hout hin hcard hdig hlt
  have hpos : 1 ≤ ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard := by
    obtain ⟨u, v, huv, hvu⟩ := hdig
    exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨s(u, v), u, v, rfl, huv, hvu⟩
  by_cases hk2 : k = 2
  · subst hk2
    have huniq : ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard = 1 := by
      have : (2 + 1).choose 2 = 3 := by decide
      omega
    exact k2_single_digon G hloop hout hin hcard hdig huniq
  · have hk3 : 3 ≤ k := by omega
    by_cases h1d : ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard = 1
    · exact h1 V G k hk3 hloop hout hin hcard h1d
    · exact h2 V G k hk3 hloop hout hin hcard (by omega) hlt

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H1_R1
