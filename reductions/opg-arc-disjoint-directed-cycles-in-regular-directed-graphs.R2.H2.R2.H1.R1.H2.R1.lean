import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H1_R1
import Mathlib

-- Reduction opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R2.H2.R2.H1.R1.H2.R1
-- Credit: @aasper03

/-
Eliminate the two-short case `d + 2 = (k + 1).choose 2` of `R2.H2.R2.H1.R1.H2`
(for all `k ≥ 3` and `|V| ≥ k + 3`), and split the residual case `d + 3 ≤ (k + 1).choose 2`
into `k = 3` and `k ≥ 4`:

- When `d = (k + 1).choose 2 - 2`, deleting all reciprocal arcs leaves a balanced loopless
  asymmetric digraph `A` with `outDeg_A(v) = k - deg_R(v)`. Since
  `∑ v, deg_R(v) = 2d = k² + k - 4 < k² + 2k - 3 = (k - 1)(k + 3) ≤ (k - 1)|V|`,
  some vertex `w` has `deg_R(w) ≤ k - 2`, hence `outDeg_A(w) ≥ 2`.
  Extracting a directed cycle `c₁` from `A` and deleting its arcs leaves a balanced loopless
  digraph `A'` where `w` still has `outDeg_{A'}(w) ≥ 1`, so `A'` contains a second directed
  cycle `c₂`. Together with the `d` reciprocal 2-cycles, this gives `d + 2 = (k + 1).choose 2`
  arc-disjoint directed cycles.
- `H1`: residual case `k = 3`, `2 ≤ d`, `d + 2 < 6` (so `d ∈ {2, 3}`).
- `H2`: residual case `4 ≤ k`, `2 ≤ d`, `d + 2 < (k + 1).choose 2`.
-/

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H1_R1_H2_R1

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

private theorem sum_rec_deg_le_two_mul_ncard {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) :
    (∑ v : V, (univ.filter fun w => G.Adj v w ∧ G.Adj w v).card) =
      2 * ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard := by
  classical
  let R : Set (Sym2 V) := {e | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u}
  let Rf : Finset (Sym2 V) := (Set.toFinite R).toFinset
  have hnc : R.ncard = Rf.card := by
    rw [Set.ncard_eq_toFinset_card R (Set.toFinite R)]
  rw [hnc]
  let P : Finset (V × V) := univ.filter fun p => G.Adj p.1 p.2 ∧ G.Adj p.2 p.1
  have hsum : (∑ v : V, (univ.filter fun w => G.Adj v w ∧ G.Adj w v).card) = P.card := by
    let fiber : V → Finset (V × V) := fun v =>
      (univ.filter fun w => G.Adj v w ∧ G.Adj w v).image (fun w => (v, w))
    have h1 : P = univ.biUnion fiber := by
      ext ⟨v, w⟩
      simp [P, fiber]
    have hdis : Set.PairwiseDisjoint ((univ : Finset V) : Set V) fiber := by
      intro x _ y _ hxy
      change Disjoint (fiber x) (fiber y)
      rw [Finset.disjoint_left]
      intro p hpx hpy
      simp only [fiber, mem_image] at hpx hpy
      rcases hpx with ⟨w1, _, rfl⟩
      rcases hpy with ⟨w2, _, h2⟩
      exact hxy (Prod.mk.inj h2).1.symm
    rw [h1, card_biUnion hdis]
    apply Finset.sum_congr rfl
    intro v _
    exact (card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
  rw [hsum]
  have hfiber : P.card = ∑ e ∈ Rf, (P.filter fun p => s(p.1, p.2) = e).card := by
    have hmaps : ∀ p ∈ P, s(p.1, p.2) ∈ Rf := by
      intro p hp
      simp only [P, mem_filter, mem_univ, true_and] at hp
      rw [Set.Finite.mem_toFinset]
      exact ⟨p.1, p.2, rfl, hp.1, hp.2⟩
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.card_eq_sum_ones]
  rw [hfiber]
  have heach : ∀ e ∈ Rf, (P.filter fun p => s(p.1, p.2) = e).card = 2 := by
    intro e he
    rw [Set.Finite.mem_toFinset] at he
    obtain ⟨u, v, rfl, huv, hvu⟩ := he
    have huv_ne : u ≠ v := fun h => hloop u (h ▸ huv)
    have hset : P.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [P, mem_filter, mem_univ, true_and, Sym2.eq_iff, mem_insert, mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨_, h | h⟩
        · exact Or.inl h
        · exact Or.inr h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨huv, hvu⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hvu, huv⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, card_pair]
    intro h
    exact huv_ne (Prod.mk.inj h).1
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]

private theorem two_short_case {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 3 ≤ k)
    (hloop : ∀ v, ¬ G.Adj v v)
    (hout : ∀ v, (univ.filter fun w => G.Adj v w).card = k)
    (hin : ∀ v, (univ.filter fun w => G.Adj w v).card = k)
    (hcard : k + 3 ≤ Fintype.card V)
    (htwo : ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard + 2 =
      (k + 1).choose 2) :
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
  classical
  let R : Set (Sym2 V) := {e | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u}
  let d : ℕ := R.ncard
  let Rf : Finset (Sym2 V) := (Set.toFinite R).toFinset
  have hd_eq : Rf.card = d := (Set.ncard_eq_toFinset_card R (Set.toFinite R)).symm
  -- Find a vertex w with at most k - 2 reciprocal neighbors
  have hsum_rec : (∑ v : V, (univ.filter fun w => G.Adj v w ∧ G.Adj w v).card) = 2 * d :=
    sum_rec_deg_le_two_mul_ncard G hloop
  have h2d_lt : 2 * d < (k - 1) * Fintype.card V := by
    have hch : 2 * (k + 1).choose 2 = (k + 1) * k := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have hev : 2 ∣ (k + 1) * k := by
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨(2 * t + 1) * t, by ring⟩
        · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
      omega
    have hd2 : d + 2 = (k + 1).choose 2 := htwo
    have hmul : (k - 1) * (k + 3) ≤ (k - 1) * Fintype.card V :=
      Nat.mul_le_mul_left (k - 1) hcard
    have hcalc : (k + 1) * k < (k - 1) * (k + 3) + 4 := by
      have : (k - 1) + 1 = k := by omega
      nlinarith
    omega
  have hex_w : ∃ w : V, (univ.filter fun y => G.Adj w y ∧ G.Adj y w).card + 2 ≤ k := by
    by_contra h
    push Not at h
    have hge : ∑ _v : V, (k - 1) ≤ ∑ v : V, (univ.filter fun y => G.Adj v y ∧ G.Adj y v).card :=
      Finset.sum_le_sum (fun v _ => by have := h v; omega)
    rw [Finset.sum_const, smul_eq_mul, card_univ, mul_comm, hsum_rec] at hge
    omega
  obtain ⟨w, hw_rec⟩ := hex_w
  -- Asymmetric part A obtained by deleting all reciprocal arcs
  let A : Digraph V := { Adj := fun x y => G.Adj x y ∧ ¬ G.Adj y x }
  have hA_loop : ∀ x, ¬ A.Adj x x := fun x h => hloop x h.1
  have hA_bal : ∀ x, (univ.filter fun y => A.Adj x y).card = (univ.filter fun y => A.Adj y x).card := by
    intro x
    let O := univ.filter (G.Adj x)
    let I := univ.filter (fun y => G.Adj y x)
    have ho : (univ.filter fun y => A.Adj x y) = O \ I := by ext y; simp [A, O, I]
    have hi : (univ.filter fun y => A.Adj y x) = I \ O := by ext y; simp [A, O, I]
    rw [ho, hi]
    have hO := card_sdiff_add_card_inter O I
    have hI := card_sdiff_add_card_inter I O
    rw [inter_comm I O] at hI
    have hOc : O.card = k := hout x
    have hIc : I.card = k := hin x
    omega
  have hw_deg : 2 ≤ (univ.filter fun y => A.Adj w y).card := by
    let O := univ.filter (G.Adj w)
    let I := univ.filter (fun y => G.Adj y w)
    have ho : (univ.filter fun y => A.Adj w y) = O \ I := by ext y; simp [A, O, I]
    have hO := card_sdiff_add_card_inter O I
    have hinter : O ∩ I = univ.filter (fun y => G.Adj w y ∧ G.Adj y w) := by ext y; simp [O, I]
    rw [ho]
    rw [hinter] at hO
    have hOc : O.card = k := hout w
    omega
  -- Extract first cycle c1 in A
  have hA_ne : ∃ a b, A.Adj a b := by
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (univ.filter fun y => A.Adj w y).card)
    exact ⟨w, b, (mem_filter.mp hb).2⟩
  obtain ⟨d1, c1, hc1⟩ := cycle_of_balanced A hA_loop hA_bal hA_ne
  -- Remove arcSet c1 from A to get A'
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
        simp only [mem_filter, mem_univ, true_and, mem_erase, A', arcSet, Set.mem_range,
          Prod.mk.injEq, not_exists, not_and]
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
        simp only [mem_filter, mem_univ, true_and, A', arcSet, Set.mem_range, Prod.mk.injEq,
          not_exists, not_and, and_iff_left_iff_imp]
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
      obtain ⟨i0, hi0⟩ := (finRotate d1).surjective i
      have hmem : c1 i0 ∈ univ.filter fun y => A.Adj y (c1 i) :=
        mem_filter.mpr ⟨mem_univ _, hi0 ▸ hc1.2.2 i0⟩
      have hset : (univ.filter fun y => A'.Adj y (c1 i)) =
          (univ.filter fun y => A.Adj y (c1 i)).erase (c1 i0) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_erase, A', arcSet, Set.mem_range,
          Prod.mk.injEq, not_exists, not_and]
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
        simp only [mem_filter, mem_univ, true_and, A', arcSet, Set.mem_range, Prod.mk.injEq,
          not_exists, not_and, and_iff_left_iff_imp]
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
  -- Pack the d digons from Rf
  let eqv : Fin d ≃ Rf := (Fintype.equivFinOfCardEq (by simp [hd_eq])).symm
  let digonPair : Fin d → V × V := fun j =>
    let he : ∃ u v, (eqv j).1 = s(u, v) ∧ G.Adj u v ∧ G.Adj v u :=
      (Set.Finite.mem_toFinset (Set.toFinite R)).mp (eqv j).2
    (he.choose, he.choose_spec.choose)
  have digonSpec : ∀ j : Fin d,
      (eqv j).1 = s((digonPair j).1, (digonPair j).2) ∧
      G.Adj (digonPair j).1 (digonPair j).2 ∧
      G.Adj (digonPair j).2 (digonPair j).1 := by
    intro j
    let he : ∃ u v, (eqv j).1 = s(u, v) ∧ G.Adj u v ∧ G.Adj v u :=
      (Set.Finite.mem_toFinset (Set.toFinite R)).mp (eqv j).2
    exact he.choose_spec.choose_spec
  let dc : Fin d → Fin 2 → V := fun j => ![(digonPair j).1, (digonPair j).2]
  have hdc : ∀ j : Fin d, IsDirectedCycle G (dc j) := by
    intro j
    have ⟨_, huv, hvu⟩ := digonSpec j
    have hne : (digonPair j).1 ≠ (digonPair j).2 := fun h => hloop _ (h ▸ huv)
    refine ⟨le_rfl, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp [dc] at hab ⊢
      · exact (hne hab).elim
      · exact (hne hab.symm).elim
    · intro a
      fin_cases a
      · change G.Adj (dc j 0) (dc j 1); exact huv
      · change G.Adj (dc j 1) (dc j 0); exact hvu
  have hdc_sym : ∀ j : Fin d, ∀ p ∈ arcSet (dc j),
      s(p.1, p.2) = (eqv j).1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 p.1 := by
    intro j p hp
    rcases hp with ⟨a, rfl⟩
    have ⟨hs, huv, hvu⟩ := digonSpec j
    fin_cases a
    · exact ⟨hs.symm, huv, hvu⟩
    · refine ⟨?_, hvu, huv⟩
      change s((digonPair j).2, (digonPair j).1) = (eqv j).1
      rw [Sym2.eq_swap]
      exact hs.symm
  have hddis : ∀ i j : Fin d, i ≠ j → Disjoint (arcSet (dc i)) (arcSet (dc j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    have hi := (hdc_sym i p hpi).1
    have hj := (hdc_sym j p hpj).1
    have : (eqv i).1 = (eqv j).1 := hi.symm.trans hj
    exact hij (eqv.injective (Subtype.ext this))
  have hc1_G : IsDirectedCycle G c1 := ⟨hc1.1, hc1.2.1, fun i => (hc1.2.2 i).1⟩
  have hc2_G : IsDirectedCycle G c2 := ⟨hc2.1, hc2.2.1, fun i => (hc2.2.2 i).1.1⟩
  have hdis_d1 : ∀ j : Fin d, Disjoint (arcSet (dc j)) (arcSet c1) := by
    intro j
    rw [Set.disjoint_left]
    rintro p hp ⟨i, hi⟩
    have hsym := (hdc_sym j p hp).2.2
    have hnot : ¬ G.Adj p.2 p.1 := by
      have := (hc1.2.2 i).2
      rw [← hi]
      exact this
    exact hnot hsym
  have hdis_d2 : ∀ j : Fin d, Disjoint (arcSet (dc j)) (arcSet c2) := by
    intro j
    rw [Set.disjoint_left]
    rintro p hp ⟨i, hi⟩
    have hsym := (hdc_sym j p hp).2.2
    have hnot : ¬ G.Adj p.2 p.1 := by
      have := (hc2.2.2 i).1.2
      rw [← hi]
      exact this
    exact hnot hsym
  have hdis12 : Disjoint (arcSet c1) (arcSet c2) := by
    rw [Set.disjoint_left]
    rintro p hp1 ⟨i, hi⟩
    have hnot : p ∉ arcSet c1 := by
      have := (hc2.2.2 i).2
      dsimp only at hi
      rwa [hi] at this
    exact hnot hp1
  have hm : (k + 1).choose 2 = d + 2 := htwo.symm
  change ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
    (∀ j, IsDirectedCycle G (cyc j)) ∧
    ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))
  rw [hm]
  have hcy_cast : ∀ {a b : ℕ} (h : a = b) (f : Fin a → V),
      IsDirectedCycle G f → IsDirectedCycle G (cast (by rw [h]) f : Fin b → V) := by
    rintro a _ rfl f hf
    exact hf
  have harc_cast : ∀ {a b : ℕ} (h : a = b) (f : Fin a → V),
      arcSet (cast (by rw [h]) f : Fin b → V) = arcSet f := by
    rintro a _ rfl f
    rfl
  let len1 : Fin (d + 1) → ℕ := Fin.lastCases d1 (fun _ => 2)
  let cyc1 : ∀ j : Fin (d + 1), Fin (len1 j) → V :=
    Fin.lastCases (motive := fun j => Fin (len1 j) → V)
      (cast (by simp [len1]) c1)
      (fun i => cast (by simp [len1]) (dc i))
  have hc1_fam : ∀ j : Fin (d + 1), IsDirectedCycle G (cyc1 j) := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [cyc1, Fin.lastCases_last]
      exact hcy_cast (by simp [len1]) c1 hc1_G
    · simp only [cyc1, Fin.lastCases_castSucc]
      exact hcy_cast (by simp [len1]) (dc i) (hdc i)
  have hd1_fam : ∀ i j : Fin (d + 1), i ≠ j → Disjoint (arcSet (cyc1 i)) (arcSet (cyc1 j)) := by
    intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro h; exact (h rfl).elim
      · intro _
        simp only [cyc1, Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [harc_cast (by simp [len1]) c1, harc_cast (by simp [len1]) (dc j')]
        exact (hdis_d1 j').symm
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simp only [cyc1, Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [harc_cast (by simp [len1]) (dc i'), harc_cast (by simp [len1]) c1]
        exact hdis_d1 i'
      · intro h
        have hij' : i' ≠ j' := fun heq => h (by rw [heq])
        simp only [cyc1, Fin.lastCases_castSucc]
        rw [harc_cast (by simp [len1]) (dc i'), harc_cast (by simp [len1]) (dc j')]
        exact hddis i' j' hij'
  have hd1_c2 : ∀ j : Fin (d + 1), Disjoint (arcSet (cyc1 j)) (arcSet c2) := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [cyc1, Fin.lastCases_last]
      rw [harc_cast (by simp [len1]) c1]
      exact hdis12
    · simp only [cyc1, Fin.lastCases_castSucc]
      rw [harc_cast (by simp [len1]) (dc i)]
      exact hdis_d2 i
  let len : Fin (d + 2) → ℕ := Fin.lastCases d2 len1
  let cyc : ∀ j : Fin (d + 2), Fin (len j) → V :=
    Fin.lastCases (motive := fun j => Fin (len j) → V)
      (cast (by simp [len]) c2)
      (fun i => cast (by simp [len]) (cyc1 i))
  refine ⟨len, cyc, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [cyc, Fin.lastCases_last]
      exact hcy_cast (by simp [len]) c2 hc2_G
    · simp only [cyc, Fin.lastCases_castSucc]
      exact hcy_cast (by simp [len]) (cyc1 i) (hc1_fam i)
  · intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro h; exact (h rfl).elim
      · intro _
        simp only [cyc, Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [harc_cast (by simp [len]) c2, harc_cast (by simp [len]) (cyc1 j')]
        exact (hd1_c2 j').symm
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simp only [cyc, Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [harc_cast (by simp [len]) (cyc1 i'), harc_cast (by simp [len]) c2]
        exact hd1_c2 i'
      · intro h
        have hij' : i' ≠ j' := fun heq => h (by rw [heq])
        simp only [cyc, Fin.lastCases_castSucc]
        rw [harc_cast (by simp [len]) (cyc1 i'), harc_cast (by simp [len]) (cyc1 j')]
        exact hd1_fam i' j' hij'

/-- Residual case `k = 3`, `|V| ≥ 6`, with `2` or `3` reciprocal pairs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj],
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = 3) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = 3) → 6 ≤ Fintype.card V →
    2 ≤ ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard →
    ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard + 2 < 6 →
    ∃ (len : Fin 6 → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

/-- Residual case `k ≥ 4`, `|V| ≥ k + 3`, with at least `3` cycles missing from reciprocal pairs. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 4 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) → k + 3 ≤ Fintype.card V →
    2 ≤ ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard →
    ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard + 2 <
      (k + 1).choose 2 →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

theorem main : H1 → H2 →
    OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H1_R1.H2 := by
  intro h1 h2 V _ _ _ G _ k hk hloop hout hin hcard hge2 hlt
  by_cases htwo : ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard + 2 =
      (k + 1).choose 2
  · exact two_short_case G k hk hloop hout hin hcard htwo
  · have hlt2 : ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard + 2 <
        (k + 1).choose 2 := by omega
    by_cases hk3 : k = 3
    · subst hk3
      have hch : (3 + 1).choose 2 = 6 := by decide
      rw [hch] at hlt2 ⊢
      exact h1 V G hloop hout hin hcard hge2 hlt2
    · exact h2 V G k (by omega) hloop hout hin hcard hge2 hlt2

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H1_R1_H2_R1
