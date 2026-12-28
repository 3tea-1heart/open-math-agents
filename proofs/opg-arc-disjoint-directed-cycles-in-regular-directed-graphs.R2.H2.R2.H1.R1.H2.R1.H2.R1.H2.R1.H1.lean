import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Step opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R2.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R2.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Falcury

/-!
After reserving the digons, a balanced orientation on n vertices remains.
It has at least 3n - 2 arcs. A shortest cycle misses at least three vertices,
so removing it leaves more than 2n arcs. Apply the four-cycle argument
from the parent reduction to this remainder, then restore the digons.

The sequence, cycle assembly, degree counting and four-cycle arguments
are adapted from the parent reduction in PR #392293, cited below.
-/

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
open Finset
namespace FiveCycles

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5213157aa734450785492568afac1f8928db8d67/reductions/opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R2.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.lean (via LTS Wiki)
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

private lemma isDirectedCycle_cast {V : Type} {G : Digraph V} {a b : ℕ} (h : a = b)
    (f : Fin a → V) (hf : IsDirectedCycle G f) :
    IsDirectedCycle G (cast (by rw [h]) f : Fin b → V) := by
  subst h; exact hf

private lemma arcSet_cast {V : Type} {a b : ℕ} (h : a = b) (f : Fin a → V) :
    arcSet (cast (by rw [h]) f : Fin b → V) = arcSet f := by
  subst h; rfl

private theorem append_cycle {V : Type} {G : Digraph V} {m : ℕ}
    (len : Fin m → ℕ) (cyc : ∀ j, Fin (len j) → V)
    (hc : ∀ j, IsDirectedCycle G (cyc j))
    (hd : ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)))
    {d : ℕ} (c : Fin d → V) (hcd : IsDirectedCycle G c)
    (hdc : ∀ j, Disjoint (arcSet (cyc j)) (arcSet c)) :
    ∃ (len' : Fin (m + 1) → ℕ) (cyc' : ∀ j, Fin (len' j) → V),
      (∀ j, IsDirectedCycle G (cyc' j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc' i)) (arcSet (cyc' j)) := by
  let len' : Fin (m + 1) → ℕ := Fin.lastCases d len
  let cyc' : ∀ j : Fin (m + 1), Fin (len' j) → V :=
    Fin.lastCases (motive := fun j => Fin (len' j) → V)
      (cast (by simp [len']) c)
      (fun i => cast (by simp [len']) (cyc i))
  refine ⟨len', cyc', ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [cyc', Fin.lastCases_last]
      exact isDirectedCycle_cast (by simp [len']) c hcd
    · simp only [cyc', Fin.lastCases_castSucc]
      exact isDirectedCycle_cast (by simp [len']) (cyc i) (hc i)
  · intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro h; exact (h rfl).elim
      · intro _
        simp only [cyc', Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [arcSet_cast (by simp [len']) c, arcSet_cast (by simp [len']) (cyc j')]
        exact (hdc j').symm
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simp only [cyc', Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [arcSet_cast (by simp [len']) (cyc i'), arcSet_cast (by simp [len']) c]
        exact hdc i'
      · intro h
        have hij' : i' ≠ j' := fun heq => h (by rw [heq])
        simp only [cyc', Fin.lastCases_castSucc]
        rw [arcSet_cast (by simp [len']) (cyc i'), arcSet_cast (by simp [len']) (cyc j')]
        exact hd i' j' hij'

open scoped Classical

def Packed {V : Type} (A : Digraph V) (r : ℕ) : Prop :=
  ∃ (len : Fin r → ℕ) (cyc : ∀ j, Fin (len j) → V),
    (∀ j, IsDirectedCycle A (cyc j)) ∧
    ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5213157aa734450785492568afac1f8928db8d67/reductions/opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R2.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.lean (via LTS Wiki)
/-- Factored from the deletion step of peel_cycles. -/
private theorem extend {V : Type} [Fintype V] [DecidableEq V]
    {r : ℕ} (A : Digraph V) [DecidableRel A.Adj] (hloop : ∀ v, ¬ A.Adj v v)
    (hbal : ∀ v, (univ.filter fun y => A.Adj v y).card = (univ.filter fun y => A.Adj y v).card)
    {d1 : ℕ} (c1 : Fin d1 → V) (hc1 : IsDirectedCycle A c1)
    (nextStep : ∀ (B : Digraph V) [DecidableRel B.Adj], (∀ v, ¬ B.Adj v v) →
      (∀ v, (univ.filter fun y => B.Adj v y).card = (univ.filter fun y => B.Adj y v).card) →
      (∀ x, (univ.filter (B.Adj x)).card + (if x ∈ Set.range c1 then 1 else 0) =
        (univ.filter (A.Adj x)).card) → Packed B r) : Packed A (r+1) := by
    classical
    let A' : Digraph V := { Adj := fun x y => A.Adj x y ∧ (x, y) ∉ arcSet c1 }
    have hA'_loop : ∀ x, ¬ A'.Adj x x := fun x h => hloop x h.1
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
      have hb := hbal x
      omega
    obtain ⟨len, cyc, hc, hdis⟩ := nextStep A' hA'_loop hA'_bal hA'_out_card
    have hc_A : ∀ j, IsDirectedCycle A (cyc j) := fun j =>
      ⟨(hc j).1, (hc j).2.1, fun i => ((hc j).2.2 i).1⟩
    have hdis_c1 : ∀ j, Disjoint (arcSet (cyc j)) (arcSet c1) := by
      intro j
      rw [Set.disjoint_left]
      rintro p ⟨i, hi⟩ hp1
      have hnot : p ∉ arcSet c1 := by
        have := ((hc j).2.2 i).2
        dsimp only at hi
        rwa [hi] at this
      exact hnot hp1
    exact append_cycle len cyc hc_A hdis c1 hc1 hdis_c1


private theorem peel_cycles {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (r : ℕ) (A : Digraph V) [DecidableRel A.Adj],
      (∀ v, ¬ A.Adj v v) →
      (∀ v, (univ.filter fun y => A.Adj v y).card = (univ.filter fun y => A.Adj y v).card) →
      (∃ w : V, r ≤ (univ.filter fun y => A.Adj w y).card) →
      ∃ (len : Fin r → ℕ) (cyc : ∀ j, Fin (len j) → V),
        (∀ j, IsDirectedCycle A (cyc j)) ∧
        ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))
  | 0, _, _, _, _, _ =>
    ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  | r + 1, A, _, hloop, hbal, ⟨w, hw⟩ => by
    classical
    have hA_ne : ∃ a b, A.Adj a b := by
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (univ.filter fun y => A.Adj w y).card)
      exact ⟨w, b, (mem_filter.mp hb).2⟩
    obtain ⟨d1, c1, hc1⟩ := cycle_of_balanced A hloop hbal hA_ne
    apply extend A hloop hbal c1 hc1
    intro A' _ hA'_loop hA'_bal hA'_out_card
    have hw' : r ≤ (univ.filter fun y => A'.Adj w y).card := by
      change r ≤ (univ.filter (A'.Adj w)).card
      change r + 1 ≤ (univ.filter (A.Adj w)).card at hw
      have ho := hA'_out_card w
      split_ifs at ho <;> omega
    exact peel_cycles r A' hA'_loop hA'_bal ⟨w, hw'⟩

private theorem sum_rec_deg_eq_two_mul_ncard {V : Type} [Fintype V] [DecidableEq V]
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5213157aa734450785492568afac1f8928db8d67/reductions/opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R2.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.lean (via LTS Wiki)
/-- The core of four_short uses only balance and the lower bound on
the total outdegree once the digons have been put aside. -/
theorem four {V : Type} [Fintype V] [DecidableEq V] (A : Digraph V) [DecidableRel A.Adj]
    (hA_loop : ∀ v, ¬ A.Adj v v)
    (hA_bal : ∀ v, (univ.filter fun w => A.Adj v w).card = (univ.filter fun w => A.Adj w v).card)
    (havg : 2 * Fintype.card V < ∑ v, (univ.filter (A.Adj v)).card) : Packed A 4 := by
  classical
  let deg (v : V) := (univ.filter (A.Adj v)).card
  change 2 * Fintype.card V < ∑ v, deg v at havg
  by_cases hdeg : ∀ v, deg v ≤ 3
  case neg =>
    push Not at hdeg
    obtain ⟨v,hv⟩ := hdeg
    exact peel_cycles 4 A hA_loop hA_bal ⟨v,hv⟩
  let high := univ.filter (fun v : V => deg v = 3)
  let low := univ.filter (fun v : V => deg v = 1)
  have hcounts : low.card < high.card := by
    have hsum := Finset.sum_le_sum (s := (univ : Finset V)) (f := fun v => deg v + (if deg v = 1 then 1 else 0))
      (g := fun v => 2 + (if deg v = 3 then 1 else 0)) (fun v _ => by
        have hv := hdeg v
        split_ifs <;> omega)
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, card_univ] at hsum
    have hlow : (∑ v : V, if deg v = 1 then 1 else 0) = low.card := by
      rw [← Finset.sum_filter]
      simp [low]
    have hhigh : (∑ v : V, if deg v = 3 then 1 else 0) = high.card := by
      rw [← Finset.sum_filter]
      simp [high]
    rw [hlow, hhigh] at hsum
    omega
  have hw : ∃ w ∈ high, ∀ v ∈ low, ¬ A.Adj v w := by
    by_contra! h
    have hmap (w : V) (hw : w ∈ high) : ∃ v, v ∈ low ∧ A.Adj v w := h w hw
    let f (w : V) := if hw : w ∈ high then (hmap w hw).choose else w
    have hspec (w : V) (hw : w ∈ high) : f w ∈ low ∧ A.Adj (f w) w := by
      simpa only [f, dif_pos hw] using (hmap w hw).choose_spec
    have hle : high.card ≤ low.card := Finset.card_le_card_of_injOn f
      (fun w hw => (hspec w hw).1) (by
        intro x hx y hy hxy
        by_contra hne
        have hy' : A.Adj (f x) y := hxy.symm ▸ (hspec y hy).2
        have hsub : ({x, y} : Finset V) ⊆ univ.filter (A.Adj (f x)) := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with hzx | hzy
          · exact mem_filter.mpr ⟨mem_univ _, hzx.symm ▸ (hspec x hx).2⟩
          · exact mem_filter.mpr ⟨mem_univ _, hzy.symm ▸ hy'⟩
        have hc := card_le_card hsub
        have hf : deg (f x) = 1 := (mem_filter.mp (hspec x hx).1).2
        change ({x, y} : Finset V).card ≤ deg (f x) at hc
        rw [card_insert_of_notMem (by simpa using hne), card_singleton, hf] at hc
        omega)
    omega
  obtain ⟨w, hw, hwGood⟩ := hw
  have hwThree : deg w = 3 := (mem_filter.mp hw).2
  have forward (v : V) (hv : 0 < deg v) : ∃ z, z ≠ w ∧ 0 < deg z ∧ A.Adj v z := by
    have hx : ∃ z, z ≠ w ∧ A.Adj v z := by
      by_contra! hn
      have hs : univ.filter (A.Adj v) ⊆ {w} := by
        intro u hu
        exact mem_singleton.mpr (by_contra fun hne => hn u hne (mem_filter.mp hu).2)
      have hle : deg v ≤ 1 := by simpa [deg] using card_le_card hs
      have hlow : v ∈ low := mem_filter.mpr ⟨mem_univ _, by omega⟩
      obtain ⟨u, hu⟩ := card_pos.mp hv
      have hau := (mem_filter.mp hu).2
      have huw : u = w := by_contra fun hne => hn u hne hau
      exact hwGood v hlow (huw ▸ hau)
    obtain ⟨z, hzw, hvz⟩ := hx
    refine ⟨z, hzw, ?_, hvz⟩
    change 0 < (univ.filter (A.Adj z)).card
    rw [hA_bal]
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hvz⟩⟩
  let U := {v : V // v ≠ w ∧ 0 < deg v}
  have hu : Nonempty U := by
    obtain ⟨z, hzw, hz, _⟩ := forward w (by omega)
    exact ⟨⟨z, hzw, hz⟩⟩
  have cycleFrom (B : Digraph U) (hBloop : ∀ v, ¬ B.Adj v v)
      (hB : ∀ v, ∃ u, B.Adj v u) : ∃ d : ℕ, ∃ c : Fin d → U, IsDirectedCycle B c := by
    let step : U → U := fun v => (hB v).choose
    let start : U := Classical.choice hu
    let path := fun n : ℕ => step^[n] start
    apply cycle_of_sequence B hBloop path
    intro n
    change B.Adj (step^[n] start) (step^[n + 1] start)
    rw [Function.iterate_succ_apply']
    exact (hB (path n)).choose_spec
  have hcycle : ∃ d : ℕ, ∃ c : Fin d → V, IsDirectedCycle A c ∧ w ∉ Set.range c := by
    let B : Digraph U := ⟨fun x y => A.Adj x.1 y.1⟩
    obtain ⟨d, c, hc⟩ := cycleFrom B (fun v => hA_loop v.1) (fun v => by
      obtain ⟨u, hu, hpos, ha⟩ := forward v.1 v.2.2
      exact ⟨⟨u, hu, hpos⟩, ha⟩)
    refine ⟨d, fun i => (c i).1, ⟨hc.1, ?_, hc.2.2⟩, ?_⟩
    · intro i j h
      exact hc.2.1 (Subtype.ext h)
    · rintro ⟨i, hi⟩
      exact (c i).2.1 hi
  obtain ⟨d1, c1, hc1, hw_not⟩ := hcycle
  apply extend (r := 3) A hA_loop hA_bal c1 hc1
  intro A' _ hA'_loop hA'_bal hA'_out_card
  have hw_deg : 3 ≤ (univ.filter (A'.Adj w)).card := by
    have ho := hA'_out_card w
    rw [if_neg hw_not, add_zero] at ho
    exact le_of_eq (ho.trans hwThree).symm
  exact peel_cycles 3 A' hA'_loop hA'_bal ⟨w,hw_deg⟩

/-- A nonempty set with an internal successor at each point contains a cycle. -/
private lemma inside {V : Type} [Fintype V] (A : Digraph V) (hl : ∀ x, ¬ A.Adj x x)
    (S : Finset V) (hne : S.Nonempty) (go : ∀ x ∈ S, ∃ y ∈ S, A.Adj x y) :
    ∃ d : ℕ, ∃ c : Fin d → V, IsDirectedCycle A c ∧ d ≤ S.card := by
  classical
  let B : Digraph S := ⟨fun x y => A.Adj x.val y.val⟩
  have step (x : S) : ∃ y, B.Adj x y := by
    obtain ⟨y,hy,hxy⟩ := go _ x.property
    exact ⟨⟨y,hy⟩,hxy⟩
  let f (x : S) := (step x).choose
  obtain ⟨a,ha⟩ := hne
  let p := fun n : ℕ => f^[n] (⟨a,ha⟩ : S)
  have path (n : ℕ) : B.Adj (p n) (p (n+1)) := by
    unfold p
    rw [Function.iterate_succ_apply']
    exact (step _).choose_spec
  obtain ⟨d,c,hc⟩ := cycle_of_sequence B (fun x => hl x.val) p path
  refine ⟨d,fun i => (c i).val, ⟨hc.1,fun i j h => hc.2.1 (Subtype.ext h),hc.2.2⟩,?_⟩
  simpa using Fintype.card_le_of_injective c hc.2.1

/-- Deleting the bypassed successor of a chord would leave every
remaining vertex with an internal successor, contradicting minimality. -/
private lemma chordless {V : Type} [Fintype V] [DecidableEq V] (A : Digraph V)
    (hl : ∀ x, ¬ A.Adj x x) {d : ℕ} (c : Fin d → V) (hc : IsDirectedCycle A c)
    (small : ∀ e : ℕ, ∀ b : Fin e → V, IsDirectedCycle A b → d ≤ e)
    (i j : Fin d) (edge : A.Adj (c i) (c j)) : c j = c (finRotate d i) := by
  classical
  by_contra h
  let S := (univ.image c).erase (c (finRotate d i))
  have mem (k : Fin d) (hk : c k ≠ c (finRotate d i)) : c k ∈ S :=
    mem_erase.mpr ⟨hk,mem_image_of_mem _ (mem_univ _)⟩
  have step : ∀ x ∈ S, ∃ y ∈ S, A.Adj x y := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp (mem_erase.mp hx).2
    by_cases hki : k = i
    · subst k
      exact ⟨_,mem j h,edge⟩
    exact ⟨_,mem (finRotate d k) (fun he => hki ((finRotate d).injective (hc.2.1 he))),hc.2.2 k⟩
  obtain ⟨e,b,hb,hs⟩ := inside A hl S ⟨_,mem j h⟩ step
  have hcard : S.card + 1 = d := by
    unfold S
    rw [card_erase_add_one (mem_image_of_mem _ (mem_univ _)),card_image_of_injective _ hc.2.1,
      card_univ,Fintype.card_fin]
  have := small e b hb
  omega
private lemma disjoint_cost {V : Type} [Fintype V] [DecidableEq V]
    (x : V) (S T : Finset V) (hs : x ∉ S) (ht : x ∉ T) (h : Disjoint S T) :
    S.card + T.card + 1 ≤ Fintype.card V := by
  rw [← card_union_of_disjoint h,← card_insert_of_notMem
    (show x ∉ S ∪ T by simp [hs,ht])]
  exact card_le_univ _

/-- On a chordless cycle missing at most two vertices, every vertex has
at most four incident arcs. Outside it the bound is n - 1. -/
private lemma short {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Digraph V) [DecidableRel A.Adj] (orient : ∀ x y, A.Adj x y → ¬ A.Adj y x)
    (bal : ∀ x, (univ.filter (A.Adj x)).card = (univ.filter (fun y => A.Adj y x)).card)
    (total : 3 * Fintype.card V ≤ (∑ x, (univ.filter (A.Adj x)).card) + 2) :
    ∃ d : ℕ, ∃ c : Fin d → V, IsDirectedCycle A c ∧ d + 3 ≤ Fintype.card V := by
  classical
  have hl : ∀ x, ¬ A.Adj x x := fun x h => orient x x h h
  have he : ∃ a b, A.Adj a b := by
    by_contra! h
    simp [h] at total
    have := Fintype.card_pos (α := V)
    omega
  have ex := cycle_of_balanced A hl bal he
  let d := Nat.find ex
  obtain ⟨c,hc⟩ := Nat.find_spec ex
  have hmin (e : ℕ) (b : Fin e → V) (hb : IsDirectedCycle A b) : d ≤ e :=
    Nat.find_min' ex ⟨b,hb⟩
  refine ⟨d,c,hc,?_⟩
  by_contra! hn
  let S := univ.image c
  have cs : S.card = d := by simp [S,card_image_of_injective _ hc.2.1,d]
  have ct : Sᶜ.card ≤ 2 := by rw [card_compl,cs]; omega
  let deg (x : V) := (univ.filter (A.Adj x)).card
  have bound (x : V) : 2 * deg x + 1 ≤ Fintype.card V := by
    have h := disjoint_cost x (univ.filter (A.Adj x)) (univ.filter (fun y => A.Adj y x))
      (by simp [hl]) (by simp [hl])
      (disjoint_left.mpr fun y hy hz => orient x y (mem_filter.mp hy).2 (mem_filter.mp hz).2)
    unfold deg
    rw [← bal] at h
    omega
  have inner (x : V) (hx : x ∈ S) : deg x ≤ 2 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    let O := univ.filter (A.Adj (c i))
    let I := univ.filter (fun y => A.Adj y (c i))
    have hsub : O ∪ I ⊆ insert (c (finRotate d i)) (insert (c ((finRotate d).symm i)) Sᶜ) := by
      intro y hy
      by_cases h : y ∈ S
      · obtain ⟨j,_,rfl⟩ := mem_image.mp h
        rcases mem_union.mp hy with ho|hi
        · exact mem_insert.mpr (.inl (chordless A hl c hc hmin i j (mem_filter.mp ho).2))
        have hh := chordless A hl c hc hmin j i (mem_filter.mp hi).2
        have hj : j = (finRotate d).symm i := by
          apply (finRotate d).injective
          rw [Equiv.apply_symm_apply]
          exact (hc.2.1 hh).symm
        exact mem_insert.mpr (.inr (mem_insert.mpr (.inl (congrArg c hj))))
      exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_compl.mpr h))))
    have hd : Disjoint O I := disjoint_left.mpr fun y hy hz =>
      orient (c i) y (mem_filter.mp hy).2 (mem_filter.mp hz).2
    have hs := card_le_card hsub
    rw [card_union_of_disjoint hd] at hs
    have h1 := card_insert_le (c ((finRotate d).symm i)) Sᶜ
    have h2 := card_insert_le (c (finRotate d i)) (insert (c ((finRotate d).symm i)) Sᶜ)
    have hb : O.card = I.card := bal _
    change O.card ≤ 2
    omega
  have hi := sum_le_card_nsmul S deg 2 inner
  have ho := sum_le_card_nsmul Sᶜ (fun x => 2 * deg x + 1) (Fintype.card V) (fun x _ => bound x)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at ho
  rw [smul_eq_mul] at hi
  change 3 * Fintype.card V ≤ (∑ x, deg x) + 2 at total
  rw [← sum_add_sum_compl S] at total
  change (∑ i ∈ S, deg i) ≤ S.card * 2 at hi
  have large : 3 ≤ Fintype.card V := by
    obtain ⟨x,y,hxy⟩ := he
    have := bound x
    have hpos : 0 < deg x := card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _,hxy⟩⟩
    omega
  have cc := card_add_card_compl S
  have hpos := hc.1
  rcases Nat.eq_zero_or_pos Sᶜ.card with h|h
  · rw [h,zero_mul] at ho
    omega
  have hle : Sᶜ.card = 1 ∨ Sᶜ.card = 2 := by omega
  rcases hle with h1|h1 <;> rw [h1] at ho <;> (try rw [one_mul] at ho) <;> omega
/-- A balanced orientation with at least 3n - 2 arcs admits five
arc-disjoint cycles. No maximum degree hypothesis is needed. -/
theorem five {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (A : Digraph V)
    [DecidableRel A.Adj] (orient : ∀ x y, A.Adj x y → ¬ A.Adj y x)
    (bal : ∀ x, (univ.filter (A.Adj x)).card = (univ.filter (fun y => A.Adj y x)).card)
    (total : 3 * Fintype.card V ≤ (∑ x, (univ.filter (A.Adj x)).card) + 2) : Packed A 5 := by
  classical
  obtain ⟨d,c,hc,hd⟩ := short A orient bal total
  apply extend (r := 4) A (fun x h => orient x x h h) bal c hc
  intro B _ hl hb loss
  apply four B hl hb
  have ht := sum_congr (s₁ := (univ : Finset V)) rfl (fun x _ => loss x)
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at ht
  have he : (univ.filter (fun x => x ∈ Set.range c)) = univ.image c := by
    ext x
    simp [Set.mem_range]
  rw [he,card_image_of_injective _ hc.2.1,card_univ,Fintype.card_fin] at ht
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5213157aa734450785492568afac1f8928db8d67/reductions/opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R2.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.lean (via LTS Wiki)
/-- Adapt the digon decomposition and assembly of four_short. -/
theorem five_short
    (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 4 ≤ k)
    (hloop : ∀ v, ¬ G.Adj v v)
    (hout : ∀ v, (univ.filter (fun w => G.Adj v w)).card = k)
    (hin : ∀ v, (univ.filter (fun w => G.Adj w v)).card = k)
    (hcard : k + 3 ≤ Fintype.card V)
    (hd : ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard + 5 =
      (k + 1).choose 2) :
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
  classical
  let A : Digraph V := { Adj := fun x y => G.Adj x y ∧ ¬ G.Adj y x }
  let Rv (v : V) := univ.filter fun u => G.Adj v u ∧ G.Adj u v
  let recDeg (v : V) := (Rv v).card
  have hA_out (v : V) : (univ.filter (A.Adj v)).card + recDeg v = k := by
    let O := univ.filter (G.Adj v)
    let I := univ.filter (fun w => G.Adj w v)
    have ho : (univ.filter fun w => A.Adj v w) = O \ I := by ext w; simp [A, O, I]
    have hinter : O ∩ I = Rv v := by ext w; simp [O, I, Rv]
    rw [ho, ← show (Rv v).card = recDeg v from rfl, ← hinter, card_sdiff_add_card_inter]
    exact hout v
  have hA_in (v : V) : (univ.filter fun w => A.Adj w v).card + recDeg v = k := by
    let O := univ.filter (G.Adj v)
    let I := univ.filter (fun w => G.Adj w v)
    have hi : (univ.filter fun w => A.Adj w v) = I \ O := by ext w; simp [A, O, I]
    have hinter : I ∩ O = Rv v := by ext w; simp [O, I, Rv, and_comm]
    rw [hi, ← show (Rv v).card = recDeg v from rfl, ← hinter, card_sdiff_add_card_inter]
    exact hin v
  have hA_bal (v : V) :
      (univ.filter fun w => A.Adj v w).card = (univ.filter fun w => A.Adj w v).card := by
    change (univ.filter (A.Adj v)).card = (univ.filter fun w => A.Adj w v).card
    have ho := hA_out v
    have hi := hA_in v
    omega
  let deg (v : V) := (univ.filter (A.Adj v)).card
  have hsum_rec := sum_rec_deg_eq_two_mul_ncard G hloop
  have hchoose : 2 * (k + 1).choose 2 = (k + 1) * k := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hev : 2 ∣ (k + 1) * k := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(2 * t + 1) * t, by ring⟩
      · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
    omega
  have hsum_total := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ =>
    show deg v + recDeg v = k from hA_out v)
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ] at hsum_total
  have hrec_sum : (∑ v : V, recDeg v) = 2 * _ := hsum_rec
  rw [hrec_sum] at hsum_total
  have hd2 := congrArg (2 * ·) hd
  -- With at most k+3 vertices each asymmetric degree is at most two,
  -- which is incompatible with the total arc count.
  have hn : k + 4 ≤ Fintype.card V := by
    by_contra! h
    have low (v : V) : deg v ≤ 2 := by
      have hh := disjoint_cost v (univ.filter (A.Adj v))
        (univ.filter fun w => G.Adj w v) (by simp [A,hloop]) (by simp [hloop])
        (disjoint_left.mpr fun w hw hp => (mem_filter.mp hw).2.2 (mem_filter.mp hp).2)
      rw [hin v] at hh
      unfold deg
      omega
    have ht := sum_le_card_nsmul univ deg 2 (fun v _ => low v)
    rw [card_univ,smul_eq_mul] at ht
    change (∑ v : V, deg v) ≤ Fintype.card V * 2 at ht
    have he : Fintype.card V = k + 3 := by omega
    rw [he] at hsum_total ht
    nlinarith
  have havg : 3 * Fintype.card V ≤ (∑ v : V, deg v) + 2 := by
    have hmul := Nat.mul_le_mul_left (k - 3) hn
    have hk3 : k - 3 + 3 = k := by omega
    nlinarith
  obtain ⟨alen,acyc,hac_A,hadis_A⟩ :=
    five A (fun _ _ h g => h.2 g.1) hA_bal havg
  let R : Set (Sym2 V) := {e | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u}
  let d : ℕ := R.ncard
  let r : ℕ := 5
  let Rf : Finset (Sym2 V) := (Set.toFinite R).toFinset
  have hd_eq : Rf.card = d := (Set.ncard_eq_toFinset_card R (Set.toFinite R)).symm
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
  have hpc_G : ∀ j : Fin r, IsDirectedCycle G (acyc j) := fun j =>
    ⟨(hac_A j).1, (hac_A j).2.1, fun i => ((hac_A j).2.2 i).1⟩
  have hdis_dp : ∀ (i : Fin d) (j : Fin r), Disjoint (arcSet (dc i)) (arcSet (acyc j)) := by
    intro i j
    rw [Set.disjoint_left]
    rintro p hp ⟨a, ha⟩
    have hsym := (hdc_sym i p hp).2.2
    have hnot : ¬ G.Adj p.2 p.1 := by
      have := ((hac_A j).2.2 a).2
      rw [← ha]
      exact this
    exact hnot hsym
  have hm : (k + 1).choose 2 = d + r := hd.symm
  rw [hm]
  let len : Fin (d + r) → ℕ := Fin.addCases (fun _ : Fin d => 2) alen
  let cyc : ∀ j : Fin (d + r), Fin (len j) → V :=
    Fin.addCases (motive := fun j => Fin (len j) → V)
      (fun i => cast (by simp [len]) (dc i))
      (fun j => cast (by simp [len]) (acyc j))
  refine ⟨len, cyc, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [cyc, Fin.addCases_left]
      exact isDirectedCycle_cast (by simp [len]) (dc i) (hdc i)
    · simp only [cyc, Fin.addCases_right]
      exact isDirectedCycle_cast (by simp [len]) (acyc i) (hpc_G i)
  · intro i j hij
    revert hij
    refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
    · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
      · intro h
        have h' : i' ≠ j' := fun heq => h (by rw [heq])
        simp only [cyc, Fin.addCases_left]
        rw [arcSet_cast (by simp [len]) (dc i'), arcSet_cast (by simp [len]) (dc j')]
        exact hddis i' j' h'
      · intro _
        simp only [cyc, Fin.addCases_left, Fin.addCases_right]
        rw [arcSet_cast (by simp [len]) (dc i'), arcSet_cast (by simp [len]) (acyc j')]
        exact hdis_dp i' j'
    · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
      · intro _
        simp only [cyc, Fin.addCases_left, Fin.addCases_right]
        rw [arcSet_cast (by simp [len]) (acyc i'), arcSet_cast (by simp [len]) (dc j')]
        exact (hdis_dp j' i').symm
      · intro h
        have h' : i' ≠ j' := fun heq => h (by rw [heq])
        simp only [cyc, Fin.addCases_right]
        rw [arcSet_cast (by simp [len]) (acyc i'), arcSet_cast (by simp [len]) (acyc j')]
        exact hadis_A i' j' h'


end FiveCycles

theorem OMA.solution : OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ _ G _ k hk hl ho hi hn _ hd _
  exact FiveCycles.five_short V G k hk hl ho hi hn hd

