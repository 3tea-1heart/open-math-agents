import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @aasper03

open Finset

namespace OMA.P_opg_h2_r1_h1_r1_h1

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs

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
    have hw' : r ≤ (univ.filter fun y => A'.Adj w y).card := by
      have ho := hA'_out_card w
      split_ifs at ho <;> omega
    obtain ⟨len, cyc, hc, hdis⟩ := peel_cycles r A' hA'_loop hA'_bal ⟨w, hw'⟩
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

/-- Every Eulerian orientation of the octahedron `K_{2,2,2}` contains a directed 3-cycle. -/
private theorem octahedron_has_triangle {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Digraph V) [DecidableRel A.Adj]
    (m : V → V)
    (hm_ne : ∀ v, m v ≠ v)
    (hm_inv : ∀ v, m (m v) = v)
    (hcard : Fintype.card V = 6)
    (hloop : ∀ v, ¬ A.Adj v v)
    (hasym : ∀ x y, A.Adj x y → ¬ A.Adj y x)
    (hno_m : ∀ x, ¬ A.Adj x (m x))
    (hout : ∀ v, (univ.filter fun w => A.Adj v w).card = 2)
    (hin : ∀ v, (univ.filter fun w => A.Adj w v).card = 2) :
    ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ A.Adj a b ∧ A.Adj b c ∧ A.Adj c a := by
  by_contra hno
  push Not at hno
  -- No edge from an out-neighbor of v to an in-neighbor of v
  have hno_oi : ∀ v x y, A.Adj v x → A.Adj y v → ¬ A.Adj x y := by
    intro v x y hvx hyv hxy
    have h1 : v ≠ x := fun h => hloop v (h ▸ hvx)
    have h2 : x ≠ y := fun h => hloop x (h ▸ hxy)
    have h3 : v ≠ y := fun h => hloop v (h ▸ hyv)
    exact hno v x y h1 h2 h3 hvx hxy hyv
  -- Pick any vertex u and its partner u' = m u
  obtain ⟨u⟩ := ‹Nonempty V›
  let O := univ.filter (A.Adj u)
  let I := univ.filter (fun w => A.Adj w u)
  have hOc : O.card = 2 := hout u
  have hIc : I.card = 2 := hin u
  obtain ⟨x1, x2, hx12, hO_eq⟩ := Finset.card_eq_two.mp hOc
  obtain ⟨y1, y2, hy12, hI_eq⟩ := Finset.card_eq_two.mp hIc
  have hux1 : A.Adj u x1 := (mem_filter.mp (show x1 ∈ O by rw [hO_eq]; simp)).2
  have hux2 : A.Adj u x2 := (mem_filter.mp (show x2 ∈ O by rw [hO_eq]; simp)).2
  have hy1u : A.Adj y1 u := (mem_filter.mp (show y1 ∈ I by rw [hI_eq]; simp)).2
  have hy2u : A.Adj y2 u := (mem_filter.mp (show y2 ∈ I by rw [hI_eq]; simp)).2
  -- All 4 vertices x1, x2, y1, y2 are distinct from each other and from u, m u
  have hx1_ne_y1 : x1 ≠ y1 := fun h => hasym u y1 (h ▸ hux1) hy1u
  have hx1_ne_y2 : x1 ≠ y2 := fun h => hasym u y2 (h ▸ hux1) hy2u
  have hx2_ne_y1 : x2 ≠ y1 := fun h => hasym u y1 (h ▸ hux2) hy1u
  have hx2_ne_y2 : x2 ≠ y2 := fun h => hasym u y2 (h ▸ hux2) hy2u
  have h_not_u : ∀ w, w ∈ O ∪ I → w ≠ u ∧ w ≠ m u := by
    intro w hw
    rcases mem_union.mp hw with hwO | hwI
    · have h := (mem_filter.mp hwO).2
      exact ⟨fun heq => hloop u (heq ▸ h), fun heq => hno_m u (heq ▸ h)⟩
    · have h := (mem_filter.mp hwI).2
      exact ⟨fun heq => hloop u (heq ▸ h), fun heq => hno_m (m u) (by rwa [hm_inv u, ← heq])⟩
  have hx1_u : x1 ≠ u := (h_not_u x1 (mem_union_left _ (by rw [hO_eq]; simp))).1
  have hx1_mu : x1 ≠ m u := (h_not_u x1 (mem_union_left _ (by rw [hO_eq]; simp))).2
  have hx2_u : x2 ≠ u := (h_not_u x2 (mem_union_left _ (by rw [hO_eq]; simp))).1
  have hx2_mu : x2 ≠ m u := (h_not_u x2 (mem_union_left _ (by rw [hO_eq]; simp))).2
  have hy1_u : y1 ≠ u := (h_not_u y1 (mem_union_right _ (by rw [hI_eq]; simp))).1
  have hy1_mu : y1 ≠ m u := (h_not_u y1 (mem_union_right _ (by rw [hI_eq]; simp))).2
  have hy2_u : y2 ≠ u := (h_not_u y2 (mem_union_right _ (by rw [hI_eq]; simp))).1
  have hy2_mu : y2 ≠ m u := (h_not_u y2 (mem_union_right _ (by rw [hI_eq]; simp))).2
  -- The 6 vertices are exactly {u, m u, x1, x2, y1, y2}
  have huniv : ({u, m u, x1, x2, y1, y2} : Finset V) = univ := by
    apply Finset.eq_univ_of_card
    rw [hcard]
    have h1 : u ∉ ({m u, x1, x2, y1, y2} : Finset V) := by
      simp [Ne.symm (hm_ne u), Ne.symm hx1_u, Ne.symm hx2_u, Ne.symm hy1_u, Ne.symm hy2_u]
    have h2 : m u ∉ ({x1, x2, y1, y2} : Finset V) := by
      simp [Ne.symm hx1_mu, Ne.symm hx2_mu, Ne.symm hy1_mu, Ne.symm hy2_mu]
    have h3 : x1 ∉ ({x2, y1, y2} : Finset V) := by simp [hx12, hx1_ne_y1, hx1_ne_y2]
    have h4 : x2 ∉ ({y1, y2} : Finset V) := by simp [hx2_ne_y1, hx2_ne_y2]
    have h5 : y1 ∉ ({y2} : Finset V) := by simp [hy12]
    rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_insert_of_notMem h3,
      card_insert_of_notMem h4, card_insert_of_notMem h5, card_singleton]
  -- Each out-neighbor of u must point to the other one: its only possible
  -- destinations are the partner of u and the other out-neighbor.
  have forceArc (a b : V) (hua : A.Adj u a)
      (cover : ({u, m u, a, b, y1, y2} : Finset V) = univ) : A.Adj a b := by
    have hsub : univ.filter (A.Adj a) ⊆ {m u, b} := by
      intro w hw
      have haw := (mem_filter.mp hw).2
      have hw' : w ∈ ({u, m u, a, b, y1, y2} : Finset V) := cover ▸ mem_univ _
      simp only [mem_insert, mem_singleton] at hw' ⊢
      rcases hw' with h | h | h | h | h | h
      · rw [h] at haw
        exact (hasym u a hua haw).elim
      · exact Or.inl h
      · rw [h] at haw
        exact (hloop a haw).elim
      · exact Or.inr h
      · rw [h] at haw
        exact (hno_oi u a y1 hua hy1u haw).elim
      · rw [h] at haw
        exact (hno_oi u a y2 hua hy2u haw).elim
    have heq : univ.filter (A.Adj a) = {m u, b} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hout a]; exact card_le_two)
    exact (mem_filter.mp (show b ∈ univ.filter (A.Adj a) by rw [heq]; simp)).2
  have hswap : ({u, m u, x2, x1, y1, y2} : Finset V) = univ := by
    rw [← huniv]
    ext w
    simp
    tauto
  exact hasym x1 x2 (forceArc x1 x2 hux1 huniv) (forceArc x2 x1 hux2 hswap)

theorem main :
    OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro V _ _ _ G _ hloop hout hin hcard hd3 hdeg1
  classical
  -- Every vertex has a unique reciprocal neighbor m v
  have huniq : ∀ v : V, ∃! w : V, G.Adj v w ∧ G.Adj w v := by
    intro v
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hdeg1 v)
    refine ⟨w, (mem_filter.mp (show w ∈ univ.filter (fun z => G.Adj v z ∧ G.Adj z v) by rw [hw]; simp)).2, ?_⟩
    intro y hy
    have : y ∈ univ.filter (fun z => G.Adj v z ∧ G.Adj z v) := mem_filter.mpr ⟨mem_univ _, hy⟩
    rw [hw, mem_singleton] at this
    exact this
  let m : V → V := fun v => (huniq v).choose
  have hm_adj : ∀ v, G.Adj v (m v) ∧ G.Adj (m v) v := fun v => (huniq v).choose_spec.1
  have hm_eq : ∀ v w, G.Adj v w ∧ G.Adj w v → w = m v := fun v w h => (huniq v).choose_spec.2 w h
  have hm_ne : ∀ v, m v ≠ v := fun v h => hloop v (by have := (hm_adj v).1; rwa [h] at this)
  have hm_inv : ∀ v, m (m v) = v := fun v => (hm_eq (m v) v ⟨(hm_adj v).2, (hm_adj v).1⟩).symm
  -- Asymmetric remainder A
  let A : Digraph V := { Adj := fun x y => G.Adj x y ∧ ¬ G.Adj y x }
  have hA_loop : ∀ x, ¬ A.Adj x x := fun x h => hloop x h.1
  have hA_asym : ∀ x y, A.Adj x y → ¬ A.Adj y x := fun _ _ h1 h2 => h1.2 h2.1
  have hA_out : ∀ v, (univ.filter fun w => A.Adj v w).card = 2 := by
    intro v
    let O := univ.filter (G.Adj v)
    let I := univ.filter (fun w => G.Adj w v)
    have ho : (univ.filter fun w => A.Adj v w) = O \ I := by ext w; simp [A, O, I]
    have hO := card_sdiff_add_card_inter O I
    have hinter : O ∩ I = univ.filter (fun w => G.Adj v w ∧ G.Adj w v) := by ext w; simp [O, I]
    rw [ho]; rw [hinter, hdeg1 v] at hO
    have hOc : O.card = 3 := hout v
    omega
  have hA_in : ∀ v, (univ.filter fun w => A.Adj w v).card = 2 := by
    intro v
    let O := univ.filter (G.Adj v)
    let I := univ.filter (fun w => G.Adj w v)
    have hi : (univ.filter fun w => A.Adj w v) = I \ O := by ext w; simp [A, O, I]
    have hI := card_sdiff_add_card_inter I O
    have hinter : I ∩ O = univ.filter (fun w => G.Adj v w ∧ G.Adj w v) := by ext w; simp [O, I, and_comm]
    rw [hi]; rw [hinter, hdeg1 v] at hI
    have hIc : I.card = 3 := hin v
    omega
  have hA_bal : ∀ v, (univ.filter fun w => A.Adj v w).card = (univ.filter fun w => A.Adj w v).card := by
    intro v; rw [hA_out v, hA_in v]
  have hA_no_m : ∀ x, ¬ A.Adj x (m x) := fun x h => h.2 (hm_adj x).2
  -- Get a directed 3-cycle in A
  obtain ⟨a, b, c, hab, hbc, hac, hAab, hAbc, hAca⟩ :=
    octahedron_has_triangle A m hm_ne hm_inv hcard hA_loop hA_asym hA_no_m hA_out hA_in
  let c1 : Fin 3 → V := ![a, b, c]
  have hc1 : IsDirectedCycle A c1 := by
    refine ⟨by omega, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [c1] at hij ⊢
      · exact (hab hij).elim
      · exact (hac hij).elim
      · exact (hab hij.symm).elim
      · exact (hbc hij).elim
      · exact (hac hij.symm).elim
      · exact (hbc hij.symm).elim
    · intro i
      fin_cases i
      · change A.Adj (c1 0) (c1 1); exact hAab
      · change A.Adj (c1 1) (c1 2); exact hAbc
      · change A.Adj (c1 2) (c1 0); exact hAca
  -- Pick a vertex w ∉ {a, b, c}
  have hex_w : ∃ w : V, w ∉ Set.range c1 := by
    have hlt : ({a, b, c} : Finset V).card < (univ : Finset V).card := by
      rw [card_univ, hcard]
      exact lt_of_le_of_lt card_le_three (by omega)
    obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨w, ?_⟩
    rintro ⟨i, rfl⟩
    fin_cases i <;> simp [c1] at hw
  obtain ⟨w, hw_not⟩ := hex_w
  -- Delete arcSet c1 from A to obtain A'
  let A' : Digraph V := { Adj := fun x y => A.Adj x y ∧ (x, y) ∉ arcSet c1 }
  have hA'_loop : ∀ x, ¬ A'.Adj x x := fun x h => hA_loop x h.1
  have hA'_out_card : ∀ x,
      (univ.filter fun y => A'.Adj x y).card + (if x ∈ Set.range c1 then 1 else 0) =
        (univ.filter fun y => A.Adj x y).card := by
    intro x
    by_cases hx : x ∈ Set.range c1
    · rw [if_pos hx]
      obtain ⟨i, rfl⟩ := hx
      have hmem : c1 (finRotate 3 i) ∈ univ.filter fun y => A.Adj (c1 i) y :=
        mem_filter.mpr ⟨mem_univ _, hc1.2.2 i⟩
      have hset : (univ.filter fun y => A'.Adj (c1 i) y) =
          (univ.filter fun y => A.Adj (c1 i) y).erase (c1 (finRotate 3 i)) := by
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
      obtain ⟨i0, hi0⟩ := (finRotate 3).surjective i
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
          have hrot : finRotate 3 j = finRotate 3 i0 := hc1.2.1 (by rw [hi0]; exact hj)
          have hji : j = i0 := (finRotate 3).injective hrot
          subst hji
          exact hne hyeq.symm
      rw [hset, card_erase_add_one hmem]
    · rw [if_neg hx, add_zero]
      have hset : (univ.filter fun y => A'.Adj y x) = univ.filter fun y => A.Adj y x := by
        ext y
        simp only [mem_filter, mem_univ, true_and, A', arcSet, Set.mem_range, Prod.mk.injEq,
          not_exists, not_and, and_iff_left_iff_imp]
        intro _ j _ hj
        exact hx ⟨finRotate 3 j, hj⟩
      rw [hset]
  have hA'_bal : ∀ x, (univ.filter fun y => A'.Adj x y).card = (univ.filter fun y => A'.Adj y x).card := by
    intro x
    have ho := hA'_out_card x
    have hi := hA'_in_card x
    have hb := hA_bal x
    omega
  have hw_deg : 2 ≤ (univ.filter fun y => A'.Adj w y).card := by
    have ho := hA'_out_card w
    rw [if_neg hw_not, add_zero, hA_out w] at ho
    omega
  -- Peel 2 more arc-disjoint directed cycles from A'
  obtain ⟨plen, pcyc, hpc, hpdis⟩ := peel_cycles 2 A' hA'_loop hA'_bal ⟨w, hw_deg⟩
  have hpc_A : ∀ j : Fin 2, IsDirectedCycle A (pcyc j) := fun j =>
    ⟨(hpc j).1, (hpc j).2.1, fun i => ((hpc j).2.2 i).1⟩
  have hdis_p1 : ∀ j : Fin 2, Disjoint (arcSet (pcyc j)) (arcSet c1) := by
    intro j
    rw [Set.disjoint_left]
    rintro p ⟨i, hi⟩ hp1
    have hnot : p ∉ arcSet c1 := by
      have := ((hpc j).2.2 i).2
      dsimp only at hi
      rwa [hi] at this
    exact hnot hp1
  obtain ⟨alen, acyc, hac_A, hadis_A⟩ := append_cycle plen pcyc hpc_A hpdis c1 hc1 hdis_p1
  -- Pack the 3 digons
  let R : Set (Sym2 V) := {e | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u}
  let Rf : Finset (Sym2 V) := (Set.toFinite R).toFinset
  have hd_eq : Rf.card = 3 := by
    rw [← Set.ncard_eq_toFinset_card R (Set.toFinite R)]
    exact hd3
  let eqv : Fin 3 ≃ Rf := (Fintype.equivFinOfCardEq (by simp [hd_eq])).symm
  let digonPair : Fin 3 → V × V := fun j =>
    let he : ∃ u v, (eqv j).1 = s(u, v) ∧ G.Adj u v ∧ G.Adj v u :=
      (Set.Finite.mem_toFinset (Set.toFinite R)).mp (eqv j).2
    (he.choose, he.choose_spec.choose)
  have digonSpec : ∀ j : Fin 3,
      (eqv j).1 = s((digonPair j).1, (digonPair j).2) ∧
      G.Adj (digonPair j).1 (digonPair j).2 ∧
      G.Adj (digonPair j).2 (digonPair j).1 := by
    intro j
    let he : ∃ u v, (eqv j).1 = s(u, v) ∧ G.Adj u v ∧ G.Adj v u :=
      (Set.Finite.mem_toFinset (Set.toFinite R)).mp (eqv j).2
    exact he.choose_spec.choose_spec
  let dc : Fin 3 → Fin 2 → V := fun j => ![(digonPair j).1, (digonPair j).2]
  have hdc : ∀ j : Fin 3, IsDirectedCycle G (dc j) := by
    intro j
    have ⟨_, huv, hvu⟩ := digonSpec j
    have hne : (digonPair j).1 ≠ (digonPair j).2 := fun h => hloop _ (h ▸ huv)
    refine ⟨le_rfl, ?_, ?_⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp [dc] at hxy ⊢
      · exact (hne hxy).elim
      · exact (hne hxy.symm).elim
    · intro x
      fin_cases x
      · change G.Adj (dc j 0) (dc j 1); exact huv
      · change G.Adj (dc j 1) (dc j 0); exact hvu
  have hdc_sym : ∀ j : Fin 3, ∀ p ∈ arcSet (dc j),
      s(p.1, p.2) = (eqv j).1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 p.1 := by
    intro j p hp
    rcases hp with ⟨x, rfl⟩
    have ⟨hs, huv, hvu⟩ := digonSpec j
    fin_cases x
    · exact ⟨hs.symm, huv, hvu⟩
    · refine ⟨?_, hvu, huv⟩
      change s((digonPair j).2, (digonPair j).1) = (eqv j).1
      rw [Sym2.eq_swap]
      exact hs.symm
  have hddis : ∀ i j : Fin 3, i ≠ j → Disjoint (arcSet (dc i)) (arcSet (dc j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    have hi := (hdc_sym i p hpi).1
    have hj := (hdc_sym j p hpj).1
    exact hij (eqv.injective (Subtype.ext (hi.symm.trans hj)))
  have hac_G : ∀ j : Fin 3, IsDirectedCycle G (acyc j) := fun j =>
    ⟨(hac_A j).1, (hac_A j).2.1, fun i => ((hac_A j).2.2 i).1⟩
  have hdis_da : ∀ (i : Fin 3) (j : Fin 3), Disjoint (arcSet (dc i)) (arcSet (acyc j)) := by
    intro i j
    rw [Set.disjoint_left]
    rintro p hp ⟨x, hx⟩
    have hsym := (hdc_sym i p hp).2.2
    have hnot : ¬ G.Adj p.2 p.1 := by
      have := ((hac_A j).2.2 x).2
      rw [← hx]
      exact this
    exact hnot hsym
  change ∃ (len : Fin (3 + 3) → ℕ) (cyc : ∀ j, Fin (len j) → V),
    (∀ j, IsDirectedCycle G (cyc j)) ∧
    ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))
  let len : Fin (3 + 3) → ℕ := Fin.addCases (fun _ : Fin 3 => 2) alen
  let cyc : ∀ j : Fin (3 + 3), Fin (len j) → V :=
    Fin.addCases (motive := fun j => Fin (len j) → V)
      (fun i => cast (by simp [len]) (dc i))
      (fun j => cast (by simp only [len, Fin.addCases_right]) (acyc j))
  refine ⟨len, cyc, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [cyc, Fin.addCases_left]
      exact isDirectedCycle_cast (by simp [len]) (dc i) (hdc i)
    · simp only [cyc, Fin.addCases_right]
      exact isDirectedCycle_cast (by simp only [len, Fin.addCases_right]) (acyc i) (hac_G i)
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
        rw [arcSet_cast (by simp [len]) (dc i'),
          arcSet_cast (by simp only [len, Fin.addCases_right]) (acyc j')]
        exact hdis_da i' j'
    · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
      · intro _
        simp only [cyc, Fin.addCases_left, Fin.addCases_right]
        rw [arcSet_cast (by simp only [len, Fin.addCases_right]) (acyc i'),
          arcSet_cast (by simp [len]) (dc j')]
        exact (hdis_da j' i').symm
      · intro h
        have h' : i' ≠ j' := fun heq => h (by rw [heq])
        simp only [cyc, Fin.addCases_right]
        rw [arcSet_cast (by simp only [len, Fin.addCases_right]) (acyc i'),
          arcSet_cast (by simp only [len, Fin.addCases_right]) (acyc j')]
        exact hadis_A i' j' h'

end OMA.P_opg_h2_r1_h1_r1_h1

theorem OMA.solution : OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H1_R1_H2_R1_H1_R1.H1 :=
  OMA.P_opg_h2_r1_h1_r1_h1.main
