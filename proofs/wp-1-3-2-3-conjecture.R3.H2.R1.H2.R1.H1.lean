import OMAReductions.R_wp_1_3_2_3_conjecture_R3_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Count the linear extensions at the point where a chain of elements
incomparable with a fixed vertex crosses the two-thirds threshold. -/

open Finset

private theorem swapAdjacent {α : Type} [PartialOrder α] [DecidableEq α] {n : ℕ}
    {a v : α} (inc : ¬ a ≤ v ∧ ¬ v ≤ a) (r : α ≃ Fin n)
    (hr : ∀ i j, i < j → r i < r j) (h : r a < r v)
    (adj : ¬ ∃ z, r a < r z ∧ r z < r v) :
    ∀ i j, i < j → r (Equiv.swap a v i) < r (Equiv.swap a v j) := by
  intro i j hij
  have h' := hr i j hij
  by_cases ia : i = a
  · subst i
    have ne : j ≠ v := fun e => inc.1 (e ▸ hij.le)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij.ne' ne]
    exact lt_of_not_ge fun e => adj ⟨j, h', lt_of_le_of_ne e (r.injective.ne ne)⟩
  by_cases jv : j = v
  · subst j
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ia hij.ne]
    exact lt_of_not_ge fun e => adj ⟨i, lt_of_le_of_ne e (r.injective.ne (Ne.symm ia)), h'⟩
  have hi : r (Equiv.swap a v i) ≤ r i := by
    by_cases e : i = v
    · subst i
      simpa using h.le
    rw [Equiv.swap_apply_of_ne_of_ne ia e]
  have hj : r j ≤ r (Equiv.swap a v j) := by
    by_cases e : j = a
    · subst j
      simpa using h.le
    rw [Equiv.swap_apply_of_ne_of_ne e jv]
  exact lt_of_le_of_lt hi (lt_of_lt_of_le h' hj)

private theorem widthTwo {α : Type} [PartialOrder α] [Fintype α] {n : ℕ}
    (F : Finset (α ≃ Fin n))
    (memF : ∀ r, r ∈ F ↔ ∀ i j, i < j → r i < r j)
    (nt : ¬ ∀ i j : α, i ≤ j ∨ j ≤ i)
    (width : ¬ ∃ a b c : α, ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b ∧ ¬ a ≤ c ∧ ¬ c ≤ a)
    (pos : 1 ≤ F.card) :
    ∃ i j : α, i ≠ j ∧
      1 / 3 ≤ ((F.filter fun r => r i < r j).card : ℚ) / F.card ∧
      ((F.filter fun r => r i < r j).card : ℚ) / F.card ≤ 2 / 3 := by
  classical
  let inc (x y : α) := ¬ x ≤ y ∧ ¬ y ≤ x
  let cnt (x y : α) := (F.filter fun r => r x < r y).card
  obtain ⟨p,hp⟩ := card_pos.mp pos
  have ord := (memF p).mp hp
  have ltRank (r : α ≃ Fin n) (hr : r ∈ F) (i j : α) (h : r i < r j) : ¬ j ≤ i := by
    intro le
    exact h.not_ge ((memF r).mp hr j i (lt_of_le_of_ne le (r.injective.ne_iff.mp h.ne'))).le
  -- The earliest incomparable pair has only universally comparable predecessors.
  push Not at nt
  obtain ⟨i,j,hij,hji⟩ := nt
  obtain ⟨x,hx,mx⟩ := exists_min_image (univ.filter fun a => ∃ b, inc a b) p
    ⟨i,mem_filter.mpr ⟨mem_univ _, j,hij,hji⟩⟩
  obtain ⟨z,hz⟩ := (mem_filter.mp hx).2
  obtain ⟨y,hy,my⟩ := exists_min_image (univ.filter fun b => inc x b) p
    ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  have xy := (mem_filter.mp hy).2
  have prevX (w : α) (hw : w < x) (t : α) : w ≤ t ∨ t ≤ w := by
    by_contra! e
    exact (ord w x hw).not_ge (mx w (mem_filter.mpr ⟨mem_univ _,t,e⟩))
  have prevY (w : α) (hw : w < y) (t : α) : w ≤ t ∨ t ≤ w := by
    have e : ¬ x ≤ w := fun e => xy.1 (le_trans e hw.le)
    apply prevX w _ t
    refine lt_of_le_not_ge ?_ e
    exact of_not_not fun e' => (ord w y hw).not_ge (my w (mem_filter.mpr ⟨mem_univ _,e,e'⟩))
  by_contra none
  have dich (a b : α) (ne : a ≠ b) : 3 * cnt a b < F.card ∨ 2 * F.card < 3 * cnt a b := by
    by_contra! h
    have fp : (0 : ℚ) < F.card := by exact_mod_cast (show 0 < F.card from pos)
    apply none
    refine ⟨a,b,ne,?_,?_⟩
    · rw [div_le_div_iff₀ (by norm_num) fp, one_mul, mul_comm]
      exact_mod_cast h.1
    · rw [div_le_div_iff₀ fp (by norm_num), mul_comm]
      exact_mod_cast h.2
  have complement (a b : α) (ne : a ≠ b) : cnt a b + cnt b a = F.card := by
    have e : (F.filter fun r => r b < r a) = F.filter fun r => ¬ r a < r b := by
      refine filter_congr fun r _ => ⟨fun h => h.not_gt, fun h => ?_⟩
      exact lt_of_le_of_ne (le_of_not_gt h) (r.injective.ne (Ne.symm ne))
    unfold cnt
    rw [e,card_filter_add_card_filter_not]
  have start : ∃ u v, inc u v ∧ (∀ w, w < v → ∀ t, w ≤ t ∨ t ≤ w) ∧
      2 * F.card < 3 * cnt u v := by
    have ne : x ≠ y := fun e => xy.1 e.le
    rcases dich x y ne with h | h
    · have eq := complement x y ne
      exact ⟨y,x,⟨xy.2,xy.1⟩,prevX,by omega⟩
    exact ⟨x,y,xy,prevY,h⟩
  obtain ⟨u,v,uv,prev,hu⟩ := start
  -- All elements incomparable with v form a chain.
  have chain {a b : α} (ha : inc a v) (hb : inc b v) : a ≤ b ∨ b ≤ a := by
    by_contra! h
    exact width ⟨a,v,b,ha.1,ha.2,hb.2,hb.1,h⟩
  obtain ⟨a,ha,ma⟩ := exists_max_image
    (univ.filter fun t => inc t v ∧ 2 * F.card < 3 * cnt t v) p
    ⟨u,mem_filter.mpr ⟨mem_univ _,uv,hu⟩⟩
  obtain ⟨av,big⟩ := (mem_filter.mp ha).2
  have ne : a ≠ v := fun e => av.1 e.le
  let S := F.filter fun r => r a < r v
  let gap := F.filter fun r => ∃ z, r a < r z ∧ r z < r v
  -- If a and v are separated, the first chain successor of a occurs before v.
  have small : 3 * gap.card < F.card := by
    by_cases empty : gap = ∅
    · simpa [empty] using (show 0 < F.card from pos)
    have mid (r : α ≃ Fin n) (hr : r ∈ F) (z : α)
        (haz : r a < r z) (hzv : r z < r v) : inc z v ∧ a < z := by
      have nv := ltRank r hr z v hzv
      have na := ltRank r hr a z haz
      have zv : inc z v := by
        refine ⟨fun h => ?_,nv⟩
        exact (prev z (lt_of_le_not_ge h nv) a).elim na fun e => av.1 (le_trans e h)
      exact ⟨zv,lt_of_le_not_ge ((chain av zv).resolve_right na) na⟩
    obtain ⟨s,hs⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨hs',z,hz,hv⟩ := mem_filter.mp hs
    obtain ⟨b,hb,mb⟩ := exists_min_image (univ.filter fun t => inc t v ∧ a < t) p
      ⟨z,mem_filter.mpr ⟨mem_univ _,mid s hs' z hz hv⟩⟩
    obtain ⟨bv,ab⟩ := (mem_filter.mp hb).2
    have low : 3 * cnt b v < F.card := by
      apply (dich b v (fun e => bv.1 e.le)).resolve_right
      exact fun h => (ord a b ab).not_ge (ma b (mem_filter.mpr ⟨mem_univ _,bv,h⟩))
    have le : gap.card ≤ cnt b v := by
      apply card_le_card
      intro r hr
      obtain ⟨hr',t,ht,hv'⟩ := mem_filter.mp hr
      have ht' := mid r hr' t ht hv'
      have bt : b ≤ t := by
        by_contra h
        have tb := lt_of_le_not_ge ((chain bv ht'.1).resolve_left h) h
        exact (ord t b tb).not_ge (mb t (mem_filter.mpr ⟨mem_univ _,ht'⟩))
      refine mem_filter.mpr ⟨hr',?_⟩
      rcases bt.eq_or_lt with eq | lt
      · exact eq.symm ▸ hv'
      exact lt_trans ((memF r).mp hr' b t lt) hv'
    omega
  -- In all remaining orders a is immediately before v, so we can swap.
  have inj : (S \ gap).card ≤ cnt v a := by
    apply card_le_card_of_injOn fun r => (Equiv.swap a v).trans r
    · intro r hr
      obtain ⟨hs,hg⟩ := mem_sdiff.mp hr
      obtain ⟨hr',hlt⟩ := mem_filter.mp hs
      have adj : ¬ ∃ z, r a < r z ∧ r z < r v :=
        fun e => hg (mem_filter.mpr ⟨hr',e⟩)
      refine mem_filter.mpr ⟨(memF _).mpr ?_,by simpa using hlt⟩
      exact swapAdjacent av r ((memF r).mp hr') hlt adj
    · intro r _ s _ eq
      apply Equiv.ext
      intro t
      simpa using congrArg (fun f : α ≃ Fin n => f (Equiv.swap a v t)) eq
  have le : cnt a v ≤ (S \ gap).card + gap.card := card_le_card_sdiff_add_card
  have eq := complement a v ne
  omega

theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R3_H2_R1_H2_R1.H1 := by
  classical
  intro n _ po nt _ width F pos
  apply @widthTwo (Fin n) po _ n F _ nt width pos
  intro r
  simp only [F, mem_filter, mem_univ, true_and]
