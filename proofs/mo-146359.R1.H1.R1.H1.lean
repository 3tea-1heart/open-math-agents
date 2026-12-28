import OMAReductions.R_mo_146359_R1_H1_R1


private lemma card_partition_zero : Fintype.card (Nat.Partition 0) = 1 := by
  refine Fintype.card_eq_one_iff.mpr ⟨⟨0, fun {x} hx => by simp at hx, rfl⟩, fun p => ?_⟩
  ext1
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  have hpos : 0 < x := p.parts_pos hx
  have hle : x ≤ 0 := (Multiset.le_sum_of_mem hx).trans p.parts_sum.le
  omega

private lemma card_partition_one : Fintype.card (Nat.Partition 1) = 1 := by
  refine Fintype.card_eq_one_iff.mpr
    ⟨⟨{1}, fun {x} hx => by simp at hx; omega, by simp⟩, fun p => ?_⟩
  ext1
  rcases Multiset.empty_or_exists_mem p.parts with hemp | ⟨x, hx⟩
  · have hs := p.parts_sum
    rw [hemp, Multiset.sum_zero] at hs
    omega
  · rcases Multiset.exists_cons_of_mem hx with ⟨t, ht⟩
    have hs := p.parts_sum
    rw [ht, Multiset.sum_cons] at hs
    have hxpos : 0 < x := p.parts_pos hx
    have ht0 : t.sum = 0 := by omega
    have hx1 : x = 1 := by omega
    have htz : t = 0 := Multiset.eq_zero_of_forall_notMem fun y hy => by
      have hypos : 0 < y := p.parts_pos (by rw [ht]; exact Multiset.mem_cons_of_mem hy)
      have hyle : y ≤ t.sum := Multiset.le_sum_of_mem hy
      omega
    rw [ht, hx1, htz]
    rfl

theorem OMA.solution : OMA.R_mo_146359_R1_H1_R1.H1 := by
  refine ⟨card_partition_zero, card_partition_one, ?_⟩
  intro N hN
  dsimp only
  have hemp : (Finset.range N).filter (fun i => Fintype.card (Nat.Partition i) % 2 = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i hi
    rw [Finset.mem_range] at hi
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · rw [card_partition_zero]; decide
    · rw [card_partition_one]; decide
  rw [hemp, Finset.prod_empty]
  exact one_ne_zero
