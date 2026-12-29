import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R3_H2_R1

-- Step LatinSquare.latinSquareNearTransversal.R3.H2.R1.H1: hypothesis H1 of reduction LatinSquare.latinSquareNearTransversal.R3.H2.R1
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_LatinSquare_latinSquareNearTransversal_R3_H2_R1.H1 := by
  intro m R J B b hrow hout
  classical
  let P := R ×ˢ J
  let I := P.image b
  have hfib : ∀ s ∈ I, (P.filter fun p => b p = s).card ≤ 1 + if s ∈ B then R.card - 1 else 0 := by
    intro s hs
    obtain ⟨q, hq, hqs⟩ := Finset.mem_image.mp hs
    by_cases hB : s ∈ B
    · rw [if_pos hB]
      have hle : (P.filter fun p => b p = s).card ≤ R.card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · intro p hp p' hp' he
          obtain ⟨hpP, hps⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpP', hps'⟩ := Finset.mem_filter.mp hp'
          obtain ⟨r, j⟩ := p
          obtain ⟨r', j'⟩ := p'
          simp only at he
          subst he
          obtain ⟨hr, hj⟩ := Finset.mem_product.mp hpP
          have hj' := (Finset.mem_product.mp hpP').2
          have := hrow r hr hj hj' (hps.trans hps'.symm)
          simp only at this
          rw [this]
      have hpos : 0 < R.card := Finset.card_pos.mpr ⟨q.1, (Finset.mem_product.mp hq).1⟩
      omega
    · rw [if_neg hB, add_zero]
      refine Finset.card_le_one.mpr ?_
      intro p hp p' hp'
      obtain ⟨hpP, hps⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpP', hps'⟩ := Finset.mem_filter.mp hp'
      apply hout
      · exact Finset.mem_filter.mpr ⟨hpP, hps ▸ hB⟩
      · exact Finset.mem_filter.mpr ⟨hpP', hps' ▸ hB⟩
      · exact hps.trans hps'.symm
  have hsum : P.card = ∑ s ∈ I, (P.filter fun p => b p = s).card :=
    Finset.card_eq_sum_card_image b P
  have hbound : P.card ≤ ∑ s ∈ I, (1 + if s ∈ B then R.card - 1 else 0) := by
    rw [hsum]
    exact Finset.sum_le_sum hfib
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hbound
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hbound
  have hsub : (I.filter fun s => s ∈ B).card ≤ B.card :=
    Finset.card_le_card fun s hs => (Finset.mem_filter.mp hs).2
  have hmul : (I.filter fun s => s ∈ B).card * (R.card - 1) ≤ (R.card - 1) * B.card := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hsub
  rw [← Finset.card_product]
  exact hbound.trans (Nat.add_le_add_left hmul _)
