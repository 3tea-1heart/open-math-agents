import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro G _ _ _ n hG _ hn hlt hdvd hnp
  exfalso
  rw [Nat.card_eq_fintype_card] at hlt hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    by_contra h
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> omega
  have h5 : n ≤ 5 := by nlinarith
  apply hnp
  interval_cases n
  · exact (Nat.prime_two).isPrimePow
  · exact (Nat.prime_three).isPrimePow
  · exact ⟨2, 2, Nat.prime_two.prime, by norm_num, by norm_num⟩
  · exact (Nat.prime_five).isPrimePow
