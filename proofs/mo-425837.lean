import OMAStatements.S_mo_425837

theorem OMA.solution : type_of% @OMA.S_mo_425837.main := by
  intro Q b hQ
  rw [hQ]
  have hsq : (b ^ 2 + 1) ^ 2 - 4 * b ^ 2 = (b ^ 2 - 1) ^ 2 := by
    have h1 : (b ^ 2 + 1) ^ 2 = (b ^ 2 + 1) * (b ^ 2 + 1) := by simp [Int.pow_succ, Int.pow_zero]
    have h2 : (b ^ 2 - 1) ^ 2 = (b ^ 2 - 1) * (b ^ 2 - 1) := by simp [Int.pow_succ, Int.pow_zero]
    rw [h1, h2]
    simp [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    omega
  have hnonneg : (b ^ 2 - 1) ^ 2 ≥ 0 := by
    have h2 : (b ^ 2 - 1) ^ 2 = (b ^ 2 - 1) * (b ^ 2 - 1) := by simp [Int.pow_succ, Int.pow_zero]
    rw [h2]
    by_cases ht : b ^ 2 - 1 ≥ 0
    · exact Int.mul_nonneg ht ht
    · have hneg : -(b ^ 2 - 1) ≥ 0 := by omega
      have hmul := Int.mul_nonneg hneg hneg
      simp only [Int.neg_mul_neg] at hmul
      exact hmul
  omega
