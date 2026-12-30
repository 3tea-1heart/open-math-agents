import OMAStatements.S_mo_133218

theorem OMA.solution : type_of% @OMA.S_mo_133218.main := by
  intro n a b ha hb hn
  by_cases h : a ≤ b
  · refine ⟨a, ha, ⟨b, hn⟩, ?_⟩
    rw [hn]
    exact Nat.mul_le_mul_left a h
  · have hba : b ≤ a := by omega
    refine ⟨b, hb, ⟨a, by rw [hn, Nat.mul_comm]⟩, ?_⟩
    rw [hn]
    exact Nat.mul_le_mul_right b hba
