import OMAReductions.R_OeisA1146_conjecture_R2_H2_R1_H2_R1_H1_R1

-- Step OeisA1146.conjecture.R2.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA1146.conjecture.R2.H2.R1.H2.R1.H1.R1
-- Credit: @AIandLabor

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro k t hk _ hk1 _ hdk hdvd _ _ _ _ _ _
  obtain ⟨c, hc⟩ := hdvd
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at hc; omega
    · exact h
  have : 65535 ≤ k - 1 := by
    rw [hc]; exact Nat.le_mul_of_pos_right _ hc1
  omega
