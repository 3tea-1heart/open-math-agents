import OMAReductions.R_oeis_a002048_R1_H1_R1

-- The defining condition requires every segmented number to be positive.
theorem OMA.solution : OMA.R_oeis_a002048_R1_H1_R1.H1 := by
  intro S hzero hS
  have h : 1 ≤ (0 : ℕ) := ((hS 0).mp hzero).1
  exact (Nat.not_succ_le_zero 0 h).elim
