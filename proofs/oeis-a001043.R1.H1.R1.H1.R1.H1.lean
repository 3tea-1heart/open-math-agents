import OMAReductions.R_oeis_a001043_R1_H1_R1_H1_R1

-- Step oeis-a001043.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a001043.R1.H1.R1.H1.R1
-- Credit: @huurou
-- H1 := ∀ q : ℚ, q ≤ 0 → 0 < q → HasPrimeBlockExpansion 2 q

theorem OMA.solution : OMA.R_oeis_a001043_R1_H1_R1_H1_R1.H1 := by
  intro q hNonpositive hPositive
  exact (not_lt_of_ge hNonpositive hPositive).elim

