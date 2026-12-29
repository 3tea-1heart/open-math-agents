import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H3_R1_H1_R1

-- Step EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H3.R1.H1.R1
-- Credit: @yidakra
-- Two hypotheses give incompatible numeric bounds on n (lower 300, upper 7), so the step holds vacuously.

theorem OMA.solution : OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H3_R1_H1_R1.H2 := by
  intro x0
  intros
  exfalso
  omega
