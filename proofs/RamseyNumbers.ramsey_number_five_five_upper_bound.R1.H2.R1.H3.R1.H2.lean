import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H2_R1_H3_R1

-- Step RamseyNumbers.ramsey_number_five_five_upper_bound.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction RamseyNumbers.ramsey_number_five_five_upper_bound.R1.H2.R1.H3.R1
-- Credit: @yidakra
-- The hypotheses bound n from below by 321 and from above by 24, so the step holds vacuously.

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H2_R1_H3_R1.H2 := by
  intro n
  intros
  exfalso
  omega
