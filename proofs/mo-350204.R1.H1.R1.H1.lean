import OMAReductions.R_mo_350204_R1_H1_R1

-- Step mo-350204.R1.H1.R1.H1: hypothesis H1 of reduction mo-350204.R1.H1.R1
-- Credit: @benfavre

theorem OMA.solution : OMA.R_mo_350204_R1_H1_R1.H1 := by
  intro q hle hpos
  exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl 0)
