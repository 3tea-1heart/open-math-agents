import OMAReductions.R_oeis_a398769_R2_H2_R1
import Mathlib

-- Step oeis-a398769.R2.H2.R1.H1
-- Credit: @AIandLabor

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a398769_R2_H2_R1.H1 := by
  intro k hk hodd hdvd h5
  interval_cases k <;> revert hodd hdvd h5 <;> decide +kernel
