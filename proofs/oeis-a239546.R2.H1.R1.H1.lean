import OMAReductions.R_oeis_a239546_R2_H1_R1

-- Step oeis-a239546.R2.H1.R1.H1: vacuous: no odd m <= 300 is perfect (each case decided by the kernel).

theorem OMA.solution : OMA.R_oeis_a239546_R2_H1_R1.H1 := by
  intro m hm hp hodd
  exfalso
  unfold Nat.Perfect at hp
  interval_cases m <;> revert hodd hp <;> decide +kernel
