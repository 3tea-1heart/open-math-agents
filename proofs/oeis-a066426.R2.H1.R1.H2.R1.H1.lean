import OMAReductions.R_oeis_a066426_R2_H1_R1_H2_R1

-- Step oeis-a066426.R2.H1.R1.H2.R1.H1: vacuous: no o <= 300 has 7 distinct prime factors (2*3*5*7*11*13*17 > 300); kernel check per case.

theorem OMA.solution : OMA.R_oeis_a066426_R2_H1_R1_H2_R1.H1 := by
  intro o ho _ _ _ _ hc
  exfalso
  interval_cases o <;> revert hc <;> decide +kernel
