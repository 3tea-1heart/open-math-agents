import OMAReductions.R_oeis_a075248_R1_H2_R1_H2_R1

-- Step oeis-a075248.R1.H2.R1.H2.R1.H1: vacuous: p = 1 mod 1260 and p <= 300 force p = 1, which is not prime.

theorem OMA.solution : OMA.R_oeis_a075248_R1_H2_R1_H2_R1.H1 := by
  intro p hp hpr h
  exfalso
  have : p = 1 := by omega
  subst this
  norm_num at hpr
