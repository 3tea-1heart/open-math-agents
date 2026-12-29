import OMAReductions.R_oeis_a024451_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a024451.R1.H3.R1.H2.R1.H2.R1.H1: vacuous, since 300 < r, r ≤ 600 and 1000000 < r cannot hold together.

theorem OMA.solution : OMA.R_oeis_a024451_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro r n _ hle _ hbig
  omega
