import OMAReductions.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1_H3_R1_H2_R1

-- Step oeis-a246133.R1.H1.R2.H2.R1.H3.R1.H3.R1.H2.R1.H1: vacuous (p <= 300 and 2457600 <= p).

theorem OMA.solution : OMA.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro p h1 _ h2
  exfalso
  omega
