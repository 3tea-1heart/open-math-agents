import OMAReductions.R_oeis_a099019_R1_H2_R1_H1_R1

-- Step oeis-a099019.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a099019.R1.H2.R1.H1.R1
-- Credit: @AIandLabor

theorem OMA.solution : OMA.R_oeis_a099019_R1_H2_R1_H1_R1.H1 := by
  intro n hn hn0
  exfalso
  omega
