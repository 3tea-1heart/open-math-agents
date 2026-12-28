import OMAReductions.R_ABC_abc_R1_H2_R3_H1_R1

-- Step ABC.abc.R1.H2.R3.H1.R1.H1: hypothesis H1 of reduction ABC.abc.R1.H2.R3.H1.R1
-- Credit: @AIandLabor

theorem OMA.solution : OMA.R_ABC_abc_R1_H2_R3_H1_R1.H1 := by
  intro ε hε h0
  linarith
