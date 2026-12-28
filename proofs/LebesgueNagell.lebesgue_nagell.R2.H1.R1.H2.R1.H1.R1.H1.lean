import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R2_H1_R1_H2_R1_H1_R1

-- Step LebesgueNagell.lebesgue_nagell.R2.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction LebesgueNagell.lebesgue_nagell.R2.H1.R1.H2.R1.H1.R1
-- Credit: @AIandLabor

theorem OMA.solution : OMA.R_LebesgueNagell_lebesgue_nagell_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro d hd hd1
  exfalso
  omega
