import OMAReductions.R_wpc_restriction_conjecture_R2_H2_R1_H2_R1_H2_R1

-- Step wpc-restriction-conjecture.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction wpc-restriction-conjecture.R2.H2.R1.H2.R1.H2.R1
-- Credit: @benfavre
-- H1 := OAI.RESTR_SM.m4

theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R2_H2_R1_H2_R1_H2_R1.H1 := by
  exact OAI.Analysis.Calculus.Current.phaseCutoff_contDiff

