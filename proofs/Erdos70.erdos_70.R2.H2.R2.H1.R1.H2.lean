import OMAReductions.R_Erdos70_erdos_70_R2_H2_R2_H1_R1

-- Credit: @adavidzh
-- Source: https://erdosproblems.com/70

theorem OMA.solution : OMA.R_Erdos70_erdos_70_R2_H2_R2_H1_R1.H2 := by
  intro β n hne heq _ _ _
  exact (hne heq).elim

