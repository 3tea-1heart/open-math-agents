import OMAReductions.R_Erdos70_erdos_70_R2_H2_R2_H2_R1

-- Credit: @adavidzh
-- Source: https://erdosproblems.com/70

theorem OMA.solution : OMA.R_Erdos70_erdos_70_R2_H2_R2_H2_R1.H1 := by
  intro β n h0 hne _ _ _
  exact (hne h0).elim

