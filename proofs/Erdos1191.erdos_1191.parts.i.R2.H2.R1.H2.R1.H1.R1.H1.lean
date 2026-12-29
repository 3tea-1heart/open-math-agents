import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H2_R1_H2_R1_H1_R1

-- Credit: @mucoucah
-- Source: https://erdosproblems.com/1191

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro A hz _ hp
  exact (not_le_of_gt (by decide : 0 < (1:ℕ)) (hp 0 hz)).elim
