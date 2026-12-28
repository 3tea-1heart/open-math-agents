import OMAReductions.R_Erdos769_erdos_769_variants_growth_rate_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos769_erdos_769_variants_growth_rate_R2_H1_R1.H1 := by
  unfold OMA.R_Erdos769_erdos_769_variants_growth_rate_R2_H1_R1.H1
  intro x h1 h2
  exfalso
  have := Real.exp_pos 40
  linarith
