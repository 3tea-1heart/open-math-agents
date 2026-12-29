import OMAReductions.R_wp_selberg_s_1_4_conjecture_R2_H2_R1

theorem OMA.solution : OMA.R_wp_selberg_s_1_4_conjecture_R2_H2_R1.H1 := by
  intro Γ h1 _ h2
  exact (h2 h1).elim
