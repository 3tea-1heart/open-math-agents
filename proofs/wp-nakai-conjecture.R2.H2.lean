import OMAReductions.R_wp_nakai_conjecture_R2

theorem OMA.solution : OMA.R_wp_nakai_conjecture_R2.H2 := by
  intro A _ _ _ _ hc
  exact absurd ⟨0⟩ hc
