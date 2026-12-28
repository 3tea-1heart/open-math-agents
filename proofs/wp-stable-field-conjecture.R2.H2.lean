import OMAReductions.R_wp_stable_field_conjecture_R2

theorem OMA.solution : OMA.R_wp_stable_field_conjecture_R2.H2 := by
  intro K _ hc
  exact absurd ⟨0⟩ hc
