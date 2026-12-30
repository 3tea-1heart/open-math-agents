import OMAReductions.R_zariski_cancellation_affine_three_space_R2

theorem OMA.solution : OMA.R_zariski_cancellation_affine_three_space_R2.H2 := by
  intro A _ _ hc
  exact absurd ⟨0⟩ hc
