import OMAReductions.R_wp_connellys_blooming_conjecture_R2

theorem OMA.solution : OMA.R_wp_connellys_blooming_conjecture_R2.H2 := by
  intro vertices hne hint
  have hemp : vertices = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
  subst hemp
  simp at hint
