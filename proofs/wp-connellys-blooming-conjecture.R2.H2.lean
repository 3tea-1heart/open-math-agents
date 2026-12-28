import OMAReductions.R_wp_connellys_blooming_conjecture_R2

theorem OMA.solution : OMA.R_wp_connellys_blooming_conjecture_R2.H2 := by
  intro vertices hne
  have hemp : vertices = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
  subst hemp
  dsimp only
  intro hint
  simp only [Finset.coe_empty, convexHull_empty, interior_empty, Set.not_nonempty_empty] at hint
