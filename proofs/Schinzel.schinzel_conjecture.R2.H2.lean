import OMAReductions.R_Schinzel_schinzel_conjecture_R2

theorem OMA.solution : OMA.R_Schinzel_schinzel_conjecture_R2.H2 := by
  intro fs _ _ hne
  have hemp : fs = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
  subst hemp
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Set.setOf_true]
  exact Set.infinite_univ.to_subtype
