import OMAReductions.R_mo_278287_R1

theorem OMA.solution : OMA.R_mo_278287_R1.H2 := by
  intro ℱ hne
  have hemp : ℱ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
  refine ⟨∅, by simp, fun m G => ?_⟩
  simp [hemp]
