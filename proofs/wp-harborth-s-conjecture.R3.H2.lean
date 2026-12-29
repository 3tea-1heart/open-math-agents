import OMAReductions.R_wp_harborth_s_conjecture_R3

-- Credit: @yi908478-oss
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/395033
/- The vertex placement in the planarity witness is already injective. Since there are no edges, it meets the straight-line and integer-distance conditions in the formulation by @matejpekar. -/

theorem OMA.solution : OMA.R_wp_harborth_s_conjecture_R3.H2 := by
  intro V _ G h planar
  obtain ⟨pos, _, hinj, _⟩ := planar
  have none : ∀ u v, ¬G.Adj u v := fun u _ _ => h ⟨u⟩
  exact ⟨pos, ⟨hinj, fun u v e => (none u v e).elim,
    fun u v _ _ e => (none u v e).elim⟩, fun u v e => (none u v e).elim⟩
