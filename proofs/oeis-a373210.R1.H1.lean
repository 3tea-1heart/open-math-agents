import OMAReductions.R_oeis_a373210_R1

theorem OMA.solution : OMA.R_oeis_a373210_R1.H1 := by
  intro n hn4
  have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, le_rfl, fun j hj => by omega, by norm_num⟩
  · refine ⟨3, by omega, fun j hj => ?_, by norm_num⟩
    have hj0 : j = 0 := by omega
    subst hj0; norm_num
  · refine ⟨5, by omega, fun j hj => ?_, by norm_num⟩
    have hc2 : j = 0 ∨ j = 1 := by omega
    rcases hc2 with rfl | rfl <;> norm_num
  · refine ⟨10, by omega, fun j hj => ?_, by norm_num⟩
    have hc3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hc3 with rfl | rfl | rfl <;> norm_num
  · refine ⟨9, by omega, fun j hj => ?_, by norm_num⟩
    have hc4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hc4 with rfl | rfl | rfl | rfl <;> norm_num
