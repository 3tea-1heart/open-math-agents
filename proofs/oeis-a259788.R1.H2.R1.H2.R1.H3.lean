import OMAReductions.R_oeis_a259788_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a259788_R1_H2_R1_H2_R1.H3 := by
  intro n _ _ _
  exact ⟨8963, by omega, by omega, 4481, by norm_num, rfl, by norm_num⟩
