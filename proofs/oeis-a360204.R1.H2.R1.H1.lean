import OMAReductions.R_oeis_a360204_R1_H2_R1

-- Credit: @Alienchisel
-- Source: https://oeis.org/A360204 (Peter Luschny)

theorem OMA.solution : OMA.R_oeis_a360204_R1_H2_R1.H1 := by
  intro n hn hu _ _ _ _ h
  apply h
  by_cases h1 : n ≤ 1000055
  · exact ⟨999983, by norm_num, by omega, by omega⟩
  by_cases h2 : n ≤ 1000111
  · exact ⟨1000039, by norm_num, by omega, by omega⟩
  by_cases h3 : n ≤ 1000171
  · exact ⟨1000099, by norm_num, by omega, by omega⟩
  by_cases h4 : n ≤ 1000243
  · exact ⟨1000171, by norm_num, by omega, by omega⟩
  exact ⟨1000231, by norm_num, by omega, by omega⟩

