import OMAReductions.R_oeis_a006884_R1_H3_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a006884_R1_H3_R1_H3_R1.H1 := by
  intro n h1 h2 _ h4
  exact absurd h4 (by omega)
