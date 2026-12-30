import OMAReductions.R_oeis_a390352_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a390352_R1_H1_R1.H1 := by
  intro r hle hpos
  exact False.elim ((lt_irrefl (0 : ℚ)) (lt_of_lt_of_le hpos hle))
