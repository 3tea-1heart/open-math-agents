import OMAReductions.R_mo_152889_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_mo_152889_R1_H1_R1_H1_R1.H1 := by
  intro n hle hpos
  exact (not_lt_of_ge hle hpos).elim
