import OMAReductions.R_Erdos52_erdos_52_R4_H1_R1

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R4_H1_R1.H1 := by
  intro ε hle hpos
  exact (not_lt_of_ge hle hpos).elim
