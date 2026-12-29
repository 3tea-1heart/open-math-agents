import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3_H1_R1_H2_R1

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3_H1_R1_H2_R1.H2 := by
  intro α Q _ _ M h1 h2 h3
  exact False.elim ((not_lt_of_ge h3) h1)
