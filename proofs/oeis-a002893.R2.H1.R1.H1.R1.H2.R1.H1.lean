import OMAReductions.R_oeis_a002893_R2_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a002893_R2_H1_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a002893_R2_H1_R1_H1_R1_H2_R1.H1
  intro p h1 h2 h3
  exfalso
  omega
