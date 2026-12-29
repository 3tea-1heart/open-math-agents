import OMAReductions.R_oeis_a002450_R1_H2_R3_H2_R1

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R3_H2_R1.H1 := by
  intro x a hle _ hge
  have h1 := hge 1
  omega
