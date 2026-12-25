import OMAReductions.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos242.erdos_242.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1: vacuous; p ≤ 300 and p % 840 ∈ {289, 529} force p = 289 = 17^2, not prime.

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p h1 h2 h3
  exfalso
  have hp : p = 289 := by omega
  subst hp
  norm_num at h2
