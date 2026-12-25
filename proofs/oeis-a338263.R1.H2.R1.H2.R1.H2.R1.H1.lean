import OMAReductions.R_oeis_a338263_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a338263.R1.H2.R1.H2.R1.H2.R1.H1: vacuous window; m ≤ 300 contradicts the hypothesis 2000 < m.

theorem OMA.solution : OMA.R_oeis_a338263_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m h1 _ hk
  exfalso
  omega
