import OMAReductions.R_oeis_a303403_R1_H2_R1

-- Step oeis-a303403.R1.H2.R1.H1: vacuous window; n ≤ 300 contradicts the hypothesis 100000 < n.

theorem OMA.solution : OMA.R_oeis_a303403_R1_H2_R1.H1 := by
  intro n h1 _ hk
  exfalso
  omega
