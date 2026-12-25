import OMAReductions.R_oeis_a002893_R2_H1_R1_H1_R1

-- Step oeis-a002893.R2.H1.R1.H1.R1.H1: vacuous window: p <= 300 rules out p = 1093 and p = 3511.

theorem OMA.solution : OMA.R_oeis_a002893_R2_H1_R1_H1_R1.H1 := by
  intro p hp h
  exfalso
  omega
