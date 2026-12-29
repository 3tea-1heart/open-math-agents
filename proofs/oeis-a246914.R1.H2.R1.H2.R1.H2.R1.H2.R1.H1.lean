import OMAReductions.R_oeis_a246914_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a246914.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: vacuous window: p <= 300 contradicts 10^189 < p.

theorem OMA.solution : OMA.R_oeis_a246914_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p k hp _ _ _ h
  have hb : (300 : ℕ) < (10 : ℕ) ^ 189 := by norm_num
  exact absurd h (by omega)
