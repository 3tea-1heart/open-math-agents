import OMAReductions.R_oeis_a066435_R1_H1_R1_H3_R1

-- Step oeis-a066435.R1.H1.R1.H3.R1.H1: vacuous window: e <= 300 contradicts 3000 < e.

theorem OMA.solution : OMA.R_oeis_a066435_R1_H1_R1_H3_R1.H1 := by
  intro e o he h
  exact absurd h (by omega)
