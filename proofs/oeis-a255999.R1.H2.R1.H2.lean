import OMAReductions.R_oeis_a255999_R1_H2_R1

-- Credit: @SultanovIlnur
-- Step oeis-a255999.R1.H2.R1.H2: vacuous. The hypotheses say both 300 < a 0 and a 0 = 1.

theorem OMA.solution : OMA.R_oeis_a255999_R1_H2_R1.H2 := by
  intro a h1 h2
  exact absurd h2.1 (by omega)
