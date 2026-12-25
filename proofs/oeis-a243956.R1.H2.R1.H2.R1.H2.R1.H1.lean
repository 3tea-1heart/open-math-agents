import OMAReductions.R_oeis_a243956_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a243956.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a243956.R1.H2.R1.H2.R1.H2.R1
-- Credit: @SultanovIlnur
-- The window 701 < n ≤ 1001 never meets the condition 1863 < n, so the claim holds vacuously.

theorem OMA.solution : OMA.R_oeis_a243956_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ h1 h2
  exact absurd h2 (by omega)
