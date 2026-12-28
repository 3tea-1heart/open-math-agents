import OMAReductions.R_oeis_a005385_R2_H2_R1_H2_R1
import Mathlib
-- Step oeis-a005385.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a005385.R2.H2.R1.H2.R1
-- Credit: @yidakra
-- The hypotheses p ≤ 600 and 2 ^ 128 ≤ p contradict each other.
theorem OMA.solution : OMA.R_oeis_a005385_R2_H2_R1_H2_R1.H1 := by
  intro p r _ h1 h2
  exact absurd h2 (by omega)
