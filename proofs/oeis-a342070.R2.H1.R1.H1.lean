import OMAReductions.R_oeis_a342070_R2_H1_R1

-- Step oeis-a342070.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a342070.R2.H1.R1
-- Credit: @yidakra
-- H1 := ∀ t : ℝ, t ≤ 0 → 758711 ≤ t → |Chebyshev.theta t - t| ≤ 0.024 * t / Real.log t

theorem OMA.solution : OMA.R_oeis_a342070_R2_H1_R1.H1 := by
  intro t h1 h2
  exfalso
  linarith
