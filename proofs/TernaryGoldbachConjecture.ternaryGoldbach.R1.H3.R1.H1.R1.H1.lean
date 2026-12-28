import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H1_R1

-- Step TernaryGoldbachConjecture.ternaryGoldbach.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction TernaryGoldbachConjecture.ternaryGoldbach.R1.H3.R1.H1.R1
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H1_R1.H1 := by
  intro ρ hle _ hpos
  exact absurd hpos (not_lt.mpr hle)
