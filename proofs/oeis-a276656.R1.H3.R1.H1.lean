import OMAReductions.R_oeis_a276656_R1_H3_R1

-- Step oeis-a276656.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a276656.R1.H3.R1
-- Credit: @yidakra
-- H1 := ∀ b : ℝ, b ≤ 0 → 1 < b → ∀ᶠ n : ℕ in atTop,     nthZetaImag n / (2 * Real.pi) ≤ b * ((n : ℝ) / Real.log (n : ℝ))

theorem OMA.solution : OMA.R_oeis_a276656_R1_H3_R1.H1 := by
  intro b h1 h2
  exfalso
  linarith
