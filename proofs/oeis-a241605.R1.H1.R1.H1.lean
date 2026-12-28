import OMAReductions.R_oeis_a241605_R1_H1_R1

-- Step oeis-a241605.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a241605.R1.H1.R1
-- Credit: @yidakra
-- H1 := ∀ α : ℝ, α ≤ 0 → 1 < α → ∀ᶠ p : ℕ in atTop,

theorem OMA.solution : OMA.R_oeis_a241605_R1_H1_R1.H1 := by
  intro α h1 h2
  exfalso
  linarith
