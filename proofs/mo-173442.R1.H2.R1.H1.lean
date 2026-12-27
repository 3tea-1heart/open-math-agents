import OMAReductions.R_mo_173442_R1_H2_R1

-- Step mo-173442.R1.H2.R1.H1: hypothesis H1 of reduction mo-173442.R1.H2.R1
-- Credit: @yidakra
-- H1 := ∀ α : ℝ, α ≤ 0 → 0 < α → Irrational α → IsAlgebraic ℚ α →     (∀ a b c : ℤ, a ≠ 0 → (a : ℝ) * α ^ 2 + (b : ℝ) * α + (c : ℝ) ≠ 0) →     ∃ n : ℕ, ⌊(11 : ℝ) ^ (n + 1) * α⌋ % 11 = 10

theorem OMA.solution : OMA.R_mo_173442_R1_H2_R1.H1 := by
  intro α h1 h2
  exfalso
  linarith
