import OMAReductions.R_mo_14303_R1_H1_R2

-- Step mo-14303.R1.H1.R2.H2: hypothesis H2 of reduction mo-14303.R1.H1.R2
-- Credit: @qwe75983 with OpenAI Codex

/-! The alternating velocity correction is bounded by half the cell width. -/

theorem OMA.solution : OMA.R_mo_14303_R1_H1_R2.H2 := by
  intro d u hd h
  have offset : |u - ⌊u⌋ - 1 / 2| ≤ (1 / 2 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le u, Int.lt_floor_add_one u]
  have err : |d * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋ - 1 / 2)| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hd, abs_zpow, abs_neg, abs_one, one_zpow, mul_one]
    exact (mul_le_mul_of_nonneg_left offset hd.le).trans (by linarith)
  have bound := le_abs_self (1 / d + d * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋ - 1 / 2))
  change 1 / d ≤ |1 / d + d * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋ - 1 / 2)| + 1 / 2
  linarith [(abs_le.mp err).1]
