import OMAReductions.R_Erdos30_erdos_30_R2_H2_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos30.erdos_30.R2.H2.R2.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction
-- Erdos30.erdos_30.R2.H2.R2.H1.R1.H2.R1.H2.R1
-- Credit: Written by Claude Code (Claude Opus) agents
-- Since 7/12 = 21/40 + 7/120, it suffices that C ≤ p^(7/120), which holds once p ≥ C^(120/7).

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro C hC
  refine ⟨⌈C ^ ((120 : ℝ) / 7)⌉₊, ?_⟩
  intro p hp hP
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h1 : C ^ ((120 : ℝ) / 7) ≤ (p : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hP)
  have h2 : C ≤ (p : ℝ) ^ ((7 : ℝ) / 120) := by
    have := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 7 / 120)
    rwa [← Real.rpow_mul hC.le, show (120 : ℝ) / 7 * (7 / 120) = 1 by norm_num,
      Real.rpow_one] at this
  have h3 : (p : ℝ) ^ ((7 : ℝ) / 12) =
      (p : ℝ) ^ ((7 : ℝ) / 120) * (p : ℝ) ^ ((21 : ℝ) / 40) := by
    rw [← Real.rpow_add hp0]; norm_num
  rw [h3]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)
