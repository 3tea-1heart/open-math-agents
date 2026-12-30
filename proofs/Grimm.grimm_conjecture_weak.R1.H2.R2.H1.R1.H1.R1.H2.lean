import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1_H1_R1
-- Step Grimm.grimm_conjecture_weak.R1.H2.R2.H1.R1.H1.R1.H2: hypothesis H2
-- Credit: @Cube-Oakley
-- This branch assumes p ≤ 300 and 4111 ≤ p, so it is empty.
theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro _ _ _ hle hhi
  exfalso
  exact Nat.not_le.mpr (by decide : (300 : ℕ) < 4111) (hhi.trans hle)
