import OMAReductions.R_Erdos323_erdos_323_variants_k_gt_2_R1_H1_R1_H1_R1
-- Step Erdos323.erdos_323.variants.k_gt_2.R1.H1.R1.H1.R1.H2: hypothesis H2
-- Credit: @Cube-Oakley
-- This branch assumes 152 < k and k < 6, so it is empty.
theorem OMA.solution : OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1_H1_R1_H1_R1.H2 := by
  intro _ hgt _ hlt
  exfalso
  exact Nat.not_lt.mpr (by decide : (6 : ℕ) ≤ 152) (lt_trans hgt hlt)
