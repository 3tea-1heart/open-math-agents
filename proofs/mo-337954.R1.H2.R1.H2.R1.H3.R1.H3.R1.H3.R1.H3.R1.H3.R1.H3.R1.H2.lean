import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Credit: @xterLeVrai (shortening)

theorem OMA.solution :
    OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro r k t heq
  dsimp only
  zify at heq
  constructor
  · refine ⟨15552 * ((k : ℤ) + 1) * (4 * (r : ℤ) + 64 * k + 63) +
      (1296 * (r : ℤ) ^ 2 - 468 * r + 61), ?_⟩
    push_cast
    linear_combination 15552 * heq
  · zify
    linear_combination 64 * heq
