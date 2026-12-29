import OMAReductions.R_EulerBrick_cuboidThree_R1_H3_R1
import Mathlib

-- Source: Asiryan, https://arxiv.org/abs/2611.10012v1, equations (2) and (10).
-- The split is in EulerBrick.cuboidThree.R1.H3.R1.

theorem OMA.solution : OMA.R_EulerBrick_cuboidThree_R1_H3_R1.H1 := by
  intro a b c hle _ hpos
  exact (not_lt_of_ge hle hpos).elim
