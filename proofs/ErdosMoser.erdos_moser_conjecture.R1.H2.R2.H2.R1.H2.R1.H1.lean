import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R2_H2_R1_H2_R1
import Mathlib
-- Step ErdosMoser.erdos_moser_conjecture.R1.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction ErdosMoser.erdos_moser_conjecture.R1.H2.R2.H2.R1.H2.R1
-- Credit: @yidakra
theorem OMA.solution : OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro k m _ hk _ hm _ h6
  have h := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num : 0 < 10) (by norm_num : 3 ≤ 1000000)) hm
  clear hm
  norm_num at h
  exact absurd h (by omega)
