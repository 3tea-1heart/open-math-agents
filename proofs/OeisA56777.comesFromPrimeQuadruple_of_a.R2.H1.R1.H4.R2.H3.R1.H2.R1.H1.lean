import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R2_H3_R1_H2_R1
import Mathlib
-- Step OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4.R2.H3.R1.H2.R1.H1: hypothesis H1 of reduction OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4.R2.H3.R1.H2.R1
-- Credit: @yidakra
theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R2_H3_R1_H2_R1.H1 := by
  intro n p q a b _ hn _ _ _ _ _ _ _ _ _ _ _ hp hpq _ _ ha hb he
  have h1 : 49 ≤ p ^ a := le_trans (le_trans (by norm_num) (Nat.pow_le_pow_left hp 2)) (Nat.pow_le_pow_right (by omega) ha)
  have h2 : 64 ≤ q ^ b := le_trans (le_trans (by norm_num) (Nat.pow_le_pow_left (show 8 ≤ q by omega) 2)) (Nat.pow_le_pow_right (by omega) hb)
  have h3 : 49 * 64 ≤ p ^ a * q ^ b := Nat.mul_le_mul h1 h2
  omega
