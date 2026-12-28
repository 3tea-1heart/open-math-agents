import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R2_H1_R1_H2_R1
import Mathlib
-- Step OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4.R2.H1.R1.H2.R1
-- Credit: @yidakra
theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R2_H1_R1_H2_R1.H1 := by
  intro n p q b _ hn _ _ _ _ _ _ _ _ _ _ _ hp hpq _ _ _ hb he
  have h1 : 1728 ≤ q ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 12 ≤ q by omega) 3)
  have h2 : q ^ 3 ≤ q ^ b := Nat.pow_le_pow_right (by omega) hb
  have h3 : 11 * 1728 ≤ p * q ^ b := Nat.mul_le_mul hp (le_trans h1 h2)
  omega
