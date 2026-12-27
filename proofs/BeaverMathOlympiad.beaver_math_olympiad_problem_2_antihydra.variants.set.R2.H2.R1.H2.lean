import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The initial value rules out the specified range. -/

theorem OMA.solution : OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R2_H2_R1.H2 := by
  intro a hgt hzero
  rw [hzero] at hgt
  omega
