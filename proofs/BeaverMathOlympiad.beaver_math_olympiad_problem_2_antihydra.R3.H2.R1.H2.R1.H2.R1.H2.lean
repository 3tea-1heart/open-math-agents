import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro d u h hd hu _ _ step
  have first := step 0
  norm_num [hd, hu] at first
  have hpow : 4 ∣ 2 ^ d 1 :=
    pow_dvd_pow 2 (show 2 ≤ d 1 from h)
  have bad : 4 ∣ (34 : ℕ) := first ▸ dvd_mul_of_dvd_left hpow (u 1)
  exact (by decide : ¬ (4 : ℕ) ∣ 34) bad |>.elim
