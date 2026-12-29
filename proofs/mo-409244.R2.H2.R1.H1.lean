import OMAReductions.R_mo_409244_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
open Real

/-! Bound the exceptional value for k = 2 by comparing 46² and 47²
with 2¹¹. These ratios are close enough to 1 for log x ≤ x - 1 to suffice. -/

private lemma log_window :
    log 46 < 8 * log 2 ^ 2 ∧ 8 * log 2 ^ 2 < log 47 := by
  have lo : 0.69314 < log 2 := by linarith only [log_two_gt_d9]
  have hi : log 2 < 0.69315 := by linarith only [log_two_lt_d9]
  constructor
  · have h := log_le_sub_one_of_pos (show 0 < (46:ℝ)^2 / 2^11 by norm_num)
    rw [log_div (by norm_num) (by norm_num), log_pow, log_pow] at h
    push_cast at h
    nlinarith only [h, hi, lo]
  · have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)^11 / 47^2 by norm_num)
    rw [log_div (by norm_num) (by norm_num), log_pow, log_pow] at h
    push_cast at h
    nlinarith only [h, hi, lo]

theorem OMA.solution : OMA.R_mo_409244_R2_H2_R1.H1 := by
  rintro ⟨n, k, hn, hn', hk, eqn⟩
  have hpos : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  obtain rfl | rfl | hlarge : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  · apply (log_pos hpos).ne'
    rw [eqn]
    norm_num
  · norm_num at eqn
    rcases le_or_gt n 46 with h | h
    · have he := log_le_log (by linarith : 0 < (n : ℝ))
        (show (n : ℝ) ≤ 46 by exact_mod_cast h)
      linarith only [he, eqn, log_window.1]
    · have he := log_le_log (by norm_num : (0:ℝ) < 47)
        (show (47 : ℝ) ≤ n by exact_mod_cast (show 47 ≤ n by omega))
      linarith only [he, eqn, log_window.2]
  · have hk3 : (3:ℝ) ≤ k := by exact_mod_cast hlarge
    have hklog : 1 ≤ log k := (le_log_iff_exp_le (by linarith)).mpr
      (by linarith only [exp_one_lt_d9, hk3])
    have lower := mul_le_mul_of_nonneg_left
      (show (1:ℝ) ≤ log k ^ 2 by nlinarith only [hklog])
      (show 0 ≤ 2 * (k:ℝ)^2 by positivity)
    have upper := log_le_log (by linarith : 0 < (n:ℝ))
      (show (n:ℝ) ≤ 2^14 by exact_mod_cast (show n ≤ 2^14 by omega))
    rw [log_pow] at upper
    push_cast at upper
    nlinarith only [lower, upper, log_two_lt_d9, eqn, hk3]
