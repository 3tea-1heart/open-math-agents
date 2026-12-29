import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1_H2_R1

/-!
Proof of `Mathoverflow17560.mathoverflow_17560.R2.H2.R1.H2.R1.H1`.
-/

namespace OMA.P_Mathoverflow17560_mathoverflow_17560_R2_H2_R1_H2_R1_H1

private lemma rpow_log_lt_of_pow {n m a b : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hb : 0 < b)
    (h1 : n ^ b < 3 ^ a) (h2 : 2 ^ a < m ^ b) :
    (2 : ℝ) ^ (Real.log (n : ℝ) / Real.log 3) < (m : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have h1R : (n : ℝ) ^ b < (3 : ℝ) ^ a := by exact_mod_cast h1
  have h2R : (2 : ℝ) ^ a < (m : ℝ) ^ b := by exact_mod_cast h2
  have hl1 : (b : ℝ) * Real.log (n : ℝ) < (a : ℝ) * Real.log 3 := by
    have := Real.log_lt_log (pow_pos hnR b) h1R
    simpa [Real.log_pow] using this
  have hl2 : (a : ℝ) * Real.log 2 < (b : ℝ) * Real.log (m : ℝ) := by
    have := Real.log_lt_log (pow_pos (by norm_num : (0 : ℝ) < 2) a) h2R
    simpa [Real.log_pow] using this
  have hmul : (b : ℝ) * (Real.log (n : ℝ) * Real.log 2) <
      (b : ℝ) * (Real.log (m : ℝ) * Real.log 3) := by
    nlinarith [mul_lt_mul_of_pos_right hl1 hlog2, mul_lt_mul_of_pos_right hl2 hlog3]
  have hcross : Real.log (n : ℝ) * Real.log 2 < Real.log (m : ℝ) * Real.log 3 :=
    lt_of_mul_lt_mul_left hmul hbR.le
  have hdiv : Real.log 2 * (Real.log (n : ℝ) / Real.log 3) < Real.log (m : ℝ) := by
    rw [mul_div_assoc', div_lt_iff₀ hlog3]
    linarith
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    Real.exp (Real.log 2 * (Real.log (n : ℝ) / Real.log 3)) < Real.exp (Real.log (m : ℝ)) :=
      Real.exp_lt_exp.mpr hdiv
    _ = (m : ℝ) := Real.exp_log hmR

private lemma rpow_log_gt_of_pow {n m c d : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (h1 : m ^ d < 2 ^ c) (h2 : 3 ^ c < n ^ d) :
    (m : ℝ) < (2 : ℝ) ^ (Real.log (n : ℝ) / Real.log 3) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have h1R : (m : ℝ) ^ d < (2 : ℝ) ^ c := by exact_mod_cast h1
  have h2R : (3 : ℝ) ^ c < (n : ℝ) ^ d := by exact_mod_cast h2
  have hl1 : (d : ℝ) * Real.log (m : ℝ) < (c : ℝ) * Real.log 2 := by
    have := Real.log_lt_log (pow_pos hmR d) h1R
    simpa [Real.log_pow] using this
  have hl2 : (c : ℝ) * Real.log 3 < (d : ℝ) * Real.log (n : ℝ) := by
    have := Real.log_lt_log (pow_pos (by norm_num : (0 : ℝ) < 3) c) h2R
    simpa [Real.log_pow] using this
  have hmul : (d : ℝ) * (Real.log (m : ℝ) * Real.log 3) <
      (d : ℝ) * (Real.log (n : ℝ) * Real.log 2) := by
    nlinarith [mul_lt_mul_of_pos_right hl1 hlog3, mul_lt_mul_of_pos_right hl2 hlog2]
  have hcross : Real.log (m : ℝ) * Real.log 3 < Real.log (n : ℝ) * Real.log 2 :=
    lt_of_mul_lt_mul_left hmul hdR.le
  have hdiv : Real.log (m : ℝ) < Real.log 2 * (Real.log (n : ℝ) / Real.log 3) := by
    rw [mul_div_assoc', lt_div_iff₀ hlog3]
    linarith
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    (m : ℝ) = Real.exp (Real.log (m : ℝ)) := (Real.exp_log hmR).symm
    _ < Real.exp (Real.log 2 * (Real.log (n : ℝ) / Real.log 3)) := Real.exp_lt_exp.mpr hdiv

private lemma pow_three_div4 (a : ℕ) : 81 ^ (a / 4) * 3 ^ (a % 4) = 3 ^ a := by
  have h81 : (81 : ℕ) = 3 ^ 4 := by norm_num
  rw [h81, ← pow_mul, ← pow_add, Nat.div_add_mod]

private lemma pow_two_div4 (a : ℕ) : 16 ^ (a / 4) * 2 ^ (a % 4) = 2 ^ a := by
  have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
  rw [h16, ← pow_mul, ← pow_add, Nat.div_add_mod]

private lemma check_bracket {n m : ℕ} (n_lo n_hi a b c d : ℕ)
    (hn : 0 < n) (hm : 0 < m) (hb : 0 < b) (hd : 0 < d)
    (hsplit : n ≤ n_lo ∨ n_hi ≤ n)
    (hlo1 : n_lo ^ b < 81 ^ (a / 4) * 3 ^ (a % 4))
    (hlo2 : 16 ^ (a / 4) * 2 ^ (a % 4) < m ^ b)
    (hhi1 : m ^ d < 16 ^ (c / 4) * 2 ^ (c % 4))
    (hhi2 : 81 ^ (c / 4) * 3 ^ (c % 4) < n_hi ^ d) :
    (2 : ℝ) ^ (Real.log (n : ℝ) / Real.log 3) ≠ (m : ℝ) := by
  rw [pow_three_div4] at hlo1 hhi2
  rw [pow_two_div4] at hlo2 hhi1
  rcases hsplit with hle | hge
  · exact ne_of_lt (rpow_log_lt_of_pow hn hm hb
      (lt_of_le_of_lt (Nat.pow_le_pow_left hle b) hlo1) hlo2)
  · exact ne_of_gt (rpow_log_gt_of_pow hn hm hd
      hhi1 (lt_of_lt_of_le hhi2 (Nat.pow_le_pow_left hge d)))

private theorem solve_H1 :
    OMA.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hnd3 m
  have hn : 0 < n := by omega
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Nat.cast_zero]
    exact ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
  have hm_pos : 0 < m := by omega
  by_cases hm_low : m ≤ 36
  · have h1 : m ^ 11 < 2 ^ 57 :=
      lt_of_le_of_lt (Nat.pow_le_pow_left hm_low 11) (by norm_num)
    have h2 : 3 ^ 57 < n ^ 11 :=
      lt_of_lt_of_le (by norm_num : 3 ^ 57 < 302 ^ 11) (Nat.pow_le_pow_left (by omega) 11)
    exact ne_of_gt (rpow_log_gt_of_pow hn hm_pos (by norm_num) h1 h2)
  by_cases hm_high : 57 ≤ m
  · have h1 : n ^ 23 < 3 ^ 134 :=
      lt_of_le_of_lt (Nat.pow_le_pow_left hhi 23) (by norm_num)
    have h2 : 2 ^ 134 < m ^ 23 :=
      lt_of_lt_of_le (by norm_num : 2 ^ 134 < 57 ^ 23) (Nat.pow_le_pow_left hm_high 23)
    exact ne_of_lt (rpow_log_lt_of_pow hn hm_pos (by norm_num) h1 h2)
  have hm_lo37 : 37 ≤ m := by omega
  have hm_hi56 : m ≤ 56 := by omega
  interval_cases m
  · exact check_bracket 305 307 125 24 99 19 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 319 320 572 109 21 4 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 332 334 465 88 37 7 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 346 347 463 87 165 31 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 359 361 75 14 134 25 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 373 374 124 23 426 79 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 388 389 331 61 369 68 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 401 403 131 24 202 37 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 416 418 269 49 346 63 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 431 433 127 23 116 21 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 446 448 261 47 50 9 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 461 463 67 12 162 29 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 476 478 174 31 73 13 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 491 493 79 14 745 132 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 508 509 329 58 312 55 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 524 526 57 10 211 37 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 539 541 63 11 464 81 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 556 557 305 53 587 102 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 572 574 185 32 318 55 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_bracket 589 590 180 31 784 135 hn hm_pos (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end OMA.P_Mathoverflow17560_mathoverflow_17560_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1_H2_R1.H1 :=
  OMA.P_Mathoverflow17560_mathoverflow_17560_R2_H2_R1_H2_R1_H1.solve_H1
