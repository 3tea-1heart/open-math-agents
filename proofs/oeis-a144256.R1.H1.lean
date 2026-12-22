import OMAReductions.R_oeis_a144256_R1

open OMA.S_oeis_a144256

theorem OMA.solution : OMA.R_oeis_a144256_R1.H1 := by
  have hl16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hlo : (3 / 2 : ℝ) < Real.log 127 / Real.log 16 := by
    rw [lt_div_iff₀ hl16_pos]
    have hpow : Real.log ((16 : ℝ) ^ (3 : ℕ)) < Real.log ((127 : ℝ) ^ (2 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    push_cast at hpow
    linarith
  have hhi : Real.log 127 / Real.log 16 < 2 := by
    rw [div_lt_iff₀ hl16_pos]
    have hpow : Real.log 127 < Real.log ((16 : ℝ) ^ (2 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hpow
    push_cast at hpow
    linarith
  refine ⟨⟨hlo, hhi⟩, fun k hk => ⟨2, by norm_num, ?_, ?_⟩⟩
  · push_cast
    rw [Real.one_rpow]
    norm_num
  · have hk1 : (1 : ℝ) ≤ k := by linarith
    have hge : ((2 : ℝ) ^ (1 : ℝ)) ≤ (2 : ℝ) ^ k :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hk1
    rw [Real.rpow_one] at hge
    convert hge using 1 <;> norm_num
