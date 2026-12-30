import OMAReductions.R_Erdos345_erdos_345_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R1_H2_R1.H1 :=
  by
  intro B hB
  refine ⟨300, hB, lt_of_lt_of_le (b := ((2 ^ 3 : ℕ) : ℝ)) ?_ (Nat.cast_le.2 (by decide +kernel))⟩
  have h := Real.log_two_gt_d9
  have h8 : Real.log (2 ^ 8) ≤ Real.log 300 := Real.log_le_log (by norm_num) (by norm_num)
  have h9 : Real.log 300 ≤ Real.log (2 ^ 9) := Real.log_le_log (by norm_num) (by norm_num)
  simp only [Real.log_pow, Nat.cast_ofNat] at h8 h9
  have h4 : Real.log (2 ^ 2) ≤ Real.log (Real.log 300) :=
    Real.log_le_log (by norm_num) (by linarith)
  rw [← Real.lt_log_iff_exp_lt (by norm_num)]
  simp only [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at h4 ⊢
  rw [div_lt_iff₀ (by linarith)]
  nlinarith
