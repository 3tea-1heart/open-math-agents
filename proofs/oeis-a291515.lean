import OMAStatements.S_oeis_a291515

open PowerSeries OMA.S_oeis_a291515

theorem vl (n d : ℕ) (hd : 6 < d) : val n 3 6 d = -2 * d := by
  have (h : ℕ) (_ : 0 < h) (_ : h ≤ d) : ⌈(h : ℚ) / d⌉ = 1 :=
    Int.ceil_eq_iff.2 ⟨by simp; positivity, div_le_one_of_le₀ (by norm_cast) (by positivity)⟩
  rw [val, this 3, this 6] <;> try omega
  simp [delta]
  omega

theorem al (n : ℕ) (hn : 10 ≤ n) : a n = -2 * n := by
  unfold a uhat
  refine le_antisymm ((Finset.fold_min_le _).2 (.inr ⟨n, by simp; omega, (vl n n (by omega)).le⟩))
    ((Finset.le_fold_min _).2 ⟨by omega, fun d hd => ?_⟩)
  have := Nat.divisor_le hd
  by_cases h : 6 < d
  · rw [vl n d h]; omega
  · interval_cases d <;> norm_num [val, delta] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a291515.main := by
  refine ⟨fun n hn => by rw [al, al, al] <;> omega, ?_⟩
  ring_nf
  ext (_ | n) <;> simp [← map_ofNat (C : ℤ →+* _), -eq_intCast, coeff_mul_X_pow', coeff_X]
  by_cases h : n < 11
  · interval_cases n <;> decide +kernel
  · simp (disch := omega) [if_neg, if_pos, al]
    omega
