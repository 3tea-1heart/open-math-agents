import OMAStatements.S_oeis_a098520

namespace OMA.P098520

open PowerSeries OMA.S_oeis_a098520

lemma b_even (k : ℕ) : b (2 * k) = 0 := by
  simp [b, Nat.odd_iff]

lemma b_odd (k : ℕ) :
    b (2 * k + 1) = 4 ^ k / ((k.factorial : ℚ) * (k + 1).factorial) := by
  rw [b, if_pos (odd_two_mul_add_one k), show (2 * k + 1 - 1) / 2 = k by omega,
    show (2 * k + 1 + 1) / 2 = k + 1 by omega]

lemma odeB : X * d⁄dX ℚ (X * d⁄dX ℚ (mk b))
    = C (16 : ℚ) * (X * (X * mk b)) + mk b := by
  ext (_|_|n)
  · simp [b]
  · simp only [coeff_succ_X_mul, coeff_derivative, map_add, coeff_C_mul, coeff_mk, coeff_zero_X_mul]
    norm_num
  · simp only [coeff_succ_X_mul, coeff_derivative, map_add, coeff_C_mul, coeff_mk]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [show 2*k+1+1 = 2*(k+1) by ring, b_even, b_even]
      simp
    · rw [show 2*k+1+1+1 = 2*(k+1)+1 by ring, b_odd, b_odd]
      simp only [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
      ring

lemma odeA : X * d⁄dX ℚ (X * d⁄dX ℚ (exp ℚ * mk b))
    = C (2 : ℚ) * (X * (X * d⁄dX ℚ (exp ℚ * mk b)))
      + exp ℚ * mk b + X * (exp ℚ * mk b)
      + C (15 : ℚ) * (X * (X * (exp ℚ * mk b))) := by
  have hB := odeB
  simp only [Derivation.leibniz, derivative_X, smul_eq_mul, derivative_exp, map_add,
    map_ofNat] at hB ⊢
  linear_combination exp ℚ * hB

end OMA.P098520

open OMA.S_oeis_a098520 OMA.P098520 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a098520.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  have hc := congrArg (coeff (k + 2)) odeA
  simp only [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_derivative] at hc
  push_cast at hc
  unfold a
  simp only [Nat.reduceSubDiff, Nat.factorial_succ]
  push_cast
  linear_combination ((k.factorial : ℚ) * ((k : ℚ) + 2) * ((k : ℚ) + 1)) * hc
