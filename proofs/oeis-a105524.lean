import OMAStatements.S_oeis_a105524

open PowerSeries OMA.S_oeis_a105524

theorem OMA.solution : type_of% @OMA.S_oeis_a105524.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, sq, ← binomialSeries_add,
      show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat]
    simp [← coe_substAlgHom u, substAlgHom_X]
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have g := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 e.symm
  -- After clearing the denominator, differentiate once to eliminate the square root.
  have elimRoot {B P V : ℚ⟦X⟧} (eq : B = P + V*S) :
      2*R*V*d⁄dX ℚ (B-P) = (2*R*d⁄dX ℚ V + V*d⁄dX ℚ R)*(B-P) := by
    rw [eq, ← s]
    simp
    ring
  have h := elimRoot g
  have h2 := congrArg (d⁄dX ℚ) h
  have h3 := congrArg (d⁄dX ℚ) h2
  simp [R, ← map_ofNat C] at h h2 h3
  simp only [map_ofNat] at h h2 h3
  have q : d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ A))*(104*X^3+364*X^5-208*X^7) +
      d⁄dX ℚ (d⁄dX ℚ A)*(-1008*X^2-2592*X^4+144*X^6) +
      d⁄dX ℚ A*(3840*X+96*X^2+7656*X^3-48*X^4+384*X^5) +
      A*(-5664-1056*X-8640*X^2+432*X^3-768*X^4) = 96*X^4+96*X^5 := by
    apply mul_left_cancel₀ (show (C 16 * X + C 64 * X ^ 2 - C 32 * X ^ 3 - C 256 * X ^ 4 + C 88 * X ^ 5 + C 352 * X ^ 6 - C 136 * X ^ 7 - C 224 * X ^ 8 + C 97 * X ^ 9 + C 68 * X ^ 10 - C 32 * X ^ 11 - C 8 * X ^ 12 + C 4 * X ^ 13 : ℚ⟦X⟧) ≠ 0 from
      fun z => by simpa [coeff_C_mul, coeff_X_pow] using congrArg (coeff 1) z)
    simp only [map_ofNat]
    linear_combination (-52 * X ^ 2 - 104 * X ^ 3 + 156 * X ^ 4 + 104 * X ^ 5 - 117 * X ^ 6 - 26 * X ^ 7 + 26 * X ^ 8) * h3 + (608 * X + 1320 * X ^ 2 - 2240 * X ^ 3 - 1736 * X ^ 4 + 2096 * X ^ 5 + 538 * X ^ 6 - 564 * X ^ 7) * h2 + (-2024 - 4512 * X + 8608 * X ^ 2 + 6944 * X ^ 3 - 9486 * X ^ 4 - 2968 * X ^ 5 + 3312 * X ^ 6) * h
  have c := congrArg (coeff (k+8)) q
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at c ⊢
  linarith
