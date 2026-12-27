import OMAStatements.S_oeis_a128652

open PowerSeries OMA.S_oeis_a128652

theorem OMA.solution : type_of% @OMA.S_oeis_a128652.main := by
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
  simp [R, ← map_ofNat C] at h h2
  simp only [map_ofNat] at h h2
  have q : d⁄dX ℚ (d⁄dX ℚ A)*(8*X^2-64*X^3+128*X^4) +
      d⁄dX ℚ A*(-80*X+496*X^2-704*X^3) +
      A*(192-912*X+960*X^2) = 112*X-320*X^2+160*X^3 := by
    apply mul_left_cancel₀ (show (C 1 * X ^ 2 - C 24 * X ^ 3 + C 240 * X ^ 4 - C 1280 * X ^ 5 + C 3840 * X ^ 6 - C 6144 * X ^ 7 + C 4096 * X ^ 8 : ℚ⟦X⟧) ≠ 0 from
      fun z => by simpa [coeff_C_mul, coeff_X_pow] using congrArg (coeff 2) z)
    simp only [map_ofNat, map_one]
    linear_combination (-X + 4 * X ^ 2) * h2 + (10 - 56 * X) * h
  have c := congrArg (coeff (k+4)) q
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at c ⊢
  linarith
