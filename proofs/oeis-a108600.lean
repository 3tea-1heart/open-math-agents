import OMAStatements.S_oeis_a108600

open PowerSeries OMA.S_oeis_a108600

theorem OMA.solution : type_of% @OMA.S_oeis_a108600.main := by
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
  have d := congrArg (d⁄dX ℚ) g
  have t := congrArg (d⁄dX ℚ) s
  simp [R, ← map_ofNat C] at d t
  simp only [map_ofNat] at d t
  unfold R at s
  have h : d⁄dX ℚ A*(4*X-28*X^2+32*X^3+64*X^4-4*X^5+12*X^6+16*X^7) + A*(-4+12*X+56*X^2-160*X^3-12*X^4+36*X^5+8*X^6) = -4+12*X+48*X^2-112*X^3-60*X^4+4*X^5 := by
    apply mul_left_cancel₀ (show (1+X : ℚ⟦X⟧) ≠ 0 from fun z => by simpa using congrArg constantCoeff z)
    linear_combination 2*(1-4*X)*(X+2*X^2+X^3)*d - (2*(1-4*X)*(1+4*X+3*X^2)+(X+2*X^2+X^3)*(-4))*g +
      (X+2*X^2+X^3)^2*(S*t-2*d⁄dX ℚ S*s)
  have h := congrArg (coeff (k+6)) h
  rcases k with _|k <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
