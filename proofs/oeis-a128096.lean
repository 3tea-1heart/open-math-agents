import OMAStatements.S_oeis_a128096

open PowerSeries OMA.S_oeis_a128096

theorem OMA.solution : type_of% @OMA.S_oeis_a128096.main := by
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
  have q : d⁄dX ℚ (d⁄dX ℚ A)*(-8704*X+26464*X^2-9408*X^3+8352*X^4-26816*X^5+9056*X^6) +
      d⁄dX ℚ A*(60040-181764*X+80384*X^2-32636*X^3+156240*X^4-52276*X^5) +
      A*(150100-181832*X+98724*X^2-285224*X^3+80260*X^4) = 126120*X^4-31200*X^5+12360*X^6 := by
    apply mul_left_cancel₀ (show (-2 + 3 * X - X ^ 2 + X ^ 3 : ℚ⟦X⟧) ≠ 0 from
      fun z => by simpa [map_ofNat] using congrArg constantCoeff z)
    linear_combination (-2176 * X + 2264 * X ^ 2) * h2 + (15010 - 17597 * X) * h
  have c := congrArg (coeff (k+9)) q
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at c ⊢
  linarith
