import OMAStatements.S_oeis_a128734

open PowerSeries OMA.S_oeis_a128734

theorem OMA.solution : type_of% @OMA.S_oeis_a128734.main := by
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
  have q : d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ A))*(24*X^3-156*X^4+192*X^5-60*X^6) +
      d⁄dX ℚ (d⁄dX ℚ A)*(-280*X^2+1448*X^3-1376*X^4+280*X^5) +
      d⁄dX ℚ A*(1040*X-4560*X^2+3776*X^3-560*X^4) +
      A*(-1040+5760*X-4800*X^2+560*X^3) = 0 := by
    apply mul_left_cancel₀ (show (-16 + 432 * X - 4920 * X ^ 2 + 30720 * X ^ 3 - 114729 * X ^ 4 + 264201 * X ^ 5 - 379152 * X ^ 6 + 343482 * X ^ 7 - 196314 * X ^ 8 + 68660 * X ^ 9 - 13425 * X ^ 10 + 1125 * X ^ 11 : ℚ⟦X⟧) ≠ 0 from
      fun z => by simpa [map_ofNat] using congrArg constantCoeff z)
    linear_combination (-12 * X ^ 2 + 192 * X ^ 3 - 1119 * X ^ 4 + 2841 * X ^ 5 - 2994 * X ^ 6 + 1365 * X ^ 7 - 225 * X ^ 8) * h3 + (152 * X - 2636 * X ^ 2 + 16598 * X ^ 3 - 45535 * X ^ 4 + 52228 * X ^ 5 - 25945 * X ^ 6 + 4650 * X ^ 7) * h2 + (-520 + 9560 * X - 64440 * X ^ 2 + 190538 * X ^ 3 - 238045 * X ^ 4 + 129615 * X ^ 5 - 25650 * X ^ 6) * h
  have c := congrArg (coeff (k+5)) q
  rcases k with _ | k <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at c ⊢ <;>
  linarith
