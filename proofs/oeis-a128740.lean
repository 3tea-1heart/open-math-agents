import OMAStatements.S_oeis_a128740

open PowerSeries OMA.S_oeis_a128740

theorem OMA.solution : type_of% @OMA.S_oeis_a128740.main := by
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
  have q : d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ A))*(8*X^3-52*X^4+64*X^5-20*X^6) +
      d⁄dX ℚ (d⁄dX ℚ A)*(-56*X^2+240*X^3-160*X^4) +
      d⁄dX ℚ A*(152*X-500*X^2+216*X^3+20*X^4) +
      A*(-152+560*X-160*X^2-40*X^3) = -24*X^4 := by
    apply mul_left_cancel₀ (show (-16 + 400 * X - 4168 * X ^ 2 + 23424 * X ^ 3 - 76929 * X ^ 4 + 150711 * X ^ 5 - 176421 * X ^ 6 + 125931 * X ^ 7 - 55191 * X ^ 8 + 14465 * X ^ 9 - 2075 * X ^ 10 + 125 * X ^ 11 : ℚ⟦X⟧) ≠ 0 from
      fun z => by simpa [map_ofNat] using congrArg constantCoeff z)
    linear_combination (-4 * X ^ 2 + 60 * X ^ 3 - 321 * X ^ 4 + 718 * X ^ 5 - 606 * X ^ 6 + 210 * X ^ 7 - 25 * X ^ 8) * h3 + (32 * X - 544 * X ^ 2 + 3268 * X ^ 3 - 8190 * X ^ 4 + 7844 * X ^ 5 - 3050 * X ^ 6 + 400 * X ^ 7) * h2 + (-76 + 1388 * X - 9161 * X ^ 2 + 25392 * X ^ 3 - 27250 * X ^ 4 + 12070 * X ^ 5 - 1775 * X ^ 6) * h
  have c := congrArg (coeff (k+5)) q
  rcases k with _ | k <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at c ⊢ <;>
  linarith
