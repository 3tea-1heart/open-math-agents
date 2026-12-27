import OMAStatements.S_oeis_a119012

open PowerSeries OMA.S_oeis_a119012

theorem OMA.solution : type_of% @OMA.S_oeis_a119012.main := by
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
  have q : d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ A))*(24*X^2-84*X^3-48*X^4) +
      d⁄dX ℚ (d⁄dX ℚ A)*(-112*X+200*X^2-88*X^3) +
      d⁄dX ℚ A*(160-336*X+8*X^2) +
      A*(320-8*X) = 0 := by
    apply mul_left_cancel₀ (show (-(1-3*X-2*X^2+X^3)^2*(1-4*X)^3*(2+X)^3 : ℚ⟦X⟧) ≠ 0 from
      fun z => by simpa [map_ofNat] using congrArg constantCoeff z)
    linear_combination (-3*X^2*(1-3*X-2*X^2+X^3)*(1-4*X)^2*(2+X)^2) * h3 + (56 * X - 680 * X ^ 2 + 2180 * X ^ 3 + 391 * X ^ 4 - 6396 * X ^ 5 - 3683 * X ^ 6 + 768 * X ^ 7 + 560 * X ^ 8) * h2 + (-80 + 1136 * X - 4478 * X ^ 2 - 256 * X ^ 3 + 16896 * X ^ 4 + 10508 * X ^ 5 - 2220 * X ^ 6 - 1904 * X ^ 7) * h
  have c := congrArg (coeff (k+4)) q
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at c ⊢
  linarith
