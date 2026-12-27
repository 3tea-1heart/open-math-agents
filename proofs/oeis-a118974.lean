import OMAStatements.S_oeis_a118974

open PowerSeries OMA.S_oeis_a118974

theorem OMA.solution : type_of% @OMA.S_oeis_a118974.main := by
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
  have q : d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ A))*(136*X^3-612*X^4+204*X^5+272*X^6) +
      d⁄dX ℚ (d⁄dX ℚ A)*(-792*X^2+2544*X^3-372*X^4+456*X^5) +
      d⁄dX ℚ A*(2064*X-6000*X^2+672*X^3-192*X^4) +
      A*(-2064+6720*X-720*X^2+48*X^3) = -96*X^4-576*X^5 := by
    apply mul_left_cancel₀ (show ((X + 2) ^ 4 * (X ^ 2 + 1) ^ 2 : ℚ⟦X⟧) ≠ 0 from
      fun z => by simpa [map_ofNat] using congrArg constantCoeff z)
    linear_combination (-17 * X ^ 2 * (X + 2) ^ 2 * (X ^ 2 + 1)) * h3 + (2 * X * (X + 2) * (109 * X ^ 3 + 150 * X ^ 2 + 92 * X + 116)) * h2 + (-1032 - 1544 * X - 2272 * X ^ 2 - 2244 * X ^ 3 - 810 * X ^ 4) * h
  have c := congrArg (coeff (k+6)) q
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at c ⊢
  linarith
