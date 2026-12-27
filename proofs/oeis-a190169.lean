import OMAStatements.S_oeis_a190169

open PowerSeries OMA.S_oeis_a190169

theorem OMA.solution : type_of% @OMA.S_oeis_a190169.main := by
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
  have q : d⁄dX ℚ (d⁄dX ℚ A)*(-4*X-4*X^2+56*X^3-68*X^4+72*X^5-68*X^6+76*X^7-64*X^8+16*X^9) +
      d⁄dX ℚ A*(4+72*X-208*X^2+184*X^3-8*X^4+220*X^6-280*X^7+88*X^8) +
      A*(64*X^3) = -32*X^3 := by
    apply mul_left_cancel₀ (show (R ^ 2 * (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4) : ℚ⟦X⟧) ≠ 0 from
      fun z => by simpa [R, map_ofNat] using congrArg constantCoeff z)
    unfold R
    linear_combination (-X - 2 * X ^ 2 + 13 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5 - 12 * X ^ 6 + 4 * X ^ 7) * h2 + (1 + 12 * X - 61 * X ^ 2 + 12 * X ^ 3 - 25 * X ^ 4 + 92 * X ^ 5 - 34 * X ^ 6) * h
  have c := congrArg (coeff (k+8)) q
  rcases k with _ | k <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at c ⊢ <;>
  linarith
