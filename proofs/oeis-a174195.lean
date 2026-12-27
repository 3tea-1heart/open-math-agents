import OMAStatements.S_oeis_a174195

open PowerSeries OMA.S_oeis_a174195

theorem OMA.solution : type_of% @OMA.S_oeis_a174195.main := by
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
  have q : d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ A))*(16104*X^3+16104*X^4-322080*X^5) +
      d⁄dX ℚ (d⁄dX ℚ A)*(-196208*X^2-608724*X^3+3545120*X^4) +
      d⁄dX ℚ A*(1120192*X+3006296*X^2-15926504*X^3) +
      A*(-1847968-5227128*X+28515528*X^2) = 664800*X^4+674936*X^5+55992*X^6+230304*X^7 := by
    apply mul_left_cancel₀ (show (C 1 * X - C 26 * X ^ 2 + C 269 * X ^ 3 - C 1274 * X ^ 4 + C 1202 * X ^ 5 + C 15604 * X ^ 6 - C 72311 * X ^ 7 + C 88704 * X ^ 8 + C 215712 * X ^ 9 - C 885504 * X ^ 10 + C 1200384 * X ^ 11 - C 700416 * X ^ 12 + C 147456 * X ^ 13 : ℚ⟦X⟧) ≠ 0 from
      fun z => by simpa [coeff_C_mul, coeff_X_pow] using congrArg (coeff 1) z)
    simp only [map_ofNat, map_one]
    linear_combination (-4026 * X ^ 2 + 32208 * X ^ 3 + 60390 * X ^ 4 - 1058838 * X ^ 5 + 1670790 * X ^ 6 + 5990688 * X ^ 7 - 16812576 * X ^ 8 + 7729920 * X ^ 9) * h3 + (57104 * X - 494613 * X ^ 2 - 1194763 * X ^ 3 + 20525064 * X ^ 4 - 34511977 * X ^ 5 - 132250320 * X ^ 6 + 393393072 * X ^ 7 - 189436800 * X ^ 8) * h2 + (-288100 + 2845042 * X + 3555402 * X ^ 2 - 110571148 * X ^ 3 + 236084758 * X ^ 4 + 692954064 * X ^ 5 - 2421264192 * X ^ 6 + 1234701696 * X ^ 7) * h
  have c := congrArg (coeff (k+8)) q
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at c ⊢
  linarith
