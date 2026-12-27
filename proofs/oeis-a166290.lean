import OMAStatements.S_oeis_a166290

open PowerSeries OMA.S_oeis_a166290

theorem OMA.solution : type_of% @OMA.S_oeis_a166290.main := by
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
  have q : d⁄dX ℚ (d⁄dX ℚ A)*(-241132*X-241132*X^2+2354840*X^3-128172*X^4+538744*X^5-2057228*X^6+666916*X^7) +
      d⁄dX ℚ A*(1517352+188772*X-9077828*X^2+7712644*X^3+5034116*X^4+3065260*X^5-1452404*X^6) +
      A*(758676+1749944*X-3336964*X^2-6836000*X^3-1897492*X^4+1570976*X^5) = 3175824*X^3+6912540*X^4+1167768*X^5+118572*X^6 := by
    apply mul_left_cancel₀ (show (2 - 11 * X + 14 * X ^ 2 + 27 * X ^ 4 - 41 * X ^ 5 - 16 * X ^ 6 - 36 * X ^ 7 + 21 * X ^ 8 + X ^ 9 + 8 * X ^ 10 - 6 * X ^ 11 + X ^ 12 : ℚ⟦X⟧) ≠ 0 from
      fun z => by simpa [map_ofNat] using congrArg constantCoeff z)
    linear_combination (-60283 * X - 60283 * X ^ 2 + 588710 * X ^ 3 - 32043 * X ^ 4 + 134686 * X ^ 5 - 514307 * X ^ 6 + 166729 * X ^ 7) * h2 + (379338 - 254222 * X - 3475117 * X ^ 2 + 953316 * X ^ 3 - 17731 * X ^ 4 + 5075740 * X ^ 5 - 2030391 * X ^ 6) * h
  have c := congrArg (coeff (k+7)) q
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at c ⊢
  linarith
