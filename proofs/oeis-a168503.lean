import OMAStatements.S_oeis_a168503

open OMA.S_oeis_a168503 PowerSeries

-- Eliminating the two tails gives a quadratic equation in A, in both directions.
private theorem eliminate (A U V : ℚ⟦X⟧) (hu : U*(1-2*X*V) = 1) (hv : V*(1-3*X*A) = 1) :
    A*(1-X*U) = 1 ↔ A = ((1-2*X)+3*X*(1-X)*A^2) := by
  have hn : 1-2*X-3*X*A ≠ 0 := by
    intro h
    simpa using congrArg constantCoeff h
  have eq : (1-2*X-3*X*A)*(A*(1-X*U)-1) = A - ((1-2*X)+3*X*(1-X)*A^2) := by
    linear_combination -(X*A*(1-3*X*A))*hu - (2*X^2*A*U)*hv
  rw [← sub_eq_zero, ← mul_eq_zero_iff_left hn, eq, sub_eq_zero]

theorem OMA.solution : type_of% @OMA.S_oeis_a168503.main := by
  constructor
  · -- Both factors of the Catalan substitution are polynomials.
    let g : ℚ⟦X⟧ := 1-2*X
    have hs := HasSubst.of_constantCoeff_zero' (show constantCoeff (3*X*(1-X)*g) = 0 by simp)
    let T := substAlgHom hs (map (Nat.castRingHom ℚ) catalanSeries)
    have ht : T^2*(3*X*(1-X)*g) + 1 = T := by
      have c := congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
      simp only [map_add, map_mul, map_one, map_pow, map_X] at c
      simpa only [map_add, map_mul, map_pow, map_one, substAlgHom_X] using congrArg (substAlgHom hs) c
    let A := g*T
    let V := (1-3*X*A)⁻¹
    let U := (1-2*X*V)⁻¹
    have hu : U*(1-2*X*V) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
    have hv : V*(1-3*X*A) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
    refine ⟨A, U, V, (eliminate A U V hu hv).mpr ?_, hu, hv⟩
    unfold A g
    unfold g at ht
    linear_combination -(1-2*X)*ht
  · rintro A U V ⟨ha, hu, hv⟩ n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    -- Differentiate the completed square and extract coefficients while still factored.
    let B := 1-6*X*(1-X)*A
    let P : ℚ⟦X⟧ := 1-12*X+36*X^2-24*X^3
    have sq : B^2 = P := by
      unfold B P
      linear_combination -12*X*(1-X)*(eliminate A U V hu hv).mp ha
    have h := congrArg (coeff (m+4)) (show 2*P*d⁄dX ℚ B = d⁄dX ℚ P * B by
      rw [← sq]; simp; ring)
    simp [← map_ofNat C, P, add_mul, sub_mul, mul_assoc, coeff_X_pow_mul', coeff_derivative] at h
    simp [← map_ofNat C, B, sub_mul, mul_assoc] at h ⊢
    linarith only [h]
