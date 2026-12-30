import OMAStatements.S_oeis_a162475

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a162475.main := by
  intro T G hT _ hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have w : ((1-X)^4-2*X*G)^2 = (1-X)^4*((1-X)^4-4*X) := by
    rw [hG]
    linear_combination (1-X)^4*hT
  have t := congrArg (derivative ℚ) w
  simp [← map_ofNat C] at t
  simp only [map_ofNat] at t
  have E : 2*(-2*(X*(((1-X)^4-4*X)*((1-X)*derivative ℚ G)))
      - 2*((((1-X)^4-4*X)*(1-X) + X*(4*((1-X)^4-4*X)+2+6*X))*G) + (2+6*X)*(1-X)^4) = 0 :=
    by
      apply mul_left_cancel₀ (show ((1-X)^3 : ℚ⟦X⟧) ≠ 0 from fun e => by simpa using congrArg constantCoeff e)
      linear_combination ((1-X)^4-2*X*G)*t + 4*(2*(1-X)^3+G+X*derivative ℚ G)*w
  simp only [← map_ofNat (C (R := ℚ))] at E
  have c := congrArg (coeff (m+6)) E
  simp [mul_add, mul_sub, add_mul, sub_mul, mul_assoc, pow_succ, coeff_derivative, coeff_X] at c ⊢
  linear_combination (-1/4 : ℚ) * c
