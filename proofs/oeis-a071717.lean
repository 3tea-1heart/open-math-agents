import OMAStatements.S_oeis_a071717
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a071717.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hD : 2*X^2*G = 1 - X - 3*X^2 + (-1 - X + X^2)*S := by
    apply mul_left_cancel₀ (show (32 * X^4 : ℚ⟦X⟧) ≠ 0 by simp [← map_ofNat C])
    grind
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, ← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have h : d⁄dX ℚ G * (-X + 3*X^2 + 5*X^3 - 4*X^4) + G * (-2 + 5*X + 2*X^2 + 2*X^3) = -2 - X - 6*X^2 - 3*X^3 := by
    apply mul_left_cancel₀ (show (4 * X : ℚ⟦X⟧) ≠ 0 by simp [← map_ofNat C])
    linear_combination 2*(-1 + 3*X + 5*X^2 - 4*X^3)*e2 +
      2*(-1 - 8*X + 10*X^2)*hD + (1 + 2*X - X^2 - 2*X^3 + X^4)*(S*e1 - 2*d⁄dX ℚ S*h1)
  have h := congrArg (coeff (m+4)) h
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢
  grind
