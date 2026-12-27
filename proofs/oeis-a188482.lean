import OMAStatements.S_oeis_a188482
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a188482.main := by
  intro S G hS _ hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have dS := congrArg (d⁄dX ℚ) hS
  have dG := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at dS dG
  simp only [map_ofNat] at dS dG
  have h : d⁄dX ℚ G * (-X + 7*X^2 - 8*X^3 - 15*X^4 - 4*X^5) +
      G * (1 - 2*X - 2*X^2 - 22*X^3 - 10*X^4) = 1 - 2*X + X^2 := by
    apply mul_left_cancel₀ (show (4*(1-4*X) : ℚ⟦X⟧) ≠ 0 from fun h => by
      simpa [← map_ofNat C] using congrArg constantCoeff h)
    linear_combination -2*X*(1-4*X)*dG + 2*(1-6*X)*hG - X^2*(S*dS-2*d⁄dX ℚ S*hS)
  have h := congrArg (coeff (m+4)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
