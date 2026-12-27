import OMAStatements.S_oeis_a114191

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a114191.main := by
  intro S c G hS _ hc hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have w : 4*S = 12-8*(1-X)*G := by grind
  have t := congrArg (d⁄dX ℚ) w
  have e := congrArg (d⁄dX ℚ) hS
  simp [← map_ofNat C] at e t
  simp only [map_ofNat] at e t
  have key : d⁄dX ℚ G*(16+112*X-128*X^2) + G*(-80-64*X) = -96 := by
    linear_combination 2*(1+8*X)*t - 8*w - 4*(S*e-2*d⁄dX ℚ S*hS)
  have h := congrArg (coeff (m+1)) key
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
