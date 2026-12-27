import OMAStatements.S_oeis_a097331
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a097331.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hD : (4*X^2)*G = 2*X + 4*X^2 + (-2*X)*S := by
    linear_combination (1 - 1*S)*h2 + (-1 + G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, ← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have h : d⁄dX ℚ G * (X - 4*X^3) + G = 1 + 2*X := by
    apply mul_left_cancel₀ (show (-16 * X^2 : ℚ⟦X⟧) ≠ 0 by simp [← map_ofNat C])
    linear_combination (-4*X + 16*X^3)*e2 - (-4 + 32*X^2)*hD + 4*X^2*(S*e1 - 2*d⁄dX ℚ S*h1)
  apply_fun (· * (1 + X)) at h
  apply_fun coeff (m+3) at h
  cases m <;> simp [pow_succ, mul_sub, mul_add, add_mul, sub_mul, ← mul_assoc,
    coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;> linarith
