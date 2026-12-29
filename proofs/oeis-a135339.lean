import OMAStatements.S_oeis_a135339

open OMA.S_oeis_a135339 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a135339.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S^2 = 1 - 4*X := by
    have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
    rw [S, ← subst_pow u, sq, ← binomialSeries_add,
      show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, binomialSeries_nat]
    simp [← coe_substAlgHom u, substAlgHom_X]
    unfold R
    ring
  simp only [a]
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : (8*X - 20*X^2 - 44*X^3 - 16*X^4)*d⁄dX ℚ G + (4*X + 68*X^2 + 24*X^3)*G = 8*X + 36*X^3 + 4*X^4 := by
    linear_combination -X * (2*(1+X)*(4*X-1)*h2 - 20*X*hG +
      (1+X)^3*(S*h1 - 2*d⁄dX ℚ S*hS))
  have h := congrArg (coeff (m+5)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4
