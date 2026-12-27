import OMAStatements.S_oeis_a089324

open OMA.S_oeis_a089324 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a089324.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S^2 = R := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow,
      sq (PowerSeries.binomialSeries ℚ _), ← binomialSeries_add,
      show (1/2+1/2:ℚ) = (1:ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  unfold R at hS
  simp only [a]
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := hS
  have h2 := hG
  apply_fun d⁄dX ℚ at h1 h2
  simp [← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : (4 - 12*X - 20*X^2 + 72*X^3 - 20*X^4 - 12*X^5 + 4*X^6)*d⁄dX ℚ G + (-12 + 32*X - 32*X^3 + 12*X^4)*G = 4 - 16*X + 16*X^3 - 4*X^4 := by
    linear_combination (2 - 12*X^2 + 2*X^4)*h2 - (-12*X + 4*X^3)*hG + (S*h1 - 2*d⁄dX ℚ S*hS)
  apply_fun coeff (m+6) at key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, coeff_derivative, coeff_X_pow_mul', add_assoc] at key ⊢
  linear_combination key/4
