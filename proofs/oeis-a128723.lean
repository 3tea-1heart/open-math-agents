import OMAStatements.S_oeis_a128723

open OMA.S_oeis_a128723 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a128723.main := by
  have h : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have hS : S * S = R := by
    rw [S, ← subst_mul h, ← binomialSeries_add, add_halves, ← Nat.cast_one (R := ℚ), binomialSeries_nat]
    simp [← coe_substAlgHom h, substAlgHom_X h]
  set A := (1 - X^2 - S) * (3+X)⁻¹ with hA
  have root : S = 1-X^2-A*(3+X) := by
    rw [hA, mul_assoc, PowerSeries.inv_mul_cancel]
    · ring
    · simp [← map_ofNat C]
  have h : 2*(S*S)*d⁄dX ℚ S = d⁄dX ℚ (S*S)*S := by simp; ring
  rw [hS, root] at h
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a, ← hA]
  simp [R, ← map_ofNat C] at h
  simp only [map_ofNat] at h
  ring_nf at h
  have e := congr(coeff (m+4) $h)
  simp [← map_ofNat C, coeff_X_pow_mul', coeff_mul_X_pow', coeff_X, coeff_X_pow, coeff_derivative] at e ⊢
  linear_combination -e/2
