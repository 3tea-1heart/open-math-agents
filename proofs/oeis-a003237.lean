import OMAStatements.S_oeis_a003237

open OMA.S_oeis_a003237 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a003237.main) := by
  intro h
  simp only [← map_ofNat (C : ℤ →+* _), mul_sub, mul_add, mul_one, ← mul_assoc, ← pow_succ'] at h
  apply_fun coeff 12 at h
  simp only [map_add, map_sub, coeff_succ_mul_X (R := ℤ) 11, coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_X, coeff_X_pow] at h
  revert h
  decide
