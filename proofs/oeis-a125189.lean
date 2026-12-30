import OMAStatements.S_oeis_a125189

open OMA.S_oeis_a125189 PowerSeries

private theorem identityGF :
    numeratorHead - X * denominatorFactor * gf = radicalFactor * radical := by
  have hz : constantCoeff (radicand-1) = 0 := by simp [radicand]
  have hs := HasSubst.of_constantCoeff_zero' hz
  have rc : constantCoeff radical = 1 := by
    have z := constantCoeff_subst_eq_zero hz (PowerSeries.binomialSeries ℚ (1/2 : ℚ)-1) (by simp)
    have o : subst (radicand-1) (1 : Series) = 1 := by rw [← coe_substAlgHom hs, map_one]
    rw [← constantCoeff_eq, subst_sub hs, o,
      ← radical, map_sub, map_one, sub_eq_zero] at z
    exact z
  let b := numeratorHead - radicalFactor * radical
  have h : X * removeX b = b := by
    ext (_|n)
    · simp [b, numeratorHead, radicalFactor, rc]
    · simp [removeX]
  have hd : constantCoeff denominatorFactor ≠ 0 := by
    simp only [denominatorFactor, ← map_ofNat (C (R := ℚ)) 2, map_mul, map_add, map_sub,
      map_one, map_pow, constantCoeff_X, constantCoeff_C]
    norm_num
  have inv := PowerSeries.mul_inv_cancel _ hd
  change numeratorHead - X * denominatorFactor * (removeX b * denominatorFactor⁻¹) = _
  unfold b at h ⊢
  linear_combination -h - X * removeX (numeratorHead - radicalFactor * radical) * inv

private theorem differential : odeConstant + odeValue * gf + odeDerivative * derivative ℚ gf = 0 := by
  have rs : radical^2 = radicand := by
    have hs := HasSubst.of_constantCoeff_zero' (show constantCoeff (radicand-1) = 0 by simp [radicand])
    have sq : PowerSeries.binomialSeries ℚ (1/2 : ℚ)^2 = 1+X := by
      rw [pow_two, ← binomialSeries_add, show (1/2 : ℚ)+1/2 = ((1 : ℕ) : ℚ) by norm_num,
        binomialSeries_nat, pow_one]
    rw [radical, ← coe_substAlgHom hs, ← map_pow, sq, map_add, map_one, substAlgHom_X]
    ring
  -- Square the whole numerator before differentiating, to eliminate the radical at once.
  let Y := numeratorHead - X * denominatorFactor * gf
  let P := radicalFactor^2 * radicand
  have sq : Y^2 = P := by unfold Y P; rw [identityGF, mul_pow, rs]
  have h : 2*P*d⁄dX ℚ Y = d⁄dX ℚ P * Y := by rw [← sq]; simp; ring
  have hn : (4*(1+X)^3 : Series) ≠ 0 := by
    intro e
    have z := congrArg constantCoeff e
    simp only [← map_ofNat (C (R := ℚ)) 4, map_mul, map_add, map_pow,
      map_one, map_zero, constantCoeff_X, constantCoeff_C] at z
    norm_num at z
  apply mul_left_cancel₀ hn
  simp [Y, P, numeratorHead, denominatorFactor, radicalFactor, radicand, ← map_ofNat C] at h
  simp only [map_ofNat] at h
  simp only [odeConstant, odeValue, odeDerivative, map_ofNat, map_one]
  linear_combination h

theorem OMA.solution : type_of% @OMA.S_oeis_a125189.main := by
  refine ⟨differential, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (coeff (k+8)) differential
  have e (m : ℕ) : coeff m (X*derivative ℚ gf) = m * a m := by
    cases m <;> simp [coeff_derivative, a, mul_comm]
  have f (m) : coeff m gf = a m := rfl
  simp [odeConstant, odeValue, odeDerivative, pow_succ, add_mul, sub_mul, mul_assoc,
    e, f, coeff_X] at h ⊢
  linarith only [h]
