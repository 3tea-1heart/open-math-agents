import OMAStatements.S_oeis_a089073

-- Problem: A089073: Number of symmetric non-crossing connected graphs on n equidistant nodes on a circle.
-- Upstream: formal-conjectures statements/oeis-a089073.lean:0 (declaration OMA.S_oeis_a089073.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

open PowerSeries

private theorem dnum (n : ℕ) [n.AtLeastTwo] : derivative ℚ (OfNat.ofNat n : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a089073.main := by
  intro T G hT _ hG n hn
  -- The cubic gives a second-order equation for T, with shifts separated by four.
  have hd := congrArg (derivative ℚ) hT
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum 4] at hd
  have r : (1 - 108*X^4) * derivative ℚ T = 12*X + 72*X^3*T - 8*X*T^2 := by
    have two : (2 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hh := congrArg constantCoeff h
      norm_num [map_ofNat] at hh
    apply mul_left_cancel₀ two
    linear_combination
      (6*X^2 + (1-72*X^4)*T - 4*X^2*T^2) * hd +
      (24*X + (-2+216*X^4)*derivative ℚ T + 144*X^3*T +
        12*X^2*T*derivative ℚ T + 8*X*T^2) * hT
  have dr := congrArg (derivative ℚ) r
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum 108, dnum 12, dnum 72, dnum 8] at dr
  have ode : (X - 108*X^5) * derivative ℚ (derivative ℚ T) +
      (3 - 540*X^4) * derivative ℚ T - 240*X^3*T = 16*X := by
    have nz : (1 - 108*X^4 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      simpa using congrArg constantCoeff h
    apply mul_left_cancel₀ nz
    linear_combination X*(1-108*X^4) * dr + (3-36*X^4-16*X^2*T) * r - 32*X * hT
  have t (k : ℕ) : ((k : ℚ)+4)*(k+6)*coeff (k+4) T =
      (108*k*(k+4)+240)*coeff k T := by
    have e := congrArg (coeff (k+3)) ode
    clear * - e
    rcases k with _|_|k <;>
      simp (disch := omega) [sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
        coeff_X_pow_mul', coeff_derivative] at e <;>
      simp only [Nat.cast_zero, Nat.cast_succ, coeff_zero_eq_constantCoeff_apply] <;>
      linear_combination e
  have g (k : ℕ) : coeff (k+1) G = (coeff (k+1) T + 2 * coeff k T)/2 := by
    have e := congrArg (coeff (k+1)) hG
    simp [add_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _)] at e
    linear_combination e / 2
  -- The three middle coefficients cancel after substituting the equation for G.
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat]
  rw [g (m+4), g (m+3), g (m+2), g (m+1), g m]
  have t1 := t (m+1)
  push_cast at t1
  linear_combination ((23*((m : ℚ)+5)^2 - 162*(m+5) + 199) / 2) * t1 +
    (23*((m : ℚ)+5)^2 - 116*(m+5) + 60) * t m
