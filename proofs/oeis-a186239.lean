import OMAStatements.S_oeis_a186239

open PowerSeries

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a186239.main := by
  intro G hP n hn
  -- Reduce the first derivative modulo the cubic.
  have nz : ((-6*X^3)*G^2 +
      (-2*X^2)*G +
      (1 - X) : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simp at hc
  have dp := congrArg (derivative ℚ) hP
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dp
  have r : X*(83*X^3 + 14*X^2 + 23*X - 8) * derivative ℚ G =
      (2*X^2*(17*X + 1))*G^2 +
      (-83*X^3 - 5*X^2 - 30*X + 12)*G +
      (2*(5*X - 6)) := by
    apply mul_left_cancel₀ nz
    linear_combination (X*(83*X^3 + 14*X^2 + 23*X - 8)) * dp -
      (2*(51*G*X^3 + 3*G*X^2 + 5*X^2 - 11*X + 6)) * hP
  have dr := congrArg (derivative ℚ) r
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dr
  have ode : (-1411*X^6 - 321*X^5 - 405*X^4 + 113*X^3 + 8*X^2) * derivative ℚ (derivative ℚ G) +
      (-5644*X^5 - 1248*X^4 - 1236*X^3 + 248*X^2 + 28*X) * derivative ℚ G +
      (-2822*X^4 - 606*X^3 - 366*X^2 - 50*X + 12) * G =
      12 - 10*X := by
    have hq : (83*X^3 + 14*X^2 + 23*X - 8 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ hq
    linear_combination
      (-X*(17*X + 1)*(83*X^3 + 14*X^2 + 23*X - 8)) * dr +
      (-1156*G*X^4 - 136*G*X^3 - 4*G*X^2 + 1411*X^4 - 34*X^3 + 103*X^2 - 16*X + 8) * r +
      (4*X*(17*X + 1)^3) * hP
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|_|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero,
      coeff_zero_eq_constantCoeff_apply] <;>
    linear_combination e
