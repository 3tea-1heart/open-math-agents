import OMAStatements.S_oeis_a117187
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a117187.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k

  have hD : 4*X^4*(1-4*X^2)*G = (2+2*X)*(1-2*X^2)*S - (2+2*X)*(1-4*X^2) := by grind
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X + X^2 - 6*X^3 - 6*X^4 + 8*X^5 + 8*X^6) + G * (4 + 3*X - 24*X^2 - 18*X^3 + 24*X^4 + 16*X^5) = 4 + 8*X + 4*X^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (8-32*X^2 : ℚ⟦X⟧) ≠ 0 from
        fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h) (pow_ne_zero 3 X_ne_zero))
    linear_combination (2*(1-4*X^2)*((1+X)*(1-2*X^2))*e2 - 2*((1-4*X^2)*(1-4*X-6*X^2)-4*X*((1+X)*(1-2*X^2)))*hD +
      ((1+X)*(1-2*X^2))^2*2*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1
  have h : (d⁄dX ℚ) (d⁄dX ℚ G) * (31*X^2 + 37*X^3 - 124*X^4 - 148*X^5) + d⁄dX ℚ G * (143*X + 135*X^2 - 944*X^3 - 984*X^4) + G * (-48 - 95*X - 1240*X^2 - 1080*X^3) = -48 :=
    mul_left_cancel₀ (show (-1 - X + 2*X^2 + 2*X^3 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h) (by linear_combination (12 + 50*X)*h + (-31*X - 37*X^2)*d1)
  have h := congrArg (coeff (m+3)) h
  rcases m with _|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
