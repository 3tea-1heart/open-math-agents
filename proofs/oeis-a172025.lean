import OMAStatements.S_oeis_a172025
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a172025.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k

  have hD : (64-224*X-128*X^2)*X^3*G = (16-32*X-32*X^2)*S - (16-64*X) := by grind
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (2*X - 11*X^2 + 6*X^3 + 22*X^4 + 8*X^5) + G * (6 - 32*X + 12*X^2 + 48*X^3 + 20*X^4) = 6 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (64-256*X : ℚ⟦X⟧) ≠ 0 from
        fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h) (pow_ne_zero 2 X_ne_zero))
    linear_combination (2*(1-4*X)*(1-2*X-2*X^2)*e2 - 2*((1-4*X)*(-2-4*X)-2*(1-2*X-2*X^2))*hD +
      (1-2*X-2*X^2)^2*16*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1
  have h : (d⁄dX ℚ) (d⁄dX ℚ G) * (2*X^2 - 7*X^3 - 4*X^4) + d⁄dX ℚ G * (8*X - 38*X^2 - 30*X^3) + G * (-32*X - 40*X^2) = 0 :=
    mul_left_cancel₀ (show (-1 + 2*X + 2*X^2 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h) (by linear_combination (-X)*d1)
  have h := congrArg (coeff (m+2)) h
  rcases m with _|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
