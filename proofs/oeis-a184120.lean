import OMAStatements.S_oeis_a184120
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a184120.main := by
  intro T G t1 _ t2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have e := congrArg (d⁄dX ℚ) t1
  have f := congrArg (d⁄dX ℚ) t2
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e f
  have h : d⁄dX ℚ G * (-X - 4*X^2 - 4*X^3 - 8*X^4 - 4*X^5) + G * (-1 - 6*X - 4*X^2 - 4*X^3 - 4*X^4) = -1 + 2*X^2 := by
    apply mul_left_cancel₀ (show (4 : ℚ⟦X⟧) ≠ 0 from
        fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)
    linear_combination
      (1 + 4*X + 2*X^2)*T*e -
        (2*(1 + 4*X + 2*X^2)*d⁄dX ℚ T + (4 + 4*X)*T)*t1 -
        2*(1 + 4*X + 2*X^2)*(1 + 2*X^2)*f - 4*(1 - 2*X^2)*t2
  have h := congrArg (coeff (m+4)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
