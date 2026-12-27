import OMAStatements.S_oeis_a104624
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a104624.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have e := congrArg (d⁄dX ℚ) h1
  have f := congrArg (d⁄dX ℚ) h2
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e f
  have h : d⁄dX ℚ G * (X + X^2 + 4*X^3 + 4*X^4) + G * (-4*X^2 - 4*X^3) = -2*X - 2*X^2 :=
    by
      apply mul_left_cancel₀ (show (2 : ℚ⟦X⟧) ≠ 0 from
        fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)
      linear_combination (X + X^2) * ((2 + 8*X^2)*f - 8*X*h2 + S*e - 2*d⁄dX ℚ S*h1)
  have h := congrArg (coeff (m+3)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
