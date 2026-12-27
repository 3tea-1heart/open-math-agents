import OMAStatements.S_oeis_a182879
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a182879.main := by
  intro S G h1 h0 h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k

  -- Both polynomial factors together are S². Differentiate their product with S and G.
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) h2
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-X + 2*X^2 - X^3 + 7*X^4 - X^5 + 3*X^6 - 4*X^7 + X^8) + G * (1 + X + 8*X^2 - 3*X^3 + 7*X^5 - 7*X^6 + 2*X^7) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (2 : ℚ⟦X⟧) ≠ 0 from
        fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)
      (show S ≠ 0 from fun h => by simp [h] at h0))
    linear_combination -(2*(X+2*X^3-X^4)*e2 - 2*(1+6*X^2-4*X^3)*h2 - (X+2*X^3-X^4)*G*(S*e1-2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1
  have h : (d⁄dX ℚ) (d⁄dX ℚ G) * (310*X^2 - 882*X^3 + 214*X^4 - 358*X^5 + 834*X^6 - 262*X^7) + d⁄dX ℚ G * (-781*X + 1199*X^2 - 1833*X^3 - 2965*X^4 + 3875*X^5 - 1433*X^6) + G * (781 - 716*X - 1199*X^2 - 2644*X^3 + 2885*X^4 - 1294*X^5) = 0 :=
    mul_left_cancel₀ (show (-1 - 2*X^2 + X^3 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-781 + 1187*X)*h + (310*X - 262*X^2)*d1)
  have h := congrArg (coeff (m+5)) h
  rcases m with _|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
