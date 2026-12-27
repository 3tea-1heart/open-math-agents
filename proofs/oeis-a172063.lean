import OMAStatements.S_oeis_a172063
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a172063.main :=
  fun | S, c, G, h1, _, h2, h3, m+2, _ => by
          -- Clear the power of c at once before eliminating the square root.
          have aux : (2*X)^6 * (G * (3*S-1+4*X)) = 2*(1-S)^6 := by
            rw [h3,mul_left_comm,← mul_pow,h2]
          have hD : (-32768*X^12 + 114688*X^13 + 65536*X^14)*G = 8192*X^6 - 57344*X^7 + 98304*X^8 + 8192*X^9 - 32768*X^10 + (-8192*X^6 + 40960*X^7 - 32768*X^8 - 24576*X^9)*S := by
            linear_combination (2*X)^6 * (-1 + 4*X - 3*S) * aux +
              (8320*X^6 - 24576*X^7 + 8192*X^9 + 36864*X^12*G + (-8576*X^6 + 9728*X^7 + 6144*X^8)*S + (7936*X^6 - 512*X^7 - 2048*X^8)*S^2 + (-5376*X^6 - 1536*X^7)*S^3 + (2176*X^6 + 512*X^7)*S^4 - 384*X^6*S^5)*h1
          have e1 := congr(d⁄dX ℚ $h1)
          have e2 := congr(d⁄dX ℚ $hD)
          simp [← map_ofNat C] at e1 e2
          simp only [map_ofNat] at e1 e2
          have h : d⁄dX ℚ G * (-2*X + 17*X^2 - 39*X^3 + 2*X^4 + 37*X^5 + 12*X^6) + G * (-12 + 95*X - 192*X^2 - 24*X^3 + 160*X^4 + 54*X^5) = -12 - 3*X :=
            mul_left_cancel₀ (show (X^17*(-268435456 + 1073741824*X) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h)) (by linear_combination (-16384*X^6 + 147456*X^7 - 393216*X^8 + 212992*X^9 + 196608*X^10)*e2 - (-98304*X^5 + 999424*X^6 - 2981888*X^7 + 1785856*X^8 + 1867776*X^9)*hD + (67108864*X^12 - 671088640*X^13 + 2214592512*X^14 - 2281701376*X^15 - 939524096*X^16 + 1610612736*X^17 + 603979776*X^18)*(S*e1 - 2*d⁄dX ℚ S*h1))
          have d1 := congr(d⁄dX ℚ $h)
          have d2 := congr(d⁄dX ℚ $d1)
          simp [← map_ofNat C] at d1 d2
          simp only [map_ofNat] at d1 d2
          have h : (d⁄dX ℚ) ((d⁄dX ℚ) (d⁄dX ℚ G)) * (2*X^3 - 7*X^4 - 4*X^5) + (d⁄dX ℚ) (d⁄dX ℚ G) * (24*X^2 - 101*X^3 - 70*X^4) + d⁄dX ℚ G * (56*X - 392*X^2 - 338*X^3) + G * (-392*X - 432*X^2) = 0 :=
            mul_left_cancel₀ (show (1 - 10*X + 33*X^2 - 34*X^3 - 14*X^4 + 24*X^5 + 9*X^6 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h) (by linear_combination (X - 4*X^2 + 3*X^3)*h + (-4*X + 15*X^2 - 8*X^3 - 3*X^4)*d1 + (-X^2 + 5*X^3 - 4*X^4 - 3*X^5)*d2)
          have h := congr(coeff (m+2) $h)
          rcases m with _|_|_|m <;>
          simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
          linarith
