import OMAStatements.S_oeis_a172062
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a172062.main :=
  fun | S, c, G, h1, _, h2, h3, m+2, _ => by
          -- Clear the power of c at once before eliminating the square root.
          have aux : (2*X)^5 * (G * (3*S-1+4*X)) = 2*(1-S)^5 := by
            rw [h3,mul_left_comm,← mul_pow,h2]
          have hD : (-8192*X^10 + 28672*X^11 + 16384*X^12)*G = 2048*X^5 - 12288*X^6 + 14336*X^7 + 8192*X^8 + (-2048*X^5 + 8192*X^6 - 2048*X^7 - 4096*X^8)*S := by
            linear_combination (2*X)^5 * (-1 + 4*X - 3*S) * aux +
              (2112*X^5 - 4096*X^6 - 2048*X^7 + 9216*X^10*G + (-2176*X^5 + 768*X^6 + 1024*X^7)*S + (1792*X^5 + 512*X^6)*S^2 + (-896*X^5 - 256*X^6)*S^3 + 192*X^5*S^4)*h1
          have e1 := congr(d⁄dX ℚ $h1)
          have e2 := congr(d⁄dX ℚ $hD)
          simp [← map_ofNat C] at e1 e2
          simp only [map_ofNat] at e1 e2
          have h : d⁄dX ℚ G * (-2*X + 15*X^2 - 26*X^3 - 13*X^4 + 18*X^5 + 8*X^6) + G * (-10 + 70*X - 104*X^2 - 72*X^3 + 52*X^4 + 28*X^5) = -10 - 2*X :=
            mul_left_cancel₀ (show (X^14*(-16777216 + 67108864*X) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h)) (by linear_combination (-4096*X^5 + 32768*X^6 - 69632*X^7 + 8192*X^8 + 32768*X^9)*e2 - (-20480*X^4 + 188416*X^5 - 454656*X^6 + 57344*X^7 + 278528*X^8)*hD + (4194304*X^10 - 33554432*X^11 + 75497472*X^12 - 16777216*X^13 - 62914560*X^14 + 16777216*X^15 + 16777216*X^16)*(S*e1 - 2*d⁄dX ℚ S*h1))
          have d1 := congr(d⁄dX ℚ $h)
          have d2 := congr(d⁄dX ℚ $d1)
          simp [← map_ofNat C] at d1 d2
          simp only [map_ofNat] at d1 d2
          have h : (d⁄dX ℚ) ((d⁄dX ℚ) (d⁄dX ℚ G)) * (6*X^3 - 21*X^4 - 12*X^5) + (d⁄dX ℚ) (d⁄dX ℚ G) * (62*X^2 - 268*X^3 - 190*X^4) + d⁄dX ℚ G * (120*X - 890*X^2 - 814*X^3) + G * (-720*X - 896*X^2) = 0 :=
            mul_left_cancel₀ (show (1 - 8*X + 18*X^2 - 4*X^3 - 15*X^4 + 4*X^5 + 4*X^6 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h) (by linear_combination (2*X - 6*X^2 + 2*X^3)*h + (-10*X + 28*X^2 - 4*X^3 - 2*X^4)*d1 + (-3*X^2 + 12*X^3 - 3*X^4 - 6*X^5)*d2)
          have h := congr(coeff (m+2) $h)
          rcases m with _|_|_|m <;>
          simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
          linarith
