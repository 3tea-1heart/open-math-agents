import OMAStatements.S_oeis_a158495

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a158495.main :=
  fun | S, G, h1, _, h2, m+3, _ => by
          have t1 := congr(d⁄dX ℚ $h2)
          have t2 := congr(d⁄dX ℚ $h1)
          simp [← map_ofNat C] at t1 t2
          simp only [map_ofNat] at t1 t2
          have e1 : (2 - 8 * X) * d⁄dX ℚ S = -4 * S := by
            linear_combination S * t2 - 2 * d⁄dX ℚ S * h1
          have key : -4 * G + 4 * d⁄dX ℚ (X * G) + 24 * (X * G) - 24 * (X * d⁄dX ℚ (X * G)) - 16 * (X * (X * G)) + 32 * (X * (X * d⁄dX ℚ (X * G))) = -4 * X + 16 * X ^ 2 := by
            simp
            linear_combination (2 * X - 8 * X ^ 2) * t1 + X * e1 + 4 * X * h2
          have := congr(coeff (m+3) $key)
          simp [← map_ofNat C, coeff_derivative, -Derivation.leibniz] at this
          push_cast at this ⊢
          linear_combination (1 / 4 : ℚ) * this
