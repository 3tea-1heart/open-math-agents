import OMAStatements.S_oeis_a055392
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a055392.main := by
  intro T W G h1 _ h2 _ h3 _ n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have t1 := congrArg (d⁄dX ℚ) h3
  have t2 := congrArg (d⁄dX ℚ) h2
  have t3 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, ← map_ofNat C] at t1 t2 t3
  simp only [map_ofNat] at t1 t2 t3
  have e3 : (2 - 8 * X) * d⁄dX ℚ T = -4 * T := by
    linear_combination T * t3 - 2 * d⁄dX ℚ T * h1
  have e4 : (10 - 8 * X - 128 * X ^ 2) * d⁄dX ℚ W = (8 - 32 * X) * W + 12 * T * W := by
    linear_combination ((3 - 12 * X) * W + (2 - 8 * X) * T * W) * t2 - (3 * W + 2 * T * W) * e3 + ((-6 +
      24 * X) * d⁄dX ℚ W + (-4 + 16 * X) * T * d⁄dX ℚ W) * h2 + (8 * W + (8 - 32 * X) * d⁄dX ℚ W) * h1
  have e5 : (20 - 16 * X - 256 * X ^ 2) * d⁄dX ℚ G = (8 - 32 * X) * W + 12 * T * W := by
    linear_combination (10 - 8 * X - 128 * X ^ 2) * t1 + e4
  have t4 := congrArg (d⁄dX ℚ) e5
  simp [Derivation.leibniz, ← map_ofNat C] at t4
  simp only [map_ofNat] at t4
  let P := d⁄dX ℚ (X * G)
  let Q := d⁄dX ℚ (X * P)
  have key : 4000 * G - 6000 * P + 2000 * Q +
      X * (4800 * G - 6800 * P + 2000 * Q +
      X * (32640 * G - 33040 * P + 2000 * Q +
      X * (-1060136 * G + 1623660 * P - 560644 * Q +
      X * (222456 * G - 200072 * P + 2000 * Q +
      X * (5882160 * G - 12548608 * P + 6274304 * Q))))) =
      800 * X ^ 2 + 1440 * X ^ 3 + 12192 * X ^ 4 - 196072 * X ^ 5 := by
    simp only [Q, P, Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    apply mul_left_cancel₀ (show ((-5 + 4 * X + 64 * X ^ 2) : ℚ⟦X⟧) ≠ 0 from
      fun hz => by simpa [← map_ofNat C] using congrArg constantCoeff hz)
    linear_combination (-500 * X ^ 2 - 500 * X ^ 3 - 500 * X ^ 4 + 140161 * X ^ 5 - 500 * X ^ 6 -
      1568576 * X ^ 7) * t4 + (-200 * X ^ 2 - 6760 * X ^ 3 - 14568 * X ^ 4 - 48518 * X ^ 5 +
      1568576 * X ^ 6) * e5 + (-400 * X ^ 2 + 880 * X ^ 3 - 3216 * X ^ 4 + 122420 * X ^ 5 - 392144 * X ^ 6 +
      (-600 * X ^ 2 - 1080 * X ^ 3 - 9144 * X ^ 4 + 147054 * X ^ 5) * T) * e4 + (-3000 * X ^ 2 -
      15000 * X ^ 3 - 63000 * X ^ 4 + 588966 * X ^ 5 + 2352864 * X ^ 6) * W * e3 + (-4000 * X ^ 2 -
      4000 * X ^ 3 - 4000 * X ^ 4 + 1121288 * X ^ 5 - 4000 * X ^ 6 - 12548608 * X ^ 7) * h3 +
      (-7200 * X ^ 2 - 12960 * X ^ 3 - 109728 * X ^ 4 + 1764648 * X ^ 5) * W * h1
  have := congrArg (coeff (m + 6)) key
  simp [Q, P, ← map_ofNat C, coeff_derivative, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination (1 / 4 : ℚ) * this
