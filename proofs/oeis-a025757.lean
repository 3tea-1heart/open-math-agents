import OMAStatements.S_oeis_a025757
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a025757.main := by
  intro T G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e1 : (80 + 16 * X) * G = 108 - 36 * T + 12 * T ^ 2 - 4 * T ^ 3 := by
    linear_combination (27 - 9 * T + 3 * T ^ 2 - T ^ 3) * h2 + G * h1
  have t1 := congrArg (d⁄dX ℚ) e1
  have t2 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, ← map_ofNat C] at t1 t2
  simp only [map_ofNat] at t1 t2
  have e2 : (4 - 64 * X) * d⁄dX ℚ T = -16 * T := by
    linear_combination T * t2 - 4 * d⁄dX ℚ T * h1
  have e3 : (400 - 6240 * X - 2544 * X ^ 2 - 256 * X ^ 3) * d⁄dX ℚ G = -108 + 1728 * X + (756 -
      432 * X) * T + (-492 + 96 * X) * T ^ 2 + (244 - 16 * X) * T ^ 3 := by
    linear_combination (5 - 79 * X - 16 * X ^ 2) * t1 + (-45 - 9 * X + (30 + 6 * X) * T - (15 +
      3 * X) * T ^ 2) * e2 + (-1 + 16 * X) * e1
  have t3 := congrArg (d⁄dX ℚ) e3
  simp [Derivation.leibniz, ← map_ofNat C] at t3
  simp only [map_ofNat] at t3
  have e4 : (2000 - 62800 * X + 473840 * X ^ 2 + 299536 * X ^ 3 + 60928 * X ^ 4 + 4096 * X ^ 5) * d⁄dX ℚ (d⁄dX ℚ G) = 216 - 6912 * X + 55296 * X ^ 2 + (41688 + 42336 * X - 12096 * X ^ 2) * T + (-18216 - 23616 * X + 2304 * X ^ 2) * T ^ 2 + (4312 + 9760 * X - 320 * X ^ 2) * T ^ 3 := by
    linear_combination (5 - 79 * X - 16 * X ^ 2) * t3 + (78 + 48 * X) * e3 + (945 - 351 * X - 108 * X ^ 2 +
      (-1230 - 6 * X + 48 * X ^ 2) * T + (915 + 123 * X - 12 * X ^ 2) * T ^ 2) * e2
  have t4 := congrArg (d⁄dX ℚ) e4
  simp [Derivation.leibniz, ← map_ofNat C] at t4
  simp only [map_ofNat] at t4
  let P := d⁄dX ℚ (X * G)
  let Q := d⁄dX ℚ (X * P)
  let R := d⁄dX ℚ (X * Q)
  have key : -480 * G + 880 * P - 480 * Q + 80 * R +
      X * (19200 * G - 36448 * P + 21072 * Q - 3824 * R +
      X * (-249600 * G + 494208 * P - 305280 * Q + 60672 * R +
      X * (1075200 * G - 2178304 * P + 1449984 * Q - 315392 * R +
      X * (6144 * G - 45056 * P + 98304 * Q - 65536 * R)))) = 41472 * X ^ 3 := by
    simp only [R, Q, P, Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    apply mul_left_cancel₀ (show ((25 + 10 * X + X ^ 2) : ℚ⟦X⟧) ≠ 0 from
      fun hz => by simpa [← map_ofNat C] using congrArg constantCoeff hz)
    linear_combination (X ^ 3 - 16 * X ^ 4) * t4 + 8 * X ^ 3 * e4 + (192 * X ^ 3 + 816 * X ^ 4) * e3 +
      (10422 * X ^ 3 + 10584 * X ^ 4 - 3024 * X ^ 5 + (-9108 * X ^ 3 - 11808 * X ^ 4 + 1152 * X ^ 5) * T +
      (3234 * X ^ 3 + 7320 * X ^ 4 - 240 * X ^ 5) * T ^ 2) * e2 + (9840 * X ^ 3 + 48 * X ^ 4 -
      384 * X ^ 5) * e1
  have := congrArg (coeff (m + 4)) key
  simp [R, Q, P, ← map_ofNat C, coeff_derivative, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination (1 / 16 : ℚ) * this
