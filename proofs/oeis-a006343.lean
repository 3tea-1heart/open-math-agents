import OMAStatements.S_oeis_a006343
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a006343.main := by
  intro G h1 _ _ n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have t1 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, ← map_ofNat C] at t1
  simp only [map_ofNat] at t1
  have e1 : (X ^ 2 - 6 * X ^ 3 + 7 * X ^ 4 + 6 * X ^ 5 - 31 * X ^ 6) * d⁄dX ℚ G = -X + 7 * X ^ 2 -
      3 * X ^ 3 + (X - 7 * X ^ 2 + 4 * X ^ 3 - 7 * X ^ 4 + 31 * X ^ 5) * G + (4 * X ^ 4 -
      20 * X ^ 5) * G ^ 2 := by
    linear_combination (-2 + 5 * X - 4 * X ^ 2 - 12 * X ^ 3 + 13 * X ^ 4 - 4 * X ^ 5 + (2 - 6 * X +
      6 * X ^ 2 + 12 * X ^ 3 - 21 * X ^ 4 + 7 * X ^ 5 + 9 * X ^ 6) * G + (2 * X ^ 3 - 4 * X ^ 4 + 2 * X ^ 5 +
      12 * X ^ 6 - 6 * X ^ 7) * G ^ 2) * t1 + (X - 7 * X ^ 2 + 3 * X ^ 3 + (2 - 4 * X - 4 * X ^ 2 +
      21 * X ^ 3 - 9 * X ^ 4 - 27 * X ^ 5) * G + (-4 + 12 * X - 12 * X ^ 2 - 26 * X ^ 3 + 45 * X ^ 4 -
      15 * X ^ 5 - 27 * X ^ 6) * d⁄dX ℚ G + (-6 * X ^ 3 + 12 * X ^ 4 - 6 * X ^ 5 - 36 * X ^ 6 +
      18 * X ^ 7) * G * d⁄dX ℚ G + (-6 * X ^ 2 + 12 * X ^ 3 - 6 * X ^ 4 - 36 * X ^ 5 +
      18 * X ^ 6) * G ^ 2) * h1
  have t2 := congrArg (d⁄dX ℚ) e1
  simp [Derivation.leibniz, ← map_ofNat C] at t2
  simp only [map_ofNat] at t2
  let F := X * G
  let P := X * d⁄dX ℚ F
  let Q := X * d⁄dX ℚ P
  have key : 4 * F - Q + X * (-45 * F - 2 * P + 11 * Q +
      X * (132 * F + 8 * P - 37 * Q +
      X * (-56 * F - 9 * P + 29 * Q +
      X * (77 * P + 61 * Q - X * (155 * P + 155 * Q))))) =
      3 * X - 36 * X ^ 2 + 98 * X ^ 3 := by
    simp only [Q, P, F, Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    apply mul_left_cancel₀ (show ((-1 + 6 * X - 7 * X ^ 2 - 6 * X ^ 3 + 31 * X ^ 4) : ℚ⟦X⟧) ≠ 0 from
      fun hz => by simpa [← map_ofNat C] using congrArg constantCoeff hz)
    linear_combination (X - 11 * X ^ 2 + 37 * X ^ 3 - 29 * X ^ 4 - 61 * X ^ 5 + 155 * X ^ 6) * t2 + (2 -
      15 * X + 24 * X ^ 2 + 5 * X ^ 3 + 142 * X ^ 4 - 465 * X ^ 5 + (8 * X ^ 3 - 80 * X ^ 4 +
      200 * X ^ 5) * G) * e1 + (32 * X ^ 4 - 480 * X ^ 5 + 2400 * X ^ 6 - 4000 * X ^ 7) * h1
  have := congrArg (coeff (m + 6)) key
  simp [Q, P, F, ← map_ofNat C, coeff_derivative, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination this
