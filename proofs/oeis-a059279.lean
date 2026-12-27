import OMAStatements.S_oeis_a059279
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a059279.main := by
  intro T G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have t1 := congrArg (d⁄dX ℚ) h2
  have t2 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, ← map_ofNat C] at t1 t2
  simp only [map_ofNat] at t1 t2
  have e1 : (2 - 16 * X + 32 * X ^ 2 - 16 * X ^ 3) * d⁄dX ℚ T = (-4 + 8 * X - 8 * X ^ 2) * T := by
    linear_combination (1 - 2 * X) * T * t2 + (2 * T + (-2 + 4 * X) * d⁄dX ℚ T) * h1
  let F := X * G
  let P := d⁄dX ℚ F
  have key : 4 * P + 8 * F + X * (-32 * P - 16 * F +
      X * (64 * P + 16 * F - X * (32 * P))) = 4 - 8 * X + 8 * X ^ 2 := by
    simp only [P, F, Derivation.leibniz, derivative_X, smul_eq_mul, mul_one]
    linear_combination (2 - 16 * X + 32 * X ^ 2 - 16 * X ^ 3) * t1 - e1 + (4 - 8 * X + 8 * X ^ 2) * h2
  have := congrArg (coeff (m + 3)) key
  simp [P, F, ← map_ofNat C, coeff_derivative, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination (1 / 4 : ℚ) * this
