import OMAStatements.S_oeis_a081207
import Mathlib
open PowerSeries OMA.S_oeis_a081207

noncomputable abbrev D := d⁄dX ℚ

theorem OMA.solution : type_of% @OMA.S_oeis_a081207.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := ((1 + X) * S) * (1 - 2*X - X^2 - 2*X^3 + X^4)⁻¹
  have product : A*S = 1+X := by
    change (1+X)*S*R⁻¹*S = _
    rw [mul_right_comm, mul_assoc (1+X), ← sq, s, mul_assoc, PowerSeries.mul_inv_cancel, mul_one]
    simp [R]
  -- Use the first-order equations for A and S, then eliminate the coefficient of S.
  have first : 2*R*D A + D R*A = 2*S := by
    have e := congrArg D product
    rw [← s]
    simp at e ⊢
    linear_combination 2*S*e
  have d : D 2 = 0 := D.map_natCast 2
  have second : 2*X * D S - 2*S + 2*(1 - 2*X + 2*X^2 - X^3)*A = 0 := by
    apply mul_right_cancel₀ (show S ≠ 0 from fun h => by
      have := congrArg constantCoeff s
      simp [h,R] at this)
    have e := congrArg D s
    simp [R,d] at e
    rw [add_mul, mul_assoc _ A, product]
    unfold R at s
    linear_combination X * e - 2*s
  simp [R,d] at first
  have u1 := congrArg (coeff (k+3)) first
  have u2 := congrArg (coeff (k+3)) second
  rcases k with _|k <;>
    simp [sq, sub_mul, add_mul, mul_assoc, ← map_ofNat C, coeff_succ_X_mul,
      coeff_X_pow_mul', coeff_derivative] at u1 u2 ⊢ <;>
    first | linear_combination u1 + u2 / 2 | linear_combination ((k+3 : ℚ) * u1 + u2) / 2
