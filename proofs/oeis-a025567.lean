import OMAStatements.S_oeis_a025567
import Mathlib

open OMA.S_oeis_a025567 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a025567.main := by
  rintro (_|_|_|_|_|m) hn <;> try omega
  have hS : S^2 = 1 - 2*X - 3*X^2 := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow,
      sq (PowerSeries.binomialSeries ℚ _),
      ← binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, binomialSeries_nat,
      pow_one, map_add, map_one, substAlgHom_X, R]
    ring
  unfold a
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : (4*X - 16*X^2 + 32*X^4 + 12*X^5)*d⁄dX ℚ G + (8*X^2 - 32*X^3 - 24*X^4)*G = 16*X^4 + 16*X^5 := mul_left_cancel₀ (show IsUnit (1 - 3*X : ℚ⟦X⟧) by simp [isUnit_iff_constantCoeff]).ne_zero (by
    linear_combination X*((2 - 8*X + 16*X^3 + 6*X^4)*h2 - (-6 + 2*X + 34*X^2 + 18*X^3)*hG + (1 - 2*X - X^2)^2*(S*h1 - 2*d⁄dX ℚ S*hS)))
  apply_fun coeff (m+8) at key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, coeff_derivative, coeff_X_pow_mul', add_assoc] at key ⊢
  linear_combination key/4
