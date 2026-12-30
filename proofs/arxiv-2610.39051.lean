import OMAStatements.S_arxiv_2610_39051
import Mathlib

open PowerSeries OMA.S_arxiv_2610_39051

-- Keep the five coefficients needed for the next step, newest first.
private def go : ℕ → ℚ × ℚ × ℚ × ℚ × ℚ
  | 0 => (1, 0, 0, 0, 0)
  | n + 1 =>
    let (a,b,c,d,e) := go n
    (5/71*a - 1/497*b + 1/34293*c - 1/4663848*d + 1/1562389080*e, a,b,c,d)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem neg : (go 38).1 < 0 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_39051.main) := by
  intro h
  have q : qPade 66 5 = 1 + C (-5/71 : ℚ)*X + C (1/497 : ℚ)*X^2 +
      C (-1/34293 : ℚ)*X^3 + C (1/4663848 : ℚ)*X^4 + C (-1/1562389080 : ℚ)*X^5 := by
    norm_num [qPade, Finset.sum_range_succ, Nat.factorial]
  have hu : IsUnit (qPade 66 5) := by
    rw [isUnit_iff_constantCoeff, q]
    simp
  obtain ⟨u, hu⟩ := hu
  let c : ℚ⟦X⟧ := ↑(u⁻¹)
  have hc : qPade 66 5 * c = 1 := by rw [← hu]; exact u.mul_inv
  have hp := h 66 5 ⟨2, rfl⟩ c hc 38
  rw [q] at hc
  simp only [add_mul, pow_succ, pow_zero, one_mul, mul_assoc] at hc
  have state (n : ℕ) : go n =
      (coeff n c, coeff n (X*c), coeff n (X*(X*c)), coeff n (X*(X*(X*c))),
       coeff n (X*(X*(X*(X*c)))) ) := by
    induction n with
    | zero =>
      have e := congrArg constantCoeff hc
      simp at e
      simp [go, e]
    | succ n ih =>
      rw [go, ih]
      have e := congrArg (coeff (n+1)) hc
      simp only [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_one, Nat.add_one_ne_zero,
        ↓reduceIte] at e
      simp only [coeff_succ_X_mul, Prod.mk.injEq, and_true]
      linear_combination -e
  have hn := neg
  rw [state] at hn
  exact (not_lt_of_ge hp.le) hn
