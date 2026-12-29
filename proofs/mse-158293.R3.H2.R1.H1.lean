import OMAReductions.R_mse_158293_R3_H2_R1

-- Problem: mse-158293.R3.H2.R1.H1
-- Credit: @parton69
-- Uses: @czm111111's error_values in PR #386544, @science-prince's R3.
-- Source: https://math.stackexchange.com/questions/158293

open OMA.S_mse_158293

namespace DyadicError158

-- Credit: @perturbedmuffin
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a79793616d9956e7110d55d178cc8b97eedc1781/reductions/mse-158293.R1.lean (via LTS Wiki)
lemma shift_four (x t : ℕ) : f (x + 4 * t) = f x + 6 * t := by
  unfold f
  split_ifs <;> omega

lemma iterate_dyadic_shift (k x t : ℕ) :
    f^[k] (x + 2 ^ (k + 1) * t) = f^[k] x + 2 * 3 ^ k * t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [show 2 ^ (k + 1 + 1) * t = 2 ^ (k + 1) * (2 * t) by rw [pow_succ]; ring]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rw [show 2 * 3 ^ k * (2 * t) = 4 * (3 ^ k * t) by ring, shift_four, pow_succ 3 k]
    ring

end DyadicError158

/- The shift at time m is twice an odd number, hence swaps residues
   0 and 2 modulo four. On both remaining residues the error is zero. -/
theorem OMA.solution : OMA.R_mse_158293_R3_H2_R1.H1 := by
  simp only [OMA.R_mse_158293_R3_H2_R1.H1]
  intro m _ r _
  have shift := DyadicError158.iterate_dyadic_shift m r 1
  rw [mul_one, mul_one] at shift
  have hodd : Odd (3 ^ m : ℕ) := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow
  obtain ⟨k, hk⟩ := hodd
  rw [Nat.add_comm (2 ^ (m+1)) r, shift,
      OMA.R_mse_158293_R3_H2_R1.error_values,
      OMA.R_mse_158293_R3_H2_R1.error_values]
  generalize f^[m] r = y
  rcases (show y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 by omega) with h | h | h | h
  · norm_num [show (y + 2 * 3^m) % 4 = 2 by omega, h]
  · norm_num [show (y + 2 * 3^m) % 4 = 3 by omega, h]
  · norm_num [show (y + 2 * 3^m) % 4 = 0 by omega, h]
  · norm_num [show (y + 2 * 3^m) % 4 = 1 by omega, h]
