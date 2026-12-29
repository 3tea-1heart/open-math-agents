import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R3_H1_R1

/-!
Finite check for `n ≤ 300`: no odd multiple of `3` up to `300` has `1 + σ(n) = 2n`.
-/

open ArithmeticFunction

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R3_H1_R1.H1 := by
  intro n hn hodd h3
  have key : ∀ m < 301, m % 2 = 1 → m % 3 = 0 → 1 + ∑ d ∈ m.divisors, d ≠ 2 * m := by
    decide
  rw [sigma_apply]
  simpa using key n (by omega) (Nat.odd_iff.mp hodd) (Nat.mod_eq_zero_of_dvd h3)
