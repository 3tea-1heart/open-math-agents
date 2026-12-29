import OMAReductions.R_oeis_a273003_R2_H1_R1

/-!
Refine H2 at n = 1310.
-/

namespace OMA.R_oeis_a273003_R2_H1_R1_H2_R1

open OMA.S_oeis_a273003

def H1 : Prop :=
  ∀ n : ℕ, 655 < n → n ≤ 1310 → Even n → ¬ IsDescendingDigits (Nat.fib n)

def H2 : Prop :=
  ∀ n : ℕ, 1310 < n → Even n → ¬ IsDescendingDigits (Nat.fib n)

theorem main : H1 → H2 → OMA.R_oeis_a273003_R2_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1310
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a273003_R2_H1_R1_H2_R1
