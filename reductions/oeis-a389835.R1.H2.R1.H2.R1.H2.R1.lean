import OMAReductions.R_oeis_a389835_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 6000600.
-/

namespace OMA.R_oeis_a389835_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a389835

def H1 : Prop :=
  ∀ k : ℕ, 3000300 < k → k ≤ 6000600 → 40 * wt (Nat.fib k) ≤ 21 * (Nat.fib k).size

def H2 : Prop :=
  ∀ k : ℕ, 6000600 < k → 40 * wt (Nat.fib k) ≤ 21 * (Nat.fib k).size

theorem main : H1 → H2 → OMA.R_oeis_a389835_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 6000600
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a389835_R1_H2_R1_H2_R1_H2_R1
