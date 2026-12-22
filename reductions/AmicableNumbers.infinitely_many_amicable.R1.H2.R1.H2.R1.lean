import OMAReductions.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1

namespace OMA.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1_H2_R1

open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ N : ℕ, 1000000 < N → N ≤ 9363584 →
    ∃ a b : ℕ, N ≤ a ∧ a ≠ b ∧ σ 1 a = a + b ∧ σ 1 b = a + b

def H2 : Prop :=
  ∀ N : ℕ, 9363584 < N →
    ∃ a b : ℕ, N ≤ a ∧ a ≠ b ∧ σ 1 a = a + b ∧ σ 1 b = a + b

theorem main :
    H1 → H2 → OMA.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1.H2 := by
  intro h1 h2 N hN
  by_cases hle : N ≤ 9363584
  · exact h1 N hN hle
  · exact h2 N (by omega)

end OMA.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1_H2_R1
