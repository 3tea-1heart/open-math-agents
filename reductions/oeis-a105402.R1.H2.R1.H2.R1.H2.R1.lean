import OMAReductions.R_oeis_a105402_R1_H2_R1_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a105402_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a105402 ArithmeticFunction Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → IsTerm k → Odd k → (∀ p, Even (k.factorization p)) →
    3 ≤ k.primeFactors.card → (∃ p ∈ k.primeFactors, ¬ 3 ∣ k.factorization p+1) → False

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → IsTerm k → Odd k → (∀ p, Even (k.factorization p)) →
    3 ≤ k.primeFactors.card → (∃ p ∈ k.primeFactors, ¬ 3 ∣ k.factorization p+1) → False

theorem main : H1 → H2 → OMA.R_oeis_a105402_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a105402_R1_H2_R1_H2_R1_H2_R1
