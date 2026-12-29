import OMAReductions.R_oeis_a376337_R1_H2_R1_H1_R1_H3_R1_H1_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a376337_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

open OMA.S_oeis_a376337
open scoped BigOperators

def H1 : Prop :=
  ∀ p a : ℕ, 300 < p → p ≤ 600 → p.Prime → 59 ≤ p → 0 < a → a % 8 = 2 → p % 64 = 27 →
    21 ≤ (2 * p ^ a + 1).primeFactors.card →
    2 ^ 22 ∣ (p - 1) * p ^ (a - 1) + 2 →
    ¬ IsTerm (2 * p ^ a)

def H2 : Prop :=
  ∀ p a : ℕ, 600 < p → p.Prime → 59 ≤ p → 0 < a → a % 8 = 2 → p % 64 = 27 →
    21 ≤ (2 * p ^ a + 1).primeFactors.card →
    2 ^ 22 ∣ (p - 1) * p ^ (a - 1) + 2 →
    ¬ IsTerm (2 * p ^ a)

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 p a hlo
  by_cases h : p ≤ 600
  · exact h1 p a hlo h
  · exact h2 p a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a376337_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
