import OMAReductions.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H2_R1_H3_R1

/-!
Split H3 at k = 316.
-/

namespace OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H2_R1_H3_R1_H3_R1

open Mersenne
open MersennePlusH3

def H1 : Prop :=
  ∀ k : ℕ, 16 ≤ k → k ≤ 316 → (k % 6 = 0 ∨ k % 6 = 2 ∨ k % 6 = 3) →
    k % 9 ≠ 2 → k % 30 ≠ 18 → k % 105 ≠ 74 →
    ((4 : ℕ) ^ k + 3).Prime → ¬ (2 * (4 ^ k + 3) + 1).Prime →
    ((mersenne (4 ^ k + 3)).Prime ↔ Nat.GivesWagstaffPrime (4 ^ k + 3))

def H2 : Prop :=
  ∀ k : ℕ, 316 < k → (k % 6 = 0 ∨ k % 6 = 2 ∨ k % 6 = 3) →
    k % 9 ≠ 2 → k % 30 ≠ 18 → k % 105 ≠ 74 →
    ((4 : ℕ) ^ k + 3).Prime → ¬ (2 * (4 ^ k + 3) + 1).Prime →
    ((mersenne (4 ^ k + 3)).Prime ↔ Nat.GivesWagstaffPrime (4 ^ k + 3))

theorem main : H1 → H2 → OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 316
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H2_R1_H3_R1_H3_R1
