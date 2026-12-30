import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3_H2_R1_H2_R1

/-!
Refine H2 at c = 600.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1

open CollatzConjecture

def H1 : Prop :=
  ∀ c B : ℕ, 300 < c → c ≤ 600 → 0 < c → ∃ X : ℕ, B < X ∧
    ∀ r : ℕ, (r = 1 ∨ r = 5) →
      ∀ S : Finset ℕ,
        (∀ m ∈ S, m < X ∧ m % 6 = r ∧
          ¬ ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
            ∃ T : Finset ℕ, (∀ n ∈ T, n < 2 ^ k ∧ ∃ t : ℕ, collatzStep^[t] n = m) ∧
              2 ^ k ≤ d * T.card) →
        32 * c * S.card ^ 5 < X ^ 3

def H2 : Prop :=
  ∀ c B : ℕ, 600 < c → 0 < c → ∃ X : ℕ, B < X ∧
    ∀ r : ℕ, (r = 1 ∨ r = 5) →
      ∀ S : Finset ℕ,
        (∀ m ∈ S, m < X ∧ m % 6 = r ∧
          ¬ ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
            ∃ T : Finset ℕ, (∀ n ∈ T, n < 2 ^ k ∧ ∃ t : ℕ, collatzStep^[t] n = m) ∧
              2 ^ k ≤ d * T.card) →
        32 * c * S.card ^ 5 < X ^ 3

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 c B hlo
  by_cases h : c ≤ 600
  · exact h1 c B hlo h
  · exact h2 c B (Nat.lt_of_not_ge h)

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1
