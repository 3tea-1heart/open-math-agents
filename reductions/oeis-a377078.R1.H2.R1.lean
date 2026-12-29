import OMAReductions.R_oeis_a377078_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a377078_R1_H2_R1

open OMA.S_oeis_a377078

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsLexEarliest a → ∀ p : ℕ, p.Prime → (∀ N : ℕ, ∃ n > N, p ∣ a n) →
    ∀ N : ℕ, ∃ n > N, p ∣ a (n - 2) % a (n - 1) ∧ a (n - 1) % p ≠ 1

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsLexEarliest a → ∀ p : ℕ, p.Prime → (∀ N : ℕ, ∃ n > N, p ∣ a n) →
    ∀ N : ℕ, ∃ n > N, p ∣ a (n - 2) % a (n - 1) ∧ a (n - 1) % p ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a377078_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a377078_R1_H2_R1
