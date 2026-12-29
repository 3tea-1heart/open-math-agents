import OMAReductions.R_oeis_a368133_R1_H1_R1

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a368133_R1_H1_R1_H1_R1

open OMA.S_oeis_a368133

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → FollowsRule a → ∀ p i : ℕ, p.Prime → p ∣ a i →
    (∀ j < i, ¬ p ∣ a j) → a i ≠ p →
    ∃ n e : ℕ, p ∣ a (n+1) ∧ ¬ p ∣ a (n+2) ∧ Nat.gcd (a (n+1)) (a (n+3)) = p^e

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → FollowsRule a → ∀ p i : ℕ, p.Prime → p ∣ a i →
    (∀ j < i, ¬ p ∣ a j) → a i ≠ p →
    ∃ n e : ℕ, p ∣ a (n+1) ∧ ¬ p ∣ a (n+2) ∧ Nat.gcd (a (n+1)) (a (n+3)) = p^e

theorem main : H1 → H2 → OMA.R_oeis_a368133_R1_H1_R1.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a368133_R1_H1_R1_H1_R1
