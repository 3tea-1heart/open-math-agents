import OMAReductions.R_oeis_a344146_R1_H2_R2

/-!
Refine H2 at n = 10000.
-/

namespace OMA.R_oeis_a344146_R1_H2_R2_H2_R1

open Polynomial Finset

def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 10000 → n % 2 = 1 →
    (¬ ∃ a b : ℕ, n = 6 * (3 ^ a * 7 ^ b)) →
    (¬ ∃ a b c : ℕ, n = 8 * (3 ^ a * 5 ^ b * 17 ^ c)) →
    (¬ ∃ a b : ℕ, n = 9 * (7 ^ a * 73 ^ b)) →
    (¬ ∃ a b c : ℕ, n = 10 * (3 ^ a * 11 ^ b * 31 ^ c)) →
    (¬ ∃ a b : ℕ, n = 11 * (23 ^ a * 89 ^ b)) →
    (¬ ∃ a b c d : ℕ, n = 12 * (3 ^ a * 5 ^ b * 7 ^ c * 13 ^ d)) →
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
      let S := Ico ((n+1)/2) n
      let d := fun t : Finset ℕ => (∑ i ∈ t, 2^i : ℕ) + (S \ t).card
      ∃ u : ℕ → ZMod 2, (∀ k : ℕ, u (n+k) + u (a+k) + u (b+k) + u (c+k) + u k = 0) ∧
        (∑ s ∈ S.powerset, ∑ t ∈ S.powerset, u (d s + d t * 2)) ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → n % 2 = 1 →
    (¬ ∃ a b : ℕ, n = 6 * (3 ^ a * 7 ^ b)) →
    (¬ ∃ a b c : ℕ, n = 8 * (3 ^ a * 5 ^ b * 17 ^ c)) →
    (¬ ∃ a b : ℕ, n = 9 * (7 ^ a * 73 ^ b)) →
    (¬ ∃ a b c : ℕ, n = 10 * (3 ^ a * 11 ^ b * 31 ^ c)) →
    (¬ ∃ a b : ℕ, n = 11 * (23 ^ a * 89 ^ b)) →
    (¬ ∃ a b c d : ℕ, n = 12 * (3 ^ a * 5 ^ b * 7 ^ c * 13 ^ d)) →
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
      let S := Ico ((n+1)/2) n
      let d := fun t : Finset ℕ => (∑ i ∈ t, 2^i : ℕ) + (S \ t).card
      ∃ u : ℕ → ZMod 2, (∀ k : ℕ, u (n+k) + u (a+k) + u (b+k) + u (c+k) + u k = 0) ∧
        (∑ s ∈ S.powerset, ∑ t ∈ S.powerset, u (d s + d t * 2)) ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a344146_R1_H2_R2.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 10000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a344146_R1_H2_R2_H2_R1
