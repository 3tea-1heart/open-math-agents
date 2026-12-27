import OMAReductions.R_oeis_a087677_R2_H2_R1

/-!
Split H2 at n = 307.
-/

namespace OMA.R_oeis_a087677_R2_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 307 → n % 3 = 2 →
    ∃ B : ℕ, ∀ (r : ℕ) (X : ℕ → ℤ) (k : ℕ → ℕ), X 0 = (n : ℤ) - 5 →
      (∀ i < r, 0 < k i ∧ 3 ^ k i * (X (i+1) + 1) = -((n : ℤ) ^ k i * X i)) →
      ¬ (3 : ℤ)^B ∣ X r

def H2 : Prop :=
  ∀ n : ℕ, 307 < n → n % 3 = 2 →
    ∃ B : ℕ, ∀ (r : ℕ) (X : ℕ → ℤ) (k : ℕ → ℕ), X 0 = (n : ℤ) - 5 →
      (∀ i < r, 0 < k i ∧ 3 ^ k i * (X (i+1) + 1) = -((n : ℤ) ^ k i * X i)) →
      ¬ (3 : ℤ)^B ∣ X r

theorem main : H1 → H2 → OMA.R_oeis_a087677_R2_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 307
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a087677_R2_H2_R1_H2_R1
