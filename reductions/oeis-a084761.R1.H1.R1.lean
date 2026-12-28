import OMAReductions.R_oeis_a084761_R1

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a084761_R1_H1_R1

open OMA.S_oeis_a084761

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsA084761 a → ∀ r : ℕ, 0 < r →
    ∃ N : ℕ, 3 ≤ N ∧ ∃ s : Finset ℕ, r ≤ s.card ∧
      ∀ n ∈ s, 3 ≤ n ∧
        ((n < N ∧ 1 ≤ gapRatio a n ∧ gapRatio a n < r) ∨
          (N ≤ n ∧ (a (n - 1) + r * (a (n - 1) - a (n - 2))).Prime))

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsA084761 a → ∀ r : ℕ, 0 < r →
    ∃ N : ℕ, 3 ≤ N ∧ ∃ s : Finset ℕ, r ≤ s.card ∧
      ∀ n ∈ s, 3 ≤ n ∧
        ((n < N ∧ 1 ≤ gapRatio a n ∧ gapRatio a n < r) ∨
          (N ≤ n ∧ (a (n - 1) + r * (a (n - 1) - a (n - 2))).Prime))

theorem main : H1 → H2 → OMA.R_oeis_a084761_R1.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a084761_R1_H1_R1
