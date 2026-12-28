import OMAReductions.R_oeis_a255999_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a255999_R1_H2_R1

open OMA.S_oeis_a255999

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → (a 0 = 1 ∧ a 1 = 2 ∧ a 3 = 3 ∧ a 5 = 4 ∧ a 7 = 5 ∧
      ∀ n : ℕ, ¬ IsSeed n → IsLeast {b : ℕ | Eligible a n b} (a n)) →
    ∀ p : ℕ, p.Prime → 5 < p → (∀ n : ℕ, a n ≠ p) →
      ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
        ∀ j : ℕ, (j < n ∨ IsSeed j) → Adjacent (position j) (position n) → p ∣ a j

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → (a 0 = 1 ∧ a 1 = 2 ∧ a 3 = 3 ∧ a 5 = 4 ∧ a 7 = 5 ∧
      ∀ n : ℕ, ¬ IsSeed n → IsLeast {b : ℕ | Eligible a n b} (a n)) →
    ∀ p : ℕ, p.Prime → 5 < p → (∀ n : ℕ, a n ≠ p) →
      ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
        ∀ j : ℕ, (j < n ∨ IsSeed j) → Adjacent (position j) (position n) → p ∣ a j

theorem main : H1 → H2 → OMA.R_oeis_a255999_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a255999_R1_H2_R1
