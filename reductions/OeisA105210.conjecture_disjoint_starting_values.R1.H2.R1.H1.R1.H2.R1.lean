import OMAReductions.R_OeisA105210_conjecture_disjoint_starting_values_R1_H2_R1_H1_R1

/-!
Refine H2 at j = 600.
-/

namespace OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1_H2_R1_H1_R1_H2_R1

open OeisA105210 Finset

def H1 : Prop :=
  ∀ j k : ℕ, 300 < j → j ≤ 600 → j ∈ ({1,393,412,668,932} : Set ℕ) → k ∈ ({1,393,412,668,932} : Set ℕ) →
    j ≠ k → ∃ B : ℕ, ∀ p : ℕ, p.Prime → 3 < p → 100000000 < 2*p →
      2*p ∈ sequenceSet j → 2*p ∈ sequenceSet k → p ≤ B

def H2 : Prop :=
  ∀ j k : ℕ, 600 < j → j ∈ ({1,393,412,668,932} : Set ℕ) → k ∈ ({1,393,412,668,932} : Set ℕ) →
    j ≠ k → ∃ B : ℕ, ∀ p : ℕ, p.Prime → 3 < p → 100000000 < 2*p →
      2*p ∈ sequenceSet j → 2*p ∈ sequenceSet k → p ≤ B

theorem main : H1 → H2 → OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 j k hlo
  by_cases h : j ≤ 600
  · exact h1 j k hlo h
  · exact h2 j k (Nat.lt_of_not_ge h)

end OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1_H2_R1_H1_R1_H2_R1
