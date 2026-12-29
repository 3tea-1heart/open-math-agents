import OMAReductions.R_oeis_a341684_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a341684_R1_H2_R1

open OMA.S_oeis_a341684

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 300 → ∀ (s : Fin k → ℕ), 0 < k → (∀ j, s j < 2) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      1 / (2 : ℝ) ^ k - ε ≤ (occurrences k s n : ℝ) / (n : ℝ)

def H2 : Prop :=
  ∀ (k : ℕ), 300 < k → ∀ (s : Fin k → ℕ), 0 < k → (∀ j, s j < 2) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      1 / (2 : ℝ) ^ k - ε ≤ (occurrences k s n : ℝ) / (n : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a341684_R1.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a341684_R1_H2_R1
