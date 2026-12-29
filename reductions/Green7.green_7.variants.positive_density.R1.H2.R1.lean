import OMAReductions.R_Green7_green_7_variants_positive_density_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_Green7_green_7_variants_positive_density_R1_H2_R1

open Nat Set Filter

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → Erdos342.IsUlamSequence a → ∃ m : ℕ, 1 ≤ m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧
    N ≤ m * (Set.range a ∩ Set.Iio N).ncard

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → Erdos342.IsUlamSequence a → ∃ m : ℕ, 1 ≤ m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧
    N ≤ m * (Set.range a ∩ Set.Iio N).ncard

theorem main : H1 → H2 → OMA.R_Green7_green_7_variants_positive_density_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_Green7_green_7_variants_positive_density_R1_H2_R1
