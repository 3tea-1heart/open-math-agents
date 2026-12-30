import OMAReductions.R_Green86_green_86_R2_H2_R1

/-!
Bisect H1 band (0, 300] at j = 150.
-/

namespace OMA.R_Green86_green_86_R2_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ 150 → ∃ n₀ : ℕ, ∀ A : Finset ℤ, n₀ ≤ #A →
    ∃ θ : ℝ, ∀ t : ℝ, Green86.numInInterval A θ t ^ j ≤ #A

def H2 : Prop :=
  ∀ j : ℕ, 150 < j → j ≤ 300 → ∃ n₀ : ℕ, ∀ A : Finset ℤ, n₀ ≤ #A →
    ∃ θ : ℝ, ∀ t : ℝ, Green86.numInInterval A θ t ^ j ≤ #A

theorem main : H1 → H2 → OMA.R_Green86_green_86_R2_H2_R1.H1 := by
  intro h1 h2 j hlo hhi
  by_cases h : j ≤ 150
  · exact h1 j hlo h
  · exact h2 j (Nat.lt_of_not_ge h) hhi

end OMA.R_Green86_green_86_R2_H2_R1_H1_R1
