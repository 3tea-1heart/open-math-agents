import OMAReductions.R_Erdos28_erdos_28_R5

/-!
Split H1 by (1 : ℕ) ∈ A vs (1 : ℕ) ∉ A.
-/

namespace OMA.R_Erdos28_erdos_28_R5_H1_R1

open Filter Set AdditiveCombinatorics
open scoped Pointwise

def H1 : Prop :=
  ∀ (A : Set ℕ), (1 : ℕ) ∈ A → (A + A)ᶜ.Finite → ∀ M : ℕ, ∃ᶠ n : ℕ in atTop, M ≤ sumRep A n

def H2 : Prop :=
  ∀ (A : Set ℕ), (1 : ℕ) ∉ A → (A + A)ᶜ.Finite → ∀ M : ℕ, ∃ᶠ n : ℕ in atTop, M ≤ sumRep A n

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R5.H1 := by
  intro h1 h2 A
  by_cases h : (1 : ℕ) ∈ A
  · exact h1 A h
  · exact h2 A (h)

end OMA.R_Erdos28_erdos_28_R5_H1_R1
