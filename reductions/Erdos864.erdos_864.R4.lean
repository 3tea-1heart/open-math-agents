import FormalConjectures.ErdosProblems.«864»

-- Reduction Erdos864.erdos_864.R4 of Erdős Problem 864
-- Credit: @adavidzh

namespace OMA.R_Erdos864_erdos_864_R4
open Erdos864
open Filter
open scoped Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 N,
      HasAtMostOneRepeatedSum A →
        (#A : ℝ) ≤ (1 + ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 N,
      HasAtMostOneRepeatedSum A →
        (#A : ℝ) ≤ (1 + ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ)

theorem main : H1 → H2 →
    type_of% @Erdos864.erdos_864 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_Erdos864_erdos_864_R4
