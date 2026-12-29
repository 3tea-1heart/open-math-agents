import FormalConjectures.GreensOpenProblems.«58»

-- Reduction Green58.green_58.R4 of Ben Green's Open Problem 58
-- Credit: @adavidzh

namespace OMA.R_Green58_green_58_R4

open scoped Pointwise

/-- Even N branch. -/
def H1 : Prop :=
  ∀ᶠ (N : ℕ) in Filter.atTop, N % 2 = 0 →
    ∀ᵉ (A ⊆ Finset.Icc 1 N) (B ⊆ Finset.Icc 1 N),
      (N : ℝ) ^ (0.49 : ℝ) ≤ (A.card : ℝ) →
      (N : ℝ) ^ (0.49 : ℝ) ≤ (B.card : ℝ) →
      ∃ m ∈ (A + B), m.Composite

/-- Odd N branch. -/
def H2 : Prop :=
  ∀ᶠ (N : ℕ) in Filter.atTop, N % 2 ≠ 0 →
    ∀ᵉ (A ⊆ Finset.Icc 1 N) (B ⊆ Finset.Icc 1 N),
      (N : ℝ) ^ (0.49 : ℝ) ≤ (A.card : ℝ) →
      (N : ℝ) ^ (0.49 : ℝ) ≤ (B.card : ℝ) →
      ∃ m ∈ (A + B), m.Composite

theorem main : H1 → H2 → type_of% @Green58.green_58 := by
  intro h1 h2
  filter_upwards [h1, h2] with N h1N h2N
  by_cases hc : N % 2 = 0
  · exact h1N hc
  · exact h2N hc

end OMA.R_Green58_green_58_R4
