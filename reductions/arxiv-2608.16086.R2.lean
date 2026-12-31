import OMAStatements.S_arxiv_2608_16086

-- Reduction arxiv-2608.16086.R2 of Quot scheme of points on torus knot singularities
-- Credit: @adavidzh

namespace OMA.R_arxiv_2608_16086_R2
open OMA.S_arxiv_2608_16086

/-- Even residues. -/
def H1 : Prop :=
  ∀ (a b : ℕ), a % 2 = 0 → 0 < a → a < b → Nat.Coprime a b →
      ∀ r : ℕ, r ≤ (a - 1) * (b - 1) / 2 →
        ∃ j : ℕ → ℕ,
          (∀ v < a, 0 < j v) ∧
          (∑ v ∈ Finset.range a, j v) = a + b ∧
          (∀ i, 0 ≤ characterExponent a b j i) ∧
          ∀ k, sumCoeff a b r k = productCoeff a b j k

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (a b : ℕ), a % 2 ≠ 0 → 0 < a → a < b → Nat.Coprime a b →
      ∀ r : ℕ, r ≤ (a - 1) * (b - 1) / 2 →
        ∃ j : ℕ → ℕ,
          (∀ v < a, 0 < j v) ∧
          (∑ v ∈ Finset.range a, j v) = a + b ∧
          (∀ i, 0 ≤ characterExponent a b j i) ∧
          ∀ k, sumCoeff a b r k = productCoeff a b j k

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2608_16086.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a b
  by_cases hc : a % 2 = 0
  · exact @h1 a b hc
  · exact @h2 a b hc

end OMA.R_arxiv_2608_16086_R2
