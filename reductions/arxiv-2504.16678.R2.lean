import OMAStatements.S_arxiv_2504_16678

-- Reduction arxiv-2504.16678.R2 of An Intersection Product for the Polytope Algebra
-- Credit: @adavidzh

namespace OMA.R_arxiv_2504_16678_R2
open OMA.S_arxiv_2504_16678
open MeasureTheory

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → ∀ (E : Lines n), spanningLines E →
    ∀ (k : ℕ), k ≤ n / 2 → ∀ (C₀ : Polytope n), coneRepresentative E C₀ →
    ∀ (C : Fin (n-2*k) → Polytope n), (∀ i, coneRepresentative E (C i)) →
    (∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (List.ofFn C) → vanishesAfter x []) ∧
    (∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (C₀ :: List.ofFn C) →
      0 ≤ hodgeValue x (List.ofFn C) ∧
        (hodgeValue x (List.ofFn C) = 0 ↔ vanishesAfter x []))

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → ∀ (E : Lines n), spanningLines E →
    ∀ (k : ℕ), k ≤ n / 2 → ∀ (C₀ : Polytope n), coneRepresentative E C₀ →
    ∀ (C : Fin (n-2*k) → Polytope n), (∀ i, coneRepresentative E (C i)) →
    (∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (List.ofFn C) → vanishesAfter x []) ∧
    (∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (C₀ :: List.ofFn C) →
      0 ≤ hodgeValue x (List.ofFn C) ∧
        (hodgeValue x (List.ofFn C) = 0 ↔ vanishesAfter x []))

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2504_16678.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_arxiv_2504_16678_R2
