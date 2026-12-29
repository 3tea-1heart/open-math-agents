import OMAStatements.S_arxiv_1804_02776

-- Reduction arxiv-1804.02776.R2 of Aldous' Spectral Gap Conjecture for Normal Sets
-- Credit: @adavidzh

namespace OMA.R_arxiv_1804_02776_R2
open OMA.S_arxiv_1804_02776
open scoped BigOperators

/-- First half. -/
def H1 : Prop :=
  ∃ (k : ℕ), k % 2 = 0 ∧ ∃ (c : ℝ) (N : ℕ), 4 ≤ k ∧ 0 < c ∧ c < 1 ∧ k + 2 ≤ N ∧
      ∀ n : ℕ, N ≤ n →
        ∀ w : Permutation n → ℝ, (∀ σ, 0 ≤ w σ) → (∀ σ, w σ = w σ⁻¹) →
          c * min (tupleGap k w false) (tupleGap k w true) ≤ regularGap w

/-- Second half. -/
def H2 : Prop :=
  ∃ (k : ℕ), k % 2 ≠ 0 ∧ ∃ (c : ℝ) (N : ℕ), 4 ≤ k ∧ 0 < c ∧ c < 1 ∧ k + 2 ≤ N ∧
      ∀ n : ℕ, N ≤ n →
        ∀ w : Permutation n → ℝ, (∀ σ, 0 ≤ w σ) → (∀ σ, w σ = w σ⁻¹) →
          c * min (tupleGap k w false) (tupleGap k w true) ≤ regularGap w

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_1804_02776.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨k, _hc, hrest⟩
  exact ⟨k, hrest⟩

end OMA.R_arxiv_1804_02776_R2
