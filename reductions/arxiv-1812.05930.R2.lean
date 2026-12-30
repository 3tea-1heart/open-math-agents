import OMAStatements.S_arxiv_1812_05930

-- Reduction arxiv-1812.05930.R2 of Linear programming based approximation for unweighted induced matchings --- breaking the $Δ$ barrier
-- Credit: @adavidzh

namespace OMA.R_arxiv_1812_05930_R2
open OMA.S_arxiv_1812_05930

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℝ), C ≤ 1 ∧ ∃ (algorithm : List Bool → List Bool), 0 ≤ C ∧
      Nonempty (Turing.TM2ComputableInPolyTime id id algorithm) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        let factor := (5 / 8 : ℝ) * degreeBound G + C
        (∀ x : Sym2 (Fin n) → ℝ, feasible G x →
          ∃ M, inducedMatching G M ∧ (∑ e ∈ edges G, x e) ≤ factor * M.card) ∧
        (∃ M, inducedMatching G M ∧ algorithm (graphBits G) = matchingBits M ∧
          ∀ N, inducedMatching G N → (N.card : ℝ) ≤ factor * M.card)

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℝ), ¬ C ≤ 1 ∧ ∃ (algorithm : List Bool → List Bool), 0 ≤ C ∧
      Nonempty (Turing.TM2ComputableInPolyTime id id algorithm) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        let factor := (5 / 8 : ℝ) * degreeBound G + C
        (∀ x : Sym2 (Fin n) → ℝ, feasible G x →
          ∃ M, inducedMatching G M ∧ (∑ e ∈ edges G, x e) ≤ factor * M.card) ∧
        (∃ M, inducedMatching G M ∧ algorithm (graphBits G) = matchingBits M ∧
          ∀ N, inducedMatching G N → (N.card : ℝ) ≤ factor * M.card)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_1812_05930.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_arxiv_1812_05930_R2
