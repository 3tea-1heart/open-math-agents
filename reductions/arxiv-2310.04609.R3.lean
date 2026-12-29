import OMAStatements.S_arxiv_2310_04609

-- Reduction arxiv-2310.04609.R3 of Kawasaki dynamics beyond the uniqueness threshold
-- Credit: @adavidzh

namespace OMA.R_arxiv_2310_04609_R3
open OMA.S_arxiv_2310_04609
open Filter
open scoped BigOperators Topology Classical

/-- Even residues. -/
def H1 : Prop :=
  ∀ (d : ℕ) (β : ℝ), d % 2 = 0 → 3 ≤ d → 0 ≤ β → β < reconstructionThreshold d →
      ∃ (C : ℝ) (q : ℕ), 0 < C ∧
        Tendsto (fun n : ℕ => mixedFraction n d β
          ⌈C * (n : ℝ) * Real.log (n : ℝ) ^ q⌉₊) atTop (𝓝 1)

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (d : ℕ) (β : ℝ), d % 2 ≠ 0 → 3 ≤ d → 0 ≤ β → β < reconstructionThreshold d →
      ∃ (C : ℝ) (q : ℕ), 0 < C ∧
        Tendsto (fun n : ℕ => mixedFraction n d β
          ⌈C * (n : ℝ) * Real.log (n : ℝ) ^ q⌉₊) atTop (𝓝 1)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2310_04609.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d β
  by_cases hc : d % 2 = 0
  · exact @h1 d β hc
  · exact @h2 d β hc

end OMA.R_arxiv_2310_04609_R3
