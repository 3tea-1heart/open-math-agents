import OMAStatements.S_arxiv_2606_04014

-- Reduction arxiv-2606.04014.R2 of Bounds on the F-Pure Threshold of Isolated Hypersurface Singularities
-- Credit: @adavidzh

namespace OMA.R_arxiv_2606_04014_R2
open OMA.S_arxiv_2606_04014

/-- Even residues. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime →
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (n : ℕ), 2 ≤ n →
        ∀ f : Series K n, f ∈ (variablePowerIdeal 1 : Ideal (Series K n)) ^ 2 →
          Module.Finite K (MilnorAlgebra f) →
          let μ := Module.finrank K (MilnorAlgebra f)
          let t : ℝ := min 1 ((n : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / (n : ℝ))))
          t - ((n : ℝ) - 1 - t) / (p : ℝ) ≤ fPureThreshold p f

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime →
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (n : ℕ), 2 ≤ n →
        ∀ f : Series K n, f ∈ (variablePowerIdeal 1 : Ideal (Series K n)) ^ 2 →
          Module.Finite K (MilnorAlgebra f) →
          let μ := Module.finrank K (MilnorAlgebra f)
          let t : ℝ := min 1 ((n : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / (n : ℝ))))
          t - ((n : ℝ) - 1 - t) / (p : ℝ) ≤ fPureThreshold p f

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2606_04014.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_arxiv_2606_04014_R2
