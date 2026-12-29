import OMAStatements.S_arxiv_2210_05851

-- Reduction arxiv-2210.05851.R2 of A dichotomy for Hörmander-type oscillatory integral operators
-- Credit: @adavidzh

namespace OMA.R_arxiv_2210_05851_R2
open OMA.S_arxiv_2210_05851
open MeasureTheory Set
open scoped ContDiff

/-- Even residues. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 1 ≤ m → ∀ (φ a : Domain m → ℝ),
      ContDiffOn ℝ ∞ φ (unitDomain m) →
      ContDiff ℝ ∞ a → tsupport a ⊆ unitDomain m →
      (∀ p ∈ unitDomain m, normal φ p ≠ 0) →
      (∀ p ∈ tsupport a, (along (normal φ) (frequencyHessian φ) p).det ≠ 0) →
      (∀ p ∈ unitDomain m, ∃ c : ℝ,
        along (normal φ) (along (normal φ) (frequencyHessian φ)) p =
          c • along (normal φ) (frequencyHessian φ) p) →
      ∀ q : ℝ, 2 * ((m : ℝ) + 1) / (m : ℝ) < q →
        ∃ C : ℝ, 0 < C ∧
          ∀ (N : ℝ), 1 ≤ N → ∀ f : Space m → ℂ, MemLp f ⊤ volume →
            eLpNorm (oscillatory φ a N f) (ENNReal.ofReal q) volume ≤
              ENNReal.ofReal (C * Real.rpow N (-((m : ℝ) + 1) / q)) *
                eLpNorm f ⊤ volume

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 1 ≤ m → ∀ (φ a : Domain m → ℝ),
      ContDiffOn ℝ ∞ φ (unitDomain m) →
      ContDiff ℝ ∞ a → tsupport a ⊆ unitDomain m →
      (∀ p ∈ unitDomain m, normal φ p ≠ 0) →
      (∀ p ∈ tsupport a, (along (normal φ) (frequencyHessian φ) p).det ≠ 0) →
      (∀ p ∈ unitDomain m, ∃ c : ℝ,
        along (normal φ) (along (normal φ) (frequencyHessian φ)) p =
          c • along (normal φ) (frequencyHessian φ) p) →
      ∀ q : ℝ, 2 * ((m : ℝ) + 1) / (m : ℝ) < q →
        ∃ C : ℝ, 0 < C ∧
          ∀ (N : ℝ), 1 ≤ N → ∀ f : Space m → ℂ, MemLp f ⊤ volume →
            eLpNorm (oscillatory φ a N f) (ENNReal.ofReal q) volume ≤
              ENNReal.ofReal (C * Real.rpow N (-((m : ℝ) + 1) / q)) *
                eLpNorm f ⊤ volume

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2210_05851.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_arxiv_2210_05851_R2
