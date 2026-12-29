import OMAStatements.S_arxiv_1804_03605

-- Reduction arxiv-1804.03605.R2 of Extremizability of Fourier restriction to the paraboloid
-- Credit: @adavidzh

namespace OMA.R_arxiv_1804_03605_R2
open OMA.S_arxiv_1804_03605
open MeasureTheory
open scoped ENNReal

/-- Even residues. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → 1 ≤ d → ∀ (p p' q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
      ENNReal.HolderConjugate p p' → (d : ℝ≥0∞) * q = ((d : ℝ≥0∞) + 2) * p' → p < q →
      ∃ E : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
          Lp ℂ q (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))),
        ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
          (fun z => E (f.toLp p volume) z) =ᵐ[volume] paraboloidExtension f

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → 1 ≤ d → ∀ (p p' q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
      ENNReal.HolderConjugate p p' → (d : ℝ≥0∞) * q = ((d : ℝ≥0∞) + 2) * p' → p < q →
      ∃ E : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
          Lp ℂ q (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))),
        ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
          (fun z => E (f.toLp p volume) z) =ᵐ[volume] paraboloidExtension f

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_1804_03605.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_arxiv_1804_03605_R2
