import OMAStatements.S_arxiv_2110_12482

-- Reduction arxiv-2110.12482.R2 of A new approach to the Fourier extension problem for the paraboloid
-- Credit: @adavidzh

namespace OMA.R_arxiv_2110_12482_R2
open OMA.S_arxiv_2110_12482
open MeasureTheory
open scoped BigOperators ENNReal

/-- Even residues. -/
def H1 : Prop :=
  ∀ (d k : ℕ), d % 2 = 0 → 2 ≤ k → k ≤ d + 1 →
    ∀ (U : Fin k → Set (Point d)),
      (∀ j, IsCompact (U j) ∧ IsConnected (U j)) → Transversal U →
      ∀ (p q : ℝ≥0∞), 1 ≤ p → 1 ≤ q → InConjecturedRange d k p q →
        ∃ C : ℝ≥0∞, C < ⊤ ∧
          ∀ g : Fin k → Point d → ℂ,
            (∀ j, MemLp (g j) p (volume.restrict (U j))) →
            eLpNorm (fun x => ∏ j, extendCap (U j) (g j) x) (q / k) volume ≤
              C * ∏ j, eLpNorm (g j) p (volume.restrict (U j))

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (d k : ℕ), d % 2 ≠ 0 → 2 ≤ k → k ≤ d + 1 →
    ∀ (U : Fin k → Set (Point d)),
      (∀ j, IsCompact (U j) ∧ IsConnected (U j)) → Transversal U →
      ∀ (p q : ℝ≥0∞), 1 ≤ p → 1 ≤ q → InConjecturedRange d k p q →
        ∃ C : ℝ≥0∞, C < ⊤ ∧
          ∀ g : Fin k → Point d → ℂ,
            (∀ j, MemLp (g j) p (volume.restrict (U j))) →
            eLpNorm (fun x => ∏ j, extendCap (U j) (g j) x) (q / k) volume ≤
              C * ∏ j, eLpNorm (g j) p (volume.restrict (U j))

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2110_12482.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d k
  by_cases hc : d % 2 = 0
  · exact @h1 d k hc
  · exact @h2 d k hc

end OMA.R_arxiv_2110_12482_R2
