import OMAStatements.S_wp_danzer_set

-- Reduction wp-danzer-set.R2 of Danzer set
-- Credit: @adavidzh

namespace OMA.R_wp_danzer_set_R2
open OMA.S_wp_danzer_set
open MeasureTheory

/-- Even residues. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → 2 ≤ d → ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → IsCompact K → volume K = 1 →
        (S ∩ K).Nonempty) ∧
      ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
        (S ∩ Metric.ball 0 r).Finite ∧ ((S ∩ Metric.ball 0 r).ncard : ℝ) ≤ C * r ^ d

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → 2 ≤ d → ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → IsCompact K → volume K = 1 →
        (S ∩ K).Nonempty) ∧
      ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
        (S ∩ Metric.ball 0 r).Finite ∧ ((S ∩ Metric.ball 0 r).ncard : ℝ) ≤ C * r ^ d

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_danzer_set.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_wp_danzer_set_R2
