import OMAStatements.S_wp_danzer_set

-- Reduction wp-danzer-set.R1 of Danzer set
-- Credit: @adavidzh

namespace OMA.R_wp_danzer_set_R1

open MeasureTheory
open OMA.S_wp_danzer_set

/-- Even dimensions. -/
def H1 : Prop :=
  ∀ d : ℕ, Even d → 2 ≤ d → ∃ S : Set (EuclideanSpace ℝ (Fin d)),
    (∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → IsCompact K → volume K = 1 →
      (S ∩ K).Nonempty) ∧
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      (S ∩ Metric.ball 0 r).Finite ∧ ((S ∩ Metric.ball 0 r).ncard : ℝ) ≤ C * r ^ d

/-- Odd dimensions. -/
def H2 : Prop :=
  ∀ d : ℕ, Odd d → 2 ≤ d → ∃ S : Set (EuclideanSpace ℝ (Fin d)),
    (∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → IsCompact K → volume K = 1 →
      (S ∩ K).Nonempty) ∧
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      (S ∩ Metric.ball 0 r).Finite ∧ ((S ∩ Metric.ball 0 r).ncard : ℝ) ≤ C * r ^ d

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_danzer_set.main := by
  intro h1 h2 d hd
  rcases Nat.even_or_odd d with he | ho
  · exact h1 d he hd
  · exact h2 d ho hd

end OMA.R_wp_danzer_set_R1
