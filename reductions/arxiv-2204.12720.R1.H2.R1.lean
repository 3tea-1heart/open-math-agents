import OMAReductions.R_arxiv_2204_12720_R1

/-!
Split H2 by a 0 ≤ 1 vs 1 < a 0.
-/

namespace OMA.R_arxiv_2204_12720_R1_H2_R1

def H1 : Prop :=
  ∀ (a : ℕ → ℝ), a 0 ≤ 1 → (∀ n, 0 < a n) → StrictAnti a →
    Filter.Tendsto a Filter.atTop (nhds 0) →
    ¬ Filter.Tendsto (fun n => a (n + 1) / a n) Filter.atTop (nhds 1) →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ ((fun y : ℝ => x + t * y) '' Set.range a ⊆ E)

def H2 : Prop :=
  ∀ (a : ℕ → ℝ), 1 < a 0 → (∀ n, 0 < a n) → StrictAnti a →
    Filter.Tendsto a Filter.atTop (nhds 0) →
    ¬ Filter.Tendsto (fun n => a (n + 1) / a n) Filter.atTop (nhds 1) →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ ((fun y : ℝ => x + t * y) '' Set.range a ⊆ E)

theorem main : H1 → H2 → OMA.R_arxiv_2204_12720_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 1
  · exact h1 a h
  · exact h2 a (lt_of_not_ge h)

end OMA.R_arxiv_2204_12720_R1_H2_R1
