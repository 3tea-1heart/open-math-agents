import OMAReductions.R_arxiv_2610_27437_R1_H2_R1

/-!
Refine H2 at n = 606.
-/

namespace OMA.R_arxiv_2610_27437_R1_H2_R1_H2_R1

open Filter Topology
open scoped Topology ENNReal
open OMA.S_arxiv_2610_27437

def H1 : Prop :=
  ∀ n : ℕ, 303 < n → n ≤ 606 → ∀ (X : Type) [MetricSpace X] [SimplyConnectedSpace X],
      ∀ p : X → Configuration n, Function.Surjective p → IsCoveringMap p →
        (∀ x : X, ∃ ε : ℝ, 0 < ε ∧
          ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε, dist (p y) (p z) = dist y z) →
        HasLengthMetric X → HasNonpositiveCurvature (UniformSpace.Completion X)

def H2 : Prop :=
  ∀ n : ℕ, 606 < n → ∀ (X : Type) [MetricSpace X] [SimplyConnectedSpace X],
      ∀ p : X → Configuration n, Function.Surjective p → IsCoveringMap p →
        (∀ x : X, ∃ ε : ℝ, 0 < ε ∧
          ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε, dist (p y) (p z) = dist y z) →
        HasLengthMetric X → HasNonpositiveCurvature (UniformSpace.Completion X)

theorem main : H1 → H2 → OMA.R_arxiv_2610_27437_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 606
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2610_27437_R1_H2_R1_H2_R1
