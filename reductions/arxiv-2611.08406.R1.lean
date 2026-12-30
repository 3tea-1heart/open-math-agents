import OMAStatements.S_arxiv_2611_08406

-- Reduction arxiv-2611.08406.R1 of arXiv:2611.08406
-- Credit: @adavidzh

namespace OMA.R_arxiv_2611_08406_R1

open Manifold
open scoped Manifold ContDiff BigOperators

open OMA.S_arxiv_2611_08406

/-- Even-dimension branch. -/
def H1 : Prop :=
    ∀ n : ℕ, 3 < n → n % 2 = 0 →
      ∃ (M : Type) (top : TopologicalSpace M),
        letI : TopologicalSpace M := top
        ∃ charts : ChartedSpace (Model n) M,
          letI : ChartedSpace (Model n) M := charts
          IsManifold (𝓡 (2 * n)) ∞ M ∧ Nonempty (M ≃ₜ ↥(projectiveProjections n)) ∧
            ¬ HasStandardSmoothType n M

/-- Odd-dimension branch. -/
def H2 : Prop :=
    ∀ n : ℕ, 3 < n → n % 2 ≠ 0 →
      ∃ (M : Type) (top : TopologicalSpace M),
        letI : TopologicalSpace M := top
        ∃ charts : ChartedSpace (Model n) M,
          letI : ChartedSpace (Model n) M := charts
          IsManifold (𝓡 (2 * n)) ∞ M ∧ Nonempty (M ≃ₜ ↥(projectiveProjections n)) ∧
            ¬ HasStandardSmoothType n M

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_08406.main := by
  intro h1 h2 n hn
  by_cases hc : n % 2 = 0
  · exact h1 n hn hc
  · exact h2 n hn hc

end OMA.R_arxiv_2611_08406_R1
