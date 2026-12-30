import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H1_R1

/-!
Split H1 by CompactSpace M vs ¬ CompactSpace M.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H1_R1_H1_R1

open Set Metric Topology ContinuousMap WithLp
open scoped unitInterval ContinuousMap Manifold

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M], CompactSpace M → (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    CompactSpace M ∧ ∃ c : EuclideanSpace ℝ (Fin 5) → OnePoint (M × NNReal),
      IsOpenEmbedding c ∧ c 0 = OnePoint.infty

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M], ¬ CompactSpace M → (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    CompactSpace M ∧ ∃ c : EuclideanSpace ℝ (Fin 5) → OnePoint (M × NNReal),
      IsOpenEmbedding c ∧ c 0 = OnePoint.infty

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 M _ _ _
  by_cases h : CompactSpace M
  · exact h1 M h
  · exact h2 M (h)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H1_R1_H1_R1
