import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_for_three_R1

/-!
Split H1 by CompactSpace M vs ¬ CompactSpace M.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_for_three_R1_H1_R1

open scoped Manifold ContDiff EuclideanGeometry ContinuousMap unitInterval Topology
open Set Filter OpenPartialHomeomorph

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M], CompactSpace M → (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M], ¬ CompactSpace M → (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_for_three_R1.H1 := by
  intro h1 h2 M _ _ _
  by_cases h : CompactSpace M
  · exact h1 M h
  · exact h2 M (h)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_for_three_R1_H1_R1
