import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2

/-!
Split H1 by CompactSpace M vs ¬ CompactSpace M.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2_H1_R1

open PoincareConjecture
open scoped Manifold ContDiff ContinuousMap Topology
open Set OpenPartialHomeomorph

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M], CompactSpace M → (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
      ∃ (p : M) (f : ↥({p}ᶜ : Set M) → EuclideanSpace ℝ (Fin 4)), IsLocalHomeomorph f

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M], ¬ CompactSpace M → (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
      ∃ (p : M) (f : ↥({p}ᶜ : Set M) → EuclideanSpace ℝ (Fin 4)), IsLocalHomeomorph f

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2.H1 := by
  intro h1 h2 M _ _ _
  by_cases h : CompactSpace M
  · exact h1 M h
  · exact h2 M (h)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2_H1_R1
