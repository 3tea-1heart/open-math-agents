import OMAReductions.R_PoincareConjecture_poincare_conjecture_R2_H2_R1

/-!
Split H2 by SecondCountableTopology M vs ¬ SecondCountableTopology M.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_R2_H2_R1_H2_R1

open Set TopologicalSpace Topology

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M], SecondCountableTopology M → Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M], ¬ SecondCountableTopology M → Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 M _ _ _ _ _
  by_cases h : SecondCountableTopology M
  · exact h1 M h
  · exact h2 M (h)

end OMA.R_PoincareConjecture_poincare_conjecture_R2_H2_R1_H2_R1
