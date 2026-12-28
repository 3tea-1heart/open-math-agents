import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2_H2_R1

/-!
Split H3 by CompactSpace X vs ¬ CompactSpace X.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2_H2_R1_H3_R1

open Metric Filter Set Polynomial Topology
open scoped Manifold ContDiff ContinuousMap unitInterval Topology

def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] [ContractibleSpace X], CompactSpace X → (∀ K : Set X, IsCompact K → ∃ (L : Set X) (hLK : Lᶜ ⊆ Kᶜ), IsCompact L ∧
      ∀ (x : ↥Lᶜ) (γ : Path x x), (γ.map (continuous_inclusion hLK)).Homotopic (Path.refl _)) →
    Nonempty (X ≃ₜ EuclideanSpace ℝ (Fin 4))

def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] [ContractibleSpace X], ¬ CompactSpace X → (∀ K : Set X, IsCompact K → ∃ (L : Set X) (hLK : Lᶜ ⊆ Kᶜ), IsCompact L ∧
      ∀ (x : ↥Lᶜ) (γ : Path x x), (γ.map (continuous_inclusion hLK)).Homotopic (Path.refl _)) →
    Nonempty (X ≃ₜ EuclideanSpace ℝ (Fin 4))

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2_H2_R1.H3 := by
  intro h1 h2 X _ _ _ _ _ _
  by_cases h : CompactSpace X
  · exact h1 X h
  · exact h2 X (h)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2_H2_R1_H3_R1
