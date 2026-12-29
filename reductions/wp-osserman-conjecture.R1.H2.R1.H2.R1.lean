import OMAReductions.R_wp_osserman_conjecture_R1_H2_R1

/-!
Split H2 by CompactSpace M vs ¬ CompactSpace M.
-/

namespace OMA.R_wp_osserman_conjecture_R1_H2_R1_H2_R1

open OMA.S_wp_osserman_conjecture
open scoped Manifold ContDiff

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (Model 16) M] [IsManifold (𝓡 16) ∞ M], CompactSpace M → ∀ g : SmoothMetric 16 M,
      ¬ IsFlat g →
      (¬ ∀ p : M, ∀ x ∈ (chartAt (Model 16) p).target, ∀ i j b : Fin 16,
        coordinateDerivative i (fun y => chartMetric g p y j b) x = 0) →
      (∃ P : Polynomial ℝ,
        P.Monic ∧
        P.natDegree = 16 ∧
        P.eval 0 = 0 ∧
        ∀ p : M, ∀ x ∈ (chartAt (Model 16) p).target, ∀ u : Model 16,
          (∑ i, ∑ j, u i * u j * chartMetric g p x i j) = 1 →
            (jacobi (chartMetric g p) x u).charpoly = P) →
      (∀ p : M, ∀ x ∈ (chartAt (Model 16) p).target, ∀ a l i j k : Fin 16,
        covariantCurvature (chartMetric g p) x a l i j k = 0) →
      SectionalSign g (fun s => 0 < s) ∨ SectionalSign g (fun s => s < 0)

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (Model 16) M] [IsManifold (𝓡 16) ∞ M], ¬ CompactSpace M → ∀ g : SmoothMetric 16 M,
      ¬ IsFlat g →
      (¬ ∀ p : M, ∀ x ∈ (chartAt (Model 16) p).target, ∀ i j b : Fin 16,
        coordinateDerivative i (fun y => chartMetric g p y j b) x = 0) →
      (∃ P : Polynomial ℝ,
        P.Monic ∧
        P.natDegree = 16 ∧
        P.eval 0 = 0 ∧
        ∀ p : M, ∀ x ∈ (chartAt (Model 16) p).target, ∀ u : Model 16,
          (∑ i, ∑ j, u i * u j * chartMetric g p x i j) = 1 →
            (jacobi (chartMetric g p) x u).charpoly = P) →
      (∀ p : M, ∀ x ∈ (chartAt (Model 16) p).target, ∀ a l i j k : Fin 16,
        covariantCurvature (chartMetric g p) x a l i j k = 0) →
      SectionalSign g (fun s => 0 < s) ∨ SectionalSign g (fun s => s < 0)

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 M _ _ _ _ _ _
  by_cases h : CompactSpace M
  · exact h1 M h
  · exact h2 M (h)

end OMA.R_wp_osserman_conjecture_R1_H2_R1_H2_R1
