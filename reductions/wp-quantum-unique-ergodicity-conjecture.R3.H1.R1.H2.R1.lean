import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R1_H2_R1

open Manifold MeasureTheory OMA.S_wp_quantum_unique_ergodicity_conjecture
open scoped ContDiff Manifold

def H1 : Prop :=
  ∀ (d e : ℕ), d ≤ 300 → ∀ (M : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M]
    (embed : M → Ambient e),
    IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
    ∃ μ : Measure M, IsFiniteMeasure μ ∧ IsInducedVolume (d := d) embed μ ∧
    ∀ δ : ℝ, 0 < δ →
    ∃ (K : M × M → ℝ) (m : ℝ → ℝ), Continuous K ∧ (∀ p, 0 ≤ K p) ∧
      (∀ x, (∫ y, K (x,y) ∂μ) = 1) ∧
      (∀ x, (∫ y, K (x,y) * dist (embed x) (embed y) ∂μ) ≤ δ) ∧
      ∀ (f : M → ℝ) (t : ℝ), 0 < t → IsLaplaceEigenfunction (d := d) embed f t →
        ∀ x, (∫ y, K (x,y) * f y ∂μ) = m t * f x

def H2 : Prop :=
  ∀ (d e : ℕ), 300 < d → ∀ (M : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M]
    (embed : M → Ambient e),
    IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
    ∃ μ : Measure M, IsFiniteMeasure μ ∧ IsInducedVolume (d := d) embed μ ∧
    ∀ δ : ℝ, 0 < δ →
    ∃ (K : M × M → ℝ) (m : ℝ → ℝ), Continuous K ∧ (∀ p, 0 ≤ K p) ∧
      (∀ x, (∫ y, K (x,y) ∂μ) = 1) ∧
      (∀ x, (∫ y, K (x,y) * dist (embed x) (embed y) ∂μ) ≤ δ) ∧
      ∀ (f : M → ℝ) (t : ℝ), 0 < t → IsLaplaceEigenfunction (d := d) embed f t →
        ∀ x, (∫ y, K (x,y) * f y ∂μ) = m t * f x

theorem main : H1 → H2 → OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R1.H2 := by
  intro h1 h2 d e
  by_cases h : d ≤ 300
  · exact h1 d e h
  · exact h2 d e (Nat.lt_of_not_ge h)

end OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R1_H2_R1
