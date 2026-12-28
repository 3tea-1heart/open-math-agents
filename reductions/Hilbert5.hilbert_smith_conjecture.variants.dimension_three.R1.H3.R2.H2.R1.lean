import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R2

/-!
Split H2 by CompactSpace Y vs ¬ CompactSpace Y.
-/

namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R2_H2_R1

open Set Filter Topology Metric

def H1 : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    (e : Y → EuclideanSpace ℝ (Fin 3)), CompactSpace Y → IsOpenEmbedding e → ∀ (y₀ : Y) (r : ℝ), 0 < r →
    Metric.ball (e y₀) r ⊆ range e → range e ⊆ Metric.ball (e y₀) (r+r/1024) →
    ∀ (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      (∀ (z : ℤ_[p]) (y : Y), dist (e (z +ᵥ y)) (e y) ≤ r/1024) →
      FaithfulVAdd ℤ_[p] Y →
      ∃ W : Set Y, IsOpen W ∧ y₀ ∈ W ∧ ∃ m : ℕ, ∀ y ∈ W, (p:ℤ_[p])^m +ᵥ y=y

def H2 : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    (e : Y → EuclideanSpace ℝ (Fin 3)), ¬ CompactSpace Y → IsOpenEmbedding e → ∀ (y₀ : Y) (r : ℝ), 0 < r →
    Metric.ball (e y₀) r ⊆ range e → range e ⊆ Metric.ball (e y₀) (r+r/1024) →
    ∀ (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      (∀ (z : ℤ_[p]) (y : Y), dist (e (z +ᵥ y)) (e y) ≤ r/1024) →
      FaithfulVAdd ℤ_[p] Y →
      ∃ W : Set Y, IsOpen W ∧ y₀ ∈ W ∧ ∃ m : ℕ, ∀ y ∈ W, (p:ℤ_[p])^m +ᵥ y=y

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R2.H2 := by
  intro h1 h2 Y _ _ _ e
  by_cases h : CompactSpace Y
  · exact h1 Y e h
  · exact h2 Y e (h)

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R2_H2_R1
