import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R1

/-!
Split H1 by CompactSpace X vs ¬ CompactSpace X.
-/

namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R1_H1_R1

open Set Filter Topology Metric

def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (p : ℕ) [Fact p.Prime]
    [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X], CompactSpace X → (∀ x : X, ∃ V ∈ 𝓝 x, ∃ k : ℕ, ∀ y ∈ V, (p:ℤ_[p])^k +ᵥ y = y) →
    ∃ m : ℕ, ∀ y : X, (p:ℤ_[p])^m +ᵥ y = y

def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (p : ℕ) [Fact p.Prime]
    [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X], ¬ CompactSpace X → (∀ x : X, ∃ V ∈ 𝓝 x, ∃ k : ℕ, ∀ y ∈ V, (p:ℤ_[p])^k +ᵥ y = y) →
    ∃ m : ℕ, ∀ y : X, (p:ℤ_[p])^m +ᵥ y = y

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R1.H1 := by
  intro h1 h2 X _ _ _ _ p _ _ _
  by_cases h : CompactSpace X
  · exact h1 X p h
  · exact h2 X p (h)

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R1_H1_R1
