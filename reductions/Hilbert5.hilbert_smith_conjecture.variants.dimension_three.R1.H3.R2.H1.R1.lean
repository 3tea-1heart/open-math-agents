import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R2

/-!
Split H1 by CompactSpace Y vs ¬ CompactSpace Y.
-/

namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R2_H1_R1

open Set Filter Topology Metric

def H1 : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    (e : Y → EuclideanSpace ℝ (Fin 3)), CompactSpace Y → IsOpenEmbedding e → ∀ (f : Y ≃ₜ Y) (q : ℕ), q.Prime →
    (∀ y, f^[q] y = y) → (∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, f y = y) →
    ∀ y, f y = y

def H2 : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    (e : Y → EuclideanSpace ℝ (Fin 3)), ¬ CompactSpace Y → IsOpenEmbedding e → ∀ (f : Y ≃ₜ Y) (q : ℕ), q.Prime →
    (∀ y, f^[q] y = y) → (∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, f y = y) →
    ∀ y, f y = y

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R2.H1 := by
  intro h1 h2 Y _ _ _ e
  by_cases h : CompactSpace Y
  · exact h1 Y e h
  · exact h2 Y e (h)

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R2_H1_R1
