import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R2_H2_R2

/-!
Split H1 by μ.card ≤ 20 vs 20 < μ.card.
-/

namespace OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R2_H2_R2_H1_R1

open SimpleGraph BigOperators
open OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R2

def H1 : Prop :=
  ∀ (μ : YoungDiagram), μ.card ≤ 20 → (∃ i₁ i₂ i₃ i₄ : ℕ, 0 < μ.rowLen i₄ ∧ μ.rowLen i₄ < μ.rowLen i₃ ∧
      μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁) →
    (¬ ∃ i₁ i₂ i₃ i₄ i₅ : ℕ, 0 < μ.rowLen i₅ ∧ μ.rowLen i₅ < μ.rowLen i₄ ∧
      μ.rowLen i₄ < μ.rowLen i₃ ∧ μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁) →
    (¬ ∀ k a b : ℕ, ∑ j ∈ Finset.range k, μ.colLen j ≤
      k * (a + b) + {x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard) →
    (¬ ∀ k a b : ℕ, ∑ j ∈ Finset.range k, μ.transpose.colLen j ≤
      k * (a + b) + {x : μ.transpose.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard) →
    μ.toSimpleGraph.CDSColorable

def H2 : Prop :=
  ∀ (μ : YoungDiagram), 20 < μ.card → (∃ i₁ i₂ i₃ i₄ : ℕ, 0 < μ.rowLen i₄ ∧ μ.rowLen i₄ < μ.rowLen i₃ ∧
      μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁) →
    (¬ ∃ i₁ i₂ i₃ i₄ i₅ : ℕ, 0 < μ.rowLen i₅ ∧ μ.rowLen i₅ < μ.rowLen i₄ ∧
      μ.rowLen i₄ < μ.rowLen i₃ ∧ μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁) →
    (¬ ∀ k a b : ℕ, ∑ j ∈ Finset.range k, μ.colLen j ≤
      k * (a + b) + {x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard) →
    (¬ ∀ k a b : ℕ, ∑ j ∈ Finset.range k, μ.transpose.colLen j ≤
      k * (a + b) + {x : μ.transpose.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard) →
    μ.toSimpleGraph.CDSColorable

theorem main : H1 → H2 → OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R2_H2_R2.H1 := by
  intro h1 h2 μ
  by_cases h : μ.card ≤ 20
  · exact h1 μ h
  · exact h2 μ (Nat.lt_of_not_ge h)

end OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R2_H2_R2_H1_R1
