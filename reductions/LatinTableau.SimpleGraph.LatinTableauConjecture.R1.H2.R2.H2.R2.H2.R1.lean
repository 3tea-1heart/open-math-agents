import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R2_H2_R2

/-!
Split H2 by μ.card ≤ 20 vs 20 < μ.card.
-/

namespace OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R2_H2_R2_H2_R1

open SimpleGraph BigOperators
open OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R2

def H1 : Prop :=
  ∀ (μ : YoungDiagram), μ.card ≤ 20 → (∃ i₁ i₂ i₃ i₄ i₅ : ℕ, 0 < μ.rowLen i₅ ∧ μ.rowLen i₅ < μ.rowLen i₄ ∧
      μ.rowLen i₄ < μ.rowLen i₃ ∧ μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁) →
    (¬ ∀ i : ℕ, i < μ.colLen 0 → μ.colLen 0 ≤ μ.rowLen i) →
    (¬ ∀ j : ℕ, j < μ.rowLen 0 → μ.rowLen 0 ≤ μ.colLen j) →
    μ.toSimpleGraph.CDSColorable

def H2 : Prop :=
  ∀ (μ : YoungDiagram), 20 < μ.card → (∃ i₁ i₂ i₃ i₄ i₅ : ℕ, 0 < μ.rowLen i₅ ∧ μ.rowLen i₅ < μ.rowLen i₄ ∧
      μ.rowLen i₄ < μ.rowLen i₃ ∧ μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁) →
    (¬ ∀ i : ℕ, i < μ.colLen 0 → μ.colLen 0 ≤ μ.rowLen i) →
    (¬ ∀ j : ℕ, j < μ.rowLen 0 → μ.rowLen 0 ≤ μ.colLen j) →
    μ.toSimpleGraph.CDSColorable

theorem main : H1 → H2 → OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R2_H2_R2.H2 := by
  intro h1 h2 μ
  by_cases h : μ.card ≤ 20
  · exact h1 μ h
  · exact h2 μ (Nat.lt_of_not_ge h)

end OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R2_H2_R2_H2_R1
