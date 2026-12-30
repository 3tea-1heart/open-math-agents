import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R2_H1_R1_H1_R1

/-!
Split H2 at X.card = 10.
-/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R2_H1_R1_H1_R1_H2_R1

open Erdos827 EuclideanGeometry Finset
open scoped Classical

def H1 : Prop :=
  ∀ (X : Finset ℝ²), X.card ≤ 10 → X.card = 37 → InGeneralPosition (X : Set ℝ²) →
    ∀ Δ : Finset (ℝ² × ℝ), Δ.card = 4 →
    (∀ x ∈ Δ, x.1 ∈ X ∧ 13 ≤ (((X.erase x.1).powersetCard 2).filter
      (fun B => OnCircleOfRadius (insert x.1 B) x.2)).card) →
    (∃ x ∈ Δ, ∃ y ∈ Δ, x ≠ y ∧ x.1 = y.1) →
    9705 ≤ ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 2 ∧
        ∃ r : ℝ, OnCircleOfRadius p.1 r ∧ OnCircleOfRadius p.2 r)).card →
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

def H2 : Prop :=
  ∀ (X : Finset ℝ²), 10 < X.card → X.card = 37 → InGeneralPosition (X : Set ℝ²) →
    ∀ Δ : Finset (ℝ² × ℝ), Δ.card = 4 →
    (∀ x ∈ Δ, x.1 ∈ X ∧ 13 ≤ (((X.erase x.1).powersetCard 2).filter
      (fun B => OnCircleOfRadius (insert x.1 B) x.2)).card) →
    (∃ x ∈ Δ, ∃ y ∈ Δ, x ≠ y ∧ x.1 = y.1) →
    9705 ≤ ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 2 ∧
        ∃ r : ℝ, OnCircleOfRadius p.1 r ∧ OnCircleOfRadius p.2 r)).card →
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 X
  by_cases h : X.card ≤ 10
  · exact h1 X h
  · exact h2 X (Nat.lt_of_not_ge h)

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R2_H1_R1_H1_R1_H2_R1
