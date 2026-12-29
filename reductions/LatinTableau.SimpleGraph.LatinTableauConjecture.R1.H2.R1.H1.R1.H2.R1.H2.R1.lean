import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H1_R1_H2_R1

/-!
Split H2 at Fintype.card L = 10.
-/

namespace OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (L : Type) [Fintype L] [LinearOrder L], Fintype.card L ≤ 10 → 4 ≤ Fintype.card L →
    ∀ R S : L → ℕ, (∀ i, 0 < R i) → (∀ i, 0 < S i) →
    (∀ i, (∀ j, j ≤ i) → 2 ≤ R i ∧ R i < ∑ j,S j) →
    (∀ j, (∀ i, j ≤ i) → S j < ∑ i,R i) →
    ∃ (N : ℕ) (M : L → Fin N → L → ℕ),
      (∀ i j, ∑ t,M i t j = if j ≤ i then R i*S j else 0) ∧
      (∀ i t, ∑ j,M i t j ≤ R i) ∧ (∀ j t, ∑ i,M i t j ≤ S j) ∧
      ∀ (k : ℕ) (P : L → L → ℕ),
        (∀ i j, P i j ≤ if j ≤ i then R i*S j else 0) →
        (∀ i, ∑ j,P i j ≤ R i*k) → (∀ j, ∑ i,P i j ≤ S j*k) →
        ∑ i,∑ j,P i j ≤ ∑ t : Fin N, if t.val < k then ∑ i,∑ j,M i t j else 0

def H2 : Prop :=
  ∀ (L : Type) [Fintype L] [LinearOrder L], 10 < Fintype.card L → 4 ≤ Fintype.card L →
    ∀ R S : L → ℕ, (∀ i, 0 < R i) → (∀ i, 0 < S i) →
    (∀ i, (∀ j, j ≤ i) → 2 ≤ R i ∧ R i < ∑ j,S j) →
    (∀ j, (∀ i, j ≤ i) → S j < ∑ i,R i) →
    ∃ (N : ℕ) (M : L → Fin N → L → ℕ),
      (∀ i j, ∑ t,M i t j = if j ≤ i then R i*S j else 0) ∧
      (∀ i t, ∑ j,M i t j ≤ R i) ∧ (∀ j t, ∑ i,M i t j ≤ S j) ∧
      ∀ (k : ℕ) (P : L → L → ℕ),
        (∀ i j, P i j ≤ if j ≤ i then R i*S j else 0) →
        (∀ i, ∑ j,P i j ≤ R i*k) → (∀ j, ∑ i,P i j ≤ S j*k) →
        ∑ i,∑ j,P i j ≤ ∑ t : Fin N, if t.val < k then ∑ i,∑ j,M i t j else 0

theorem main : H1 → H2 → OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 L _ _
  by_cases h : Fintype.card L ≤ 10
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1
