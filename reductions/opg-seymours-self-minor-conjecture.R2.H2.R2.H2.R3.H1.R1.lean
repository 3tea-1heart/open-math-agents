import OMAReductions.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R3

/-!
Split H1 by Nat.card A ≤ 10 vs 10 < Nat.card A.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R3_H1_R1

open Set SimpleGraph OMA.S_opg_seymours_self_minor_conjecture
open CategoryTheory in

def H1 : Prop :=
  ∀ (V A : Type) [Finite A] (G : SimpleGraph V) (s : ℕ → Set V) (c : ℕ → V → A), Nat.card A ≤ 10 → (∀ i, (s i).Finite) →
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ s i, ∃ y ∈ M x, c i x = c j y

def H2 : Prop :=
  ∀ (V A : Type) [Finite A] (G : SimpleGraph V) (s : ℕ → Set V) (c : ℕ → V → A), 10 < Nat.card A → (∀ i, (s i).Finite) →
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ s i, ∃ y ∈ M x, c i x = c j y

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R3.H1 := by
  intro h1 h2 V A _ G s c
  by_cases h : Nat.card A ≤ 10
  · exact h1 V A G s c h
  · exact h2 V A G s c (Nat.lt_of_not_ge h)

end OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R3_H1_R1
