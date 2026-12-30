import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R2

/-!
Split H2 by Nat.card P ≤ 10 vs 10 < Nat.card P.
-/

namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R2_H2_R1

open Classical

def H1 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P], Nat.card P ≤ 10 → (¬ Std.Total (α := P) (· ≤ ·)) →
    (∀ M : Set P,
      (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →
      M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a) →
    (∃ x : P, 7 ≤ Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x}) →
    8 ≤ Nat.card P →
    (∀ b : P, ∃ x : P, ¬ b ≤ x) → (∀ t : P, ∃ x : P, ¬ x ≤ t) →
    (¬ ∃ (φ : P ≃o P) (x : P), φ x ≠ x ∧ (φ (φ x) = x ∨ φ (φ (φ x)) = x)) →
    (¬ ∃ (ψ : P ≃o Pᵒᵈ) (x y : P), x ≠ y ∧ OrderDual.ofDual (ψ x) = x ∧ OrderDual.ofDual (ψ y) = y) →
    (∃ a b c : P, a < b ∧ b < c) →
    ∀ (total_ext : Set <| OrderHom P ℕ),
      (∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) →
      ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
        ∈ Set.Icc (1/3) (2/3)

def H2 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P], 10 < Nat.card P → (¬ Std.Total (α := P) (· ≤ ·)) →
    (∀ M : Set P,
      (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →
      M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a) →
    (∃ x : P, 7 ≤ Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x}) →
    8 ≤ Nat.card P →
    (∀ b : P, ∃ x : P, ¬ b ≤ x) → (∀ t : P, ∃ x : P, ¬ x ≤ t) →
    (¬ ∃ (φ : P ≃o P) (x : P), φ x ≠ x ∧ (φ (φ x) = x ∨ φ (φ (φ x)) = x)) →
    (¬ ∃ (ψ : P ≃o Pᵒᵈ) (x y : P), x ≠ y ∧ OrderDual.ofDual (ψ x) = x ∧ OrderDual.ofDual (ψ y) = y) →
    (∃ a b c : P, a < b ∧ b < c) →
    ∀ (total_ext : Set <| OrderHom P ℕ),
      (∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) →
      ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
        ∈ Set.Icc (1/3) (2/3)

theorem main : H1 → H2 → OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R2.H2 := by
  intro h1 h2 P _ _
  by_cases h : Nat.card P ≤ 10
  · exact h1 P h
  · exact h2 P (Nat.lt_of_not_ge h)

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R2_H2_R1
