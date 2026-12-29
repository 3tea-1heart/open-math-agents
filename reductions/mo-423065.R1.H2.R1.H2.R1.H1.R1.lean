import OMAReductions.R_mo_423065_R1_H2_R1_H2_R1

/-!
Split H1 by Nat.card A ≤ 100 vs 100 < Nat.card A.
-/

namespace OMA.R_mo_423065_R1_H2_R1_H2_R1_H1_R1

open Equiv
open Equiv
open Equiv
open OMA.S_mo_423065

def H1 : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B], Nat.card A ≤ 100 → IsEmpty (A ≃* B) →
    ¬ Nat.Coprime (Nat.card A) (Nat.card B) →
    (¬ ∃ p : ℕ, p.Prime ∧ IsPGroup p A ∧ IsPGroup p B) →
    ((∃ u : A →* B, ∃ a, u a ≠ 1) ∨ (∃ v : B →* A, ∃ b, v b ≠ 1)) →
    (∀ N : Subgroup A, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x*y = y*x) → N = ⊥) →
    (∃ N : Subgroup B, N.Normal ∧ (∀ x ∈ N, ∀ y ∈ N, x*y = y*x) ∧ N ≠ ⊥) →
      ∃ (G : Type) (_ : Group G) (_ : Finite G), UniqueClass G A ∧ UniqueClass G B

def H2 : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B], 100 < Nat.card A → IsEmpty (A ≃* B) →
    ¬ Nat.Coprime (Nat.card A) (Nat.card B) →
    (¬ ∃ p : ℕ, p.Prime ∧ IsPGroup p A ∧ IsPGroup p B) →
    ((∃ u : A →* B, ∃ a, u a ≠ 1) ∨ (∃ v : B →* A, ∃ b, v b ≠ 1)) →
    (∀ N : Subgroup A, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x*y = y*x) → N = ⊥) →
    (∃ N : Subgroup B, N.Normal ∧ (∀ x ∈ N, ∀ y ∈ N, x*y = y*x) ∧ N ≠ ⊥) →
      ∃ (G : Type) (_ : Group G) (_ : Finite G), UniqueClass G A ∧ UniqueClass G B

theorem main : H1 → H2 → OMA.R_mo_423065_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 A B _ _ _ _
  by_cases h : Nat.card A ≤ 100
  · exact h1 A B h
  · exact h2 A B (Nat.lt_of_not_ge h)

end OMA.R_mo_423065_R1_H2_R1_H2_R1_H1_R1
