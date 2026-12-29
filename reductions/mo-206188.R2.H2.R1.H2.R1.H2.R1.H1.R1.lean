import OMAReductions.R_mo_206188_R2_H2_R1_H2_R1_H2_R1

/-!
Split H1 at Nat.card G = 100.
-/

namespace OMA.R_mo_206188_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Subgroup
open scoped Classical commutatorElement
open scoped Pointwise in

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (A : Subgroup G), Nat.card G ≤ 100 → A.Normal →
    (∀ D : Subgroup G, D ≤ A → A ≤ normalizer D → D = ⊥ ∨ D = A) →
    ¬ (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) →
    (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → A ≤ N) →
    ∀ g h : G, h ∈ A ⊔ zpowers g → h ≠ 1 →
    ∃ x : G, zpowers h ⊔ zpowers x = A ⊔ zpowers g

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (A : Subgroup G), 100 < Nat.card G → A.Normal →
    (∀ D : Subgroup G, D ≤ A → A ≤ normalizer D → D = ⊥ ∨ D = A) →
    ¬ (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) →
    (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → A ≤ N) →
    ∀ g h : G, h ∈ A ⊔ zpowers g → h ≠ 1 →
    ∃ x : G, zpowers h ⊔ zpowers x = A ⊔ zpowers g

theorem main : H1 → H2 → OMA.R_mo_206188_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 G _ _ A
  by_cases h : Nat.card G ≤ 100
  · exact h1 G A h
  · exact h2 G A (Nat.lt_of_not_ge h)

end OMA.R_mo_206188_R2_H2_R1_H2_R1_H2_R1_H1_R1
