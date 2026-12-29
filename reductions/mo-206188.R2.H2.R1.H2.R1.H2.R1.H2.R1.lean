import OMAReductions.R_mo_206188_R2_H2_R1_H2_R1_H2_R1

/-!
Split H2 at Nat.card G = 100.
-/

namespace OMA.R_mo_206188_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Subgroup
open scoped Classical commutatorElement
open scoped Pointwise in

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H A : Subgroup G), Nat.card G ≤ 100 → (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    A.Normal →
    (∀ D : Subgroup G, D ≤ A → A ≤ normalizer D → D = ⊥ ∨ D = A) →
    ¬ (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) →
    (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → A ≤ N) →
    H ≠ ⊥ → H ⊓ A = ⊥ → H ⊔ A ≠ ⊤ → (∀ y : G, A ⊔ zpowers y ≠ ⊤) → ∀ g : G, H ⊔ A ⊔ zpowers g = ⊤ →
    ∃ a ∈ A, H ⊔ zpowers (g*a) = ⊤

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H A : Subgroup G), 100 < Nat.card G → (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    A.Normal →
    (∀ D : Subgroup G, D ≤ A → A ≤ normalizer D → D = ⊥ ∨ D = A) →
    ¬ (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) →
    (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → A ≤ N) →
    H ≠ ⊥ → H ⊓ A = ⊥ → H ⊔ A ≠ ⊤ → (∀ y : G, A ⊔ zpowers y ≠ ⊤) → ∀ g : G, H ⊔ A ⊔ zpowers g = ⊤ →
    ∃ a ∈ A, H ⊔ zpowers (g*a) = ⊤

theorem main : H1 → H2 → OMA.R_mo_206188_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 G _ _ H A
  by_cases h : Nat.card G ≤ 100
  · exact h1 G H A h
  · exact h2 G H A (Nat.lt_of_not_ge h)

end OMA.R_mo_206188_R2_H2_R1_H2_R1_H2_R1_H2_R1
