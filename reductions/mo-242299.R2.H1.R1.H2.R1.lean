import OMAReductions.R_mo_242299_R2_H1_R1

/-!
Split H2 at Nat.card G = 100.
-/

namespace OMA.R_mo_242299_R2_H1_R1_H2_R1

open Subgroup

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), Nat.card G ≤ 100 → Group.IsSolvable G →
    ¬ H.Normal →
    (∀ K : Subgroup G, (∀ g : G, ∃ k : K, (k : G)⁻¹ * g ∈ H) → K = ⊤) →
    (∃ U V : Subgroup G, H ≤ U ∧ H ≤ V ∧ U.index = V.index ∧ U ≠ V) →
    (∀ p n : ℕ, p.Prime → H.index ≠ p ^ n) →
    (∀ K : Subgroup G, K ≠ ⊤ → ¬ H.index.Coprime K.index) →
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {U : Subgroup G // H ≤ U} ≤ Nat.card (Subgroup Γ)

variable {G : Type} [Group G] [Finite G] {H K : Subgroup G}

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), 100 < Nat.card G → Group.IsSolvable G →
    ¬ H.Normal →
    (∀ K : Subgroup G, (∀ g : G, ∃ k : K, (k : G)⁻¹ * g ∈ H) → K = ⊤) →
    (∃ U V : Subgroup G, H ≤ U ∧ H ≤ V ∧ U.index = V.index ∧ U ≠ V) →
    (∀ p n : ℕ, p.Prime → H.index ≠ p ^ n) →
    (∀ K : Subgroup G, K ≠ ⊤ → ¬ H.index.Coprime K.index) →
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {U : Subgroup G // H ≤ U} ≤ Nat.card (Subgroup Γ)

variable {G : Type} [Group G] [Finite G] {H K : Subgroup G}

theorem main : H1 → H2 → OMA.R_mo_242299_R2_H1_R1.H2 := by
  intro h1 h2 G _ _ H
  by_cases h : Nat.card G ≤ 100
  · exact h1 G H h
  · exact h2 G H (Nat.lt_of_not_ge h)

end OMA.R_mo_242299_R2_H1_R1_H2_R1
