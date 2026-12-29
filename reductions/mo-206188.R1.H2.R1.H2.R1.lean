import OMAReductions.R_mo_206188_R1_H2_R1

/-!
Split H2 at Nat.card G = 100.
-/

namespace OMA.R_mo_206188_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), Nat.card G ≤ 100 → ¬ IsSimpleGroup G →
    (∀ N : Subgroup G, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) → N = ⊥) →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), 100 < Nat.card G → ¬ IsSimpleGroup G →
    (∀ N : Subgroup G, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) → N = ⊥) →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

theorem main : H1 → H2 → OMA.R_mo_206188_R1_H2_R1.H2 := by
  intro h1 h2 G _ _ H
  by_cases h : Nat.card G ≤ 100
  · exact h1 G H h
  · exact h2 G H (Nat.lt_of_not_ge h)

end OMA.R_mo_206188_R1_H2_R1_H2_R1
