import OMAReductions.R_mo_249258_R2_H2_R1

/-!
Split H2 at Nat.card G = 100.
-/

namespace OMA.R_mo_249258_R2_H2_R1_H2_R1

open OMA.S_mo_249258

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G] (X : Type)
      [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X], Nat.card G ≤ 100 → (∃ g h : G, g * h ≠ h * g) → UniquelyGeodesic X →
    (∀ g : G, Isometry (fun x : X => g • x)) →
    (∀ y : X, ∃ (x : X) (g : G), g • x ≠ x ∧ ∀ m : X, ∃ h : G,
      dist x (h • y) ^ 2 + dist (g • x) (h • y) ^ 2 ≤ 2 * dist m (h • y) ^ 2) →
    ∃ x : X, ∀ g : G, g • x = x

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G] (X : Type)
      [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X], 100 < Nat.card G → (∃ g h : G, g * h ≠ h * g) → UniquelyGeodesic X →
    (∀ g : G, Isometry (fun x : X => g • x)) →
    (∀ y : X, ∃ (x : X) (g : G), g • x ≠ x ∧ ∀ m : X, ∃ h : G,
      dist x (h • y) ^ 2 + dist (g • x) (h • y) ^ 2 ≤ 2 * dist m (h • y) ^ 2) →
    ∃ x : X, ∀ g : G, g • x = x

theorem main : H1 → H2 → OMA.R_mo_249258_R2_H2_R1.H2 := by
  intro h1 h2 G _ _ _ X _ _ _ _
  by_cases h : Nat.card G ≤ 100
  · exact h1 G X h
  · exact h2 G X (Nat.lt_of_not_ge h)

end OMA.R_mo_249258_R2_H2_R1_H2_R1
