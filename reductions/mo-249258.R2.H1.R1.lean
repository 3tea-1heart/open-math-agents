import OMAReductions.R_mo_249258_R2

/-!
Split H1 at Nat.card G = 100.
-/

namespace OMA.R_mo_249258_R2_H1_R1

open OMA.S_mo_249258

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (X : Type)
      [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X], Nat.card G ≤ 100 → (Nat.card G).Prime → UniquelyGeodesic X →
      (∀ g : G, Isometry (fun x : X => g • x)) → ∃ x : X, ∀ g : G, g • x = x

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (X : Type)
      [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X], 100 < Nat.card G → (Nat.card G).Prime → UniquelyGeodesic X →
      (∀ g : G, Isometry (fun x : X => g • x)) → ∃ x : X, ∀ g : G, g • x = x

theorem main : H1 → H2 → OMA.R_mo_249258_R2.H1 := by
  intro h1 h2 G _ _ X _ _ _ _
  by_cases h : Nat.card G ≤ 100
  · exact h1 G X h
  · exact h2 G X (Nat.lt_of_not_ge h)

end OMA.R_mo_249258_R2_H1_R1
