import OMAReductions.R_mo_249258_R1

/-!
Split H2 at Nat.card G = 100.
-/

namespace OMA.R_mo_249258_R1_H2_R1

open OMA.S_mo_249258 MulAction

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], Nat.card G ≤ 100 → ¬ IsMulCommutative G →
    ∀ (X : Type) [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X],
      UniquelyGeodesic X → (∀ g : G, Isometry (fun x : X => g • x)) →
      (∀ H : Subgroup G, H ≠ ⊤ → ∃ x : X, ∀ h : H, h • x = x) →
      ∃ x : X, ∀ g : G, g • x = x

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], 100 < Nat.card G → ¬ IsMulCommutative G →
    ∀ (X : Type) [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X],
      UniquelyGeodesic X → (∀ g : G, Isometry (fun x : X => g • x)) →
      (∀ H : Subgroup G, H ≠ ⊤ → ∃ x : X, ∀ h : H, h • x = x) →
      ∃ x : X, ∀ g : G, g • x = x

theorem main : H1 → H2 → OMA.R_mo_249258_R1.H2 := by
  intro h1 h2 G _ _ _
  by_cases h : Nat.card G ≤ 100
  · exact h1 G h
  · exact h2 G (Nat.lt_of_not_ge h)

end OMA.R_mo_249258_R1_H2_R1
