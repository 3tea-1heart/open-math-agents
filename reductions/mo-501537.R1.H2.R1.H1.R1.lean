import OMAReductions.R_mo_501537_R1_H2_R1

/-!
Split H1 by Nat.card G ≤ 100 vs 100 < Nat.card G.
-/

namespace OMA.R_mo_501537_R1_H2_R1_H1_R1

open Subgroup

def H1 : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H]
    [IsSimpleGroup G] [IsSimpleGroup H], Nat.card G ≤ 100 → (¬ ∀ a b : G, a * b = b * a) → (¬ ∀ a b : H, a * b = b * a) →
    (¬ ∃ f : G →* H, Function.Injective f) →
    (¬ ∃ f : H →* G, Function.Injective f) →
    Nat.card G = Nat.card H →
    Nat.card (Subgroup G) ≠ Nat.card (Subgroup H)

def H2 : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H]
    [IsSimpleGroup G] [IsSimpleGroup H], 100 < Nat.card G → (¬ ∀ a b : G, a * b = b * a) → (¬ ∀ a b : H, a * b = b * a) →
    (¬ ∃ f : G →* H, Function.Injective f) →
    (¬ ∃ f : H →* G, Function.Injective f) →
    Nat.card G = Nat.card H →
    Nat.card (Subgroup G) ≠ Nat.card (Subgroup H)

theorem main : H1 → H2 → OMA.R_mo_501537_R1_H2_R1.H1 := by
  intro h1 h2 G H _ _ _ _ _ _
  by_cases h : Nat.card G ≤ 100
  · exact h1 G H h
  · exact h2 G H (Nat.lt_of_not_ge h)

end OMA.R_mo_501537_R1_H2_R1_H1_R1
