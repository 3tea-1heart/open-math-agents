import OMAReductions.R_mo_292721_R2

/-!
Split H2 at Nat.card G = 100.
-/

namespace OMA.R_mo_292721_R2_H2_R1

open OMA.S_mo_292721 (DoubleCosetCond)
open scoped Pointwise

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), Nat.card G ≤ 100 → H ≠ ⊤ → H.normalCore = ⊥ →
    (∃ M : Subgroup G, IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal) →
    (∃ x : G, H ⊔ Subgroup.zpowers x = ⊤) → DoubleCosetCond H →
    ∃ x : G, ∀ M : Subgroup G, IsCoatom M → H ≤ M → ∀ p : G ⧸ M, x • p ≠ p

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), 100 < Nat.card G → H ≠ ⊤ → H.normalCore = ⊥ →
    (∃ M : Subgroup G, IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal) →
    (∃ x : G, H ⊔ Subgroup.zpowers x = ⊤) → DoubleCosetCond H →
    ∃ x : G, ∀ M : Subgroup G, IsCoatom M → H ≤ M → ∀ p : G ⧸ M, x • p ≠ p

theorem main : H1 → H2 → OMA.R_mo_292721_R2.H2 := by
  intro h1 h2 G _ _ H
  by_cases h : Nat.card G ≤ 100
  · exact h1 G H h
  · exact h2 G H (Nat.lt_of_not_ge h)

end OMA.R_mo_292721_R2_H2_R1
