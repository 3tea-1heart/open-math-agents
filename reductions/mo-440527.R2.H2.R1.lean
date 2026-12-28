import OMAReductions.R_mo_440527_R2

/-!
Split H2 at Nat.card G = 100.
-/

namespace OMA.R_mo_440527_R2_H2_R1

open OMA.S_mo_440527
open MulAction
open scoped MatrixGroups
open Equiv Subgroup

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 100 → IsSimpleGroup G → (∃ a b : G, a * b ≠ b * a) →
    ∀ n : ℕ, 9 ≤ n → Nat.card G = n.factorial / 2 → Nonempty (G ≃* alternatingGroup (Fin n))

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], 100 < Nat.card G → IsSimpleGroup G → (∃ a b : G, a * b ≠ b * a) →
    ∀ n : ℕ, 9 ≤ n → Nat.card G = n.factorial / 2 → Nonempty (G ≃* alternatingGroup (Fin n))

theorem main : H1 → H2 → OMA.R_mo_440527_R2.H2 := by
  intro h1 h2 G _ _
  by_cases h : Nat.card G ≤ 100
  · exact h1 G h
  · exact h2 G (Nat.lt_of_not_ge h)

end OMA.R_mo_440527_R2_H2_R1
