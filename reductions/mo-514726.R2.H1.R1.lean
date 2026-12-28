import OMAReductions.R_mo_514726_R2

/-!
Split H1 at Nat.card S = 100.
-/

namespace OMA.R_mo_514726_R2_H1_R1

open scoped commutatorElement
open Subgroup OMA.S_mo_514726

def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S], Nat.card S ≤ 100 → IsSimpleGroup S → (¬ Group.IsSolvable S ∧ ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) → HasWitness S

def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S], 100 < Nat.card S → IsSimpleGroup S → (¬ Group.IsSolvable S ∧ ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) → HasWitness S

theorem main : H1 → H2 → OMA.R_mo_514726_R2.H1 := by
  intro h1 h2 S _ _
  by_cases h : Nat.card S ≤ 100
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_mo_514726_R2_H1_R1
