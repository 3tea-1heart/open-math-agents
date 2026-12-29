import OMAReductions.R_mo_217529_R1

/-!
Split H2 by Nat.card B ≤ 10 vs 10 < Nat.card B.
-/

namespace OMA.R_mo_217529_R1_H2_R1

open OMA.S_mo_217529 (alt braidRelations ArtinGroup wordValue IsReducedWord)

def H1 : Prop :=
  ∀ (B : Type) [Finite B] (M : CoxeterMatrix B), Nat.card B ≤ 10 → (∃ i j : B, i ≠ j ∧ M i j ≠ 0) →
    ∀ (i : B) (u v : List (B × Bool)),
      u.map Prod.fst = v.map Prod.fst →
      IsReducedWord M ((i, true) :: u) → IsReducedWord M ((i, false) :: v) →
      wordValue M ((i, true) :: u) ≠ wordValue M ((i, false) :: v)

def H2 : Prop :=
  ∀ (B : Type) [Finite B] (M : CoxeterMatrix B), 10 < Nat.card B → (∃ i j : B, i ≠ j ∧ M i j ≠ 0) →
    ∀ (i : B) (u v : List (B × Bool)),
      u.map Prod.fst = v.map Prod.fst →
      IsReducedWord M ((i, true) :: u) → IsReducedWord M ((i, false) :: v) →
      wordValue M ((i, true) :: u) ≠ wordValue M ((i, false) :: v)

theorem main : H1 → H2 → OMA.R_mo_217529_R1.H2 := by
  intro h1 h2 B _ M
  by_cases h : Nat.card B ≤ 10
  · exact h1 B M h
  · exact h2 B M (Nat.lt_of_not_ge h)

end OMA.R_mo_217529_R1_H2_R1
