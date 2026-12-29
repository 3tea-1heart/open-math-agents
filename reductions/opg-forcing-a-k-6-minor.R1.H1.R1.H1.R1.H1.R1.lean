import OMAReductions.R_opg_forcing_a_k_6_minor_R1_H1_R1_H1_R1

/-!
Split H1 at Fintype.card T = 10.
-/

namespace OMA.R_opg_forcing_a_k_6_minor_R1_H1_R1_H1_R1_H1_R1

open SimpleGraph Finset OMA.S_opg_forcing_a_k_6_minor
open scoped Classical

def H1 : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (J : SimpleGraph T) [DecidableRel J.Adj], Fintype.card T ≤ 10 → (∀ w, J.degree w = 7) →
    (∀ u v, J.Adj u v → ∃ w, J.Adj u w ∧ J.Adj v w) →
    (∃ S : Finset T, S.card < 4 ∧ J.IsClique (S : Set T) ∧
      ¬ (J.induce ((S : Set T)ᶜ)).Connected) →
    HasCompleteMinor J 6

def H2 : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (J : SimpleGraph T) [DecidableRel J.Adj], 10 < Fintype.card T → (∀ w, J.degree w = 7) →
    (∀ u v, J.Adj u v → ∃ w, J.Adj u w ∧ J.Adj v w) →
    (∃ S : Finset T, S.card < 4 ∧ J.IsClique (S : Set T) ∧
      ¬ (J.induce ((S : Set T)ᶜ)).Connected) →
    HasCompleteMinor J 6

theorem main : H1 → H2 → OMA.R_opg_forcing_a_k_6_minor_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 T _ _ J _
  by_cases h : Fintype.card T ≤ 10
  · exact h1 T J h
  · exact h2 T J (Nat.lt_of_not_ge h)

end OMA.R_opg_forcing_a_k_6_minor_R1_H1_R1_H1_R1_H1_R1
