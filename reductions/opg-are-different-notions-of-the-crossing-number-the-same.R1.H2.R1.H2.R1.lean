import OMAReductions.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R1_H2_R1

open OMA.S_opg_are_different_notions_of_the_crossing_number_the_same
open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → 0 < pcr G →
    (∀ (z : V) (S : Set V),
      (∃ x ∈ G.support, x ≠ z ∧ x ∈ S) →
      (∃ y ∈ G.support, y ≠ z ∧ y ∉ S) →
      ∃ x y, x ≠ z ∧ y ≠ z ∧ x ∈ S ∧ y ∉ S ∧ G.Adj x y) →
    cr G ≤ pcr G

variable {V : Type} {G A B : SimpleGraph V}

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → 0 < pcr G →
    (∀ (z : V) (S : Set V),
      (∃ x ∈ G.support, x ≠ z ∧ x ∈ S) →
      (∃ y ∈ G.support, y ≠ z ∧ y ∉ S) →
      ∃ x y, x ≠ z ∧ y ≠ z ∧ x ∈ S ∧ y ∉ S ∧ G.Adj x y) →
    cr G ≤ pcr G

variable {V : Type} {G A B : SimpleGraph V}

theorem main : H1 → H2 → OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R1.H2 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R1_H2_R1
