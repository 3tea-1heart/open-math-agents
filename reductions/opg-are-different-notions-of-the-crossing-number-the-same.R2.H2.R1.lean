import OMAReductions.R_opg_are_different_notions_of_the_crossing_number_the_same_R2

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R2_H2_R1

open OMA.S_opg_are_different_notions_of_the_crossing_number_the_same

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → (∀ v : V, ∃ w : V, G.Adj v w) → 6 ≤ Fintype.card V → 2 ≤ cr G → cr G = pcr G

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → (∀ v : V, ∃ w : V, G.Adj v w) → 6 ≤ Fintype.card V → 2 ≤ cr G → cr G = pcr G

theorem main : H1 → H2 → OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R2.H2 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R2_H2_R1
