import OMAReductions.R_opg_jorgensens_conjecture_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_jorgensens_conjecture_R1_H2_R1_H2_R1

open OMA.S_opg_jorgensens_conjecture OMA.R_opg_jorgensens_conjecture_R1 SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → 11 ≤ Fintype.card V → IsKConnected G 6 → ¬ HasK6Minor G → IsApex G

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → 11 ≤ Fintype.card V → IsKConnected G 6 → ¬ HasK6Minor G → IsApex G

theorem main : H1 → H2 → OMA.R_opg_jorgensens_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_jorgensens_conjecture_R1_H2_R1_H2_R1
