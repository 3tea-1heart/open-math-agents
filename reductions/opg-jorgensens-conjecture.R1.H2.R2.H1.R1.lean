import OMAReductions.R_opg_jorgensens_conjecture_R1_H2_R2

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_jorgensens_conjecture_R1_H2_R2_H1_R1

open OMA.S_opg_jorgensens_conjecture

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → 9 ≤ Fintype.card V → IsKConnected G 6 → ¬ HasK6Minor G →
    (∀ v : V, (G.neighborFinset v).card = 6) → IsApex G

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → 9 ≤ Fintype.card V → IsKConnected G 6 → ¬ HasK6Minor G →
    (∀ v : V, (G.neighborFinset v).card = 6) → IsApex G

theorem main : H1 → H2 → OMA.R_opg_jorgensens_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 V _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_jorgensens_conjecture_R1_H2_R2_H1_R1
