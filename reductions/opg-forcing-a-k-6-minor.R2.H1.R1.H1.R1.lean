import OMAReductions.R_opg_forcing_a_k_6_minor_R2_H1_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_forcing_a_k_6_minor_R2_H1_R1_H1_R1

open OMA.S_opg_forcing_a_k_6_minor

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → 20 ≤ Fintype.card V → (∀ v, G.degree v = 7) → HasCompleteMinor G 6

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → 20 ≤ Fintype.card V → (∀ v, G.degree v = 7) → HasCompleteMinor G 6

theorem main : H1 → H2 → OMA.R_opg_forcing_a_k_6_minor_R2_H1_R1.H1 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_forcing_a_k_6_minor_R2_H1_R1_H1_R1
