import OMAReductions.R_opg_behzads_conjecture_R2_H2_R2

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_behzads_conjecture_R2_H2_R2_H1_R1

open OMA.S_opg_behzads_conjecture

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.maxDegree = 6 →
      ∃ (cv : V → Fin (G.maxDegree + 2)) (ce : G.edgeSet → Fin (G.maxDegree + 2)),
        IsTotalColoring G cv ce

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → G.maxDegree = 6 →
      ∃ (cv : V → Fin (G.maxDegree + 2)) (ce : G.edgeSet → Fin (G.maxDegree + 2)),
        IsTotalColoring G cv ce

theorem main : H1 → H2 → OMA.R_opg_behzads_conjecture_R2_H2_R2.H1 := by
  intro h1 h2 V _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_behzads_conjecture_R2_H2_R2_H1_R1
