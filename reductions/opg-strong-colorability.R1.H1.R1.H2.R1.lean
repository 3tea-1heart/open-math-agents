import OMAReductions.R_opg_strong_colorability_R1_H1_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_strong_colorability_R1_H1_R1_H2_R1

open OMA.S_opg_strong_colorability SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → 3 ≤ G.maxDegree → 2 * G.maxDegree < Fintype.card V → G.Connected →
    ¬ (∃ C : Finset V, C.card ≤ G.maxDegree ∧ ∀ u v : V, G.Adj u v → u ∈ C ∨ v ∈ C) →
    IsStronglyColorable G (2 * G.maxDegree)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → 3 ≤ G.maxDegree → 2 * G.maxDegree < Fintype.card V → G.Connected →
    ¬ (∃ C : Finset V, C.card ≤ G.maxDegree ∧ ∀ u v : V, G.Adj u v → u ∈ C ∨ v ∈ C) →
    IsStronglyColorable G (2 * G.maxDegree)

theorem main : H1 → H2 → OMA.R_opg_strong_colorability_R1_H1_R1.H2 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_strong_colorability_R1_H1_R1_H2_R1
