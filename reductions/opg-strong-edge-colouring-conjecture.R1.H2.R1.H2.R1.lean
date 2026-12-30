import OMAReductions.R_opg_strong_edge_colouring_conjecture_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R1_H2_R1

open OMA.S_opg_strong_edge_colouring_conjecture

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → 4 ≤ G.maxDegree →
    ¬ (∃ side : V → Bool, (∀ u v : V, G.Adj u v → side u ≠ side v) ∧
      ∀ v : V, side v = false → G.degree v ≤ 2) →
    ∃ (m : ℕ) (c : G.edgeSet → Fin m), IsStrongEdgeColouring G c ∧
      (Even G.maxDegree → 4 * m ≤ 5 * G.maxDegree ^ 2) ∧
      (Odd G.maxDegree → 4 * m + 2 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 1)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → 4 ≤ G.maxDegree →
    ¬ (∃ side : V → Bool, (∀ u v : V, G.Adj u v → side u ≠ side v) ∧
      ∀ v : V, side v = false → G.degree v ≤ 2) →
    ∃ (m : ℕ) (c : G.edgeSet → Fin m), IsStrongEdgeColouring G c ∧
      (Even G.maxDegree → 4 * m ≤ 5 * G.maxDegree ^ 2) ∧
      (Odd G.maxDegree → 4 * m + 2 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 1)

theorem main : H1 → H2 → OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 V _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R1_H2_R1
