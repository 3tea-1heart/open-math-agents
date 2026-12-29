import OMAReductions.R_wp_overfull_conjecture_R2

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_wp_overfull_conjecture_R2_H2_R1

open OMA.S_wp_overfull_conjecture SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → 3 ≤ Fintype.card V → 3 ≤ G.maxDegree →
    Fintype.card V < 3 * G.maxDegree →
      (IsClassTwo G ↔ ∃ S : G.Subgraph, IsOverfull S ∧ subMaxDegree S = G.maxDegree)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → 3 ≤ Fintype.card V → 3 ≤ G.maxDegree →
    Fintype.card V < 3 * G.maxDegree →
      (IsClassTwo G ↔ ∃ S : G.Subgraph, IsOverfull S ∧ subMaxDegree S = G.maxDegree)

theorem main : H1 → H2 → OMA.R_wp_overfull_conjecture_R2.H2 := by
  intro h1 h2 V _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_wp_overfull_conjecture_R2_H2_R1
