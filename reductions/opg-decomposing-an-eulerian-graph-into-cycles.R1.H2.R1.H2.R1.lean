import OMAReductions.R_opg_decomposing_an_eulerian_graph_into_cycles_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1_H2_R1_H2_R1

open OMA.S_opg_decomposing_an_eulerian_graph_into_cycles

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.Connected → (∀ v, Even (G.degree v)) → 6 ≤ G.maxDegree → 7 ≤ Fintype.card V →
    (∀ v, 2 ≤ G.degree v) → 3 * (Fintype.card V - 1) < 2 * G.edgeFinset.card →
    (∃ c : V, ¬ (G.induce {c}ᶜ).Connected) →
    ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
      (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
      2 * D.card ≤ Fintype.card V - 1

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → G.Connected → (∀ v, Even (G.degree v)) → 6 ≤ G.maxDegree → 7 ≤ Fintype.card V →
    (∀ v, 2 ≤ G.degree v) → 3 * (Fintype.card V - 1) < 2 * G.edgeFinset.card →
    (∃ c : V, ¬ (G.induce {c}ᶜ).Connected) →
    ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
      (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
      2 * D.card ≤ Fintype.card V - 1

theorem main : H1 → H2 → OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1_H2_R1_H2_R1
