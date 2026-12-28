import OMAReductions.R_opg_acyclic_edge_coloring_R1_H2_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_acyclic_edge_coloring_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.Connected → 5 ≤ G.maxDegree → 6 ≤ Fintype.card V →
    G.IsBipartite → (∃ (x : V) (p : G.Walk x x), p.IsCycle) →
    ∃ c : Sym2 V → Fin (G.maxDegree + 2),
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → G.Connected → 5 ≤ G.maxDegree → 6 ≤ Fintype.card V →
    G.IsBipartite → (∃ (x : V) (p : G.Walk x x), p.IsCycle) →
    ∃ c : Sym2 V → Fin (G.maxDegree + 2),
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

theorem main : H1 → H2 → OMA.R_opg_acyclic_edge_coloring_R1_H2_R1.H1 := by
  intro h1 h2 V _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_acyclic_edge_coloring_R1_H2_R1_H1_R1
