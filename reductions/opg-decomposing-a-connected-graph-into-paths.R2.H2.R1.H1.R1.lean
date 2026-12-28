import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2_H2_R1

/-!
Split H1 at Fintype.card X = 10.
-/

namespace OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H2_R1_H1_R1

open SimpleGraph OMA.S_opg_decomposing_a_connected_graph_into_paths
open scoped Sym2

def H1 : Prop :=
  ∀ (X : Type) [Fintype X] (J : SimpleGraph X), Fintype.card X ≤ 10 → J.Connected →
    ∃ (P : List (Σ u v, J.Path u v)) (C : List (Σ u, {w : J.Walk u u // w.IsCycle})),
      2 * (P.length + C.length) ≤ Fintype.card X + 1 ∧
      ((P.flatMap (fun p => p.2.2.val.edges) ++ C.flatMap (fun c => c.2.val.edges) : List _) :
        Multiset _) = J.edgeSet.toFinite.toFinset.val

def H2 : Prop :=
  ∀ (X : Type) [Fintype X] (J : SimpleGraph X), 10 < Fintype.card X → J.Connected →
    ∃ (P : List (Σ u v, J.Path u v)) (C : List (Σ u, {w : J.Walk u u // w.IsCycle})),
      2 * (P.length + C.length) ≤ Fintype.card X + 1 ∧
      ((P.flatMap (fun p => p.2.2.val.edges) ++ C.flatMap (fun c => c.2.val.edges) : List _) :
        Multiset _) = J.edgeSet.toFinite.toFinset.val

theorem main : H1 → H2 → OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H2_R1.H1 := by
  intro h1 h2 X _ J
  by_cases h : Fintype.card X ≤ 10
  · exact h1 X J h
  · exact h2 X J (Nat.lt_of_not_ge h)

end OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H2_R1_H1_R1
