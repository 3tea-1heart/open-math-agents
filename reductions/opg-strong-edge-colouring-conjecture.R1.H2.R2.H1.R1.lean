import OMAReductions.R_opg_strong_edge_colouring_conjecture_R1_H2_R2

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R2_H1_R1

open OMA.S_opg_strong_edge_colouring_conjecture SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.maxDegree = 4 →
    (∀ A B : Set V, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
      G.IsClique (A ∪ B)ᶜ → (A ∩ G.support).Nonempty → (B ∩ G.support).Nonempty → False) →
    (∃ T : Finset (Sym2 V), T ⊆ G.edgeFinset ∧
      (∀ v ∈ G.support, ∃ w, s(v,w) ∈ T) ∧
      ∀ v w, s(v,w) ∈ T →
        20 ≤ (T ∩ (((G.neighborFinset v).erase w ∪ (G.neighborFinset w).erase v).biUnion
          (fun y => G.incidenceFinset y))).card) →
    ∃ c : G.edgeSet → Fin 20, IsStrongEdgeColouring G c

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → G.maxDegree = 4 →
    (∀ A B : Set V, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
      G.IsClique (A ∪ B)ᶜ → (A ∩ G.support).Nonempty → (B ∩ G.support).Nonempty → False) →
    (∃ T : Finset (Sym2 V), T ⊆ G.edgeFinset ∧
      (∀ v ∈ G.support, ∃ w, s(v,w) ∈ T) ∧
      ∀ v w, s(v,w) ∈ T →
        20 ≤ (T ∩ (((G.neighborFinset v).erase w ∪ (G.neighborFinset w).erase v).biUnion
          (fun y => G.incidenceFinset y))).card) →
    ∃ c : G.edgeSet → Fin 20, IsStrongEdgeColouring G c

theorem main : H1 → H2 → OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R2_H1_R1
