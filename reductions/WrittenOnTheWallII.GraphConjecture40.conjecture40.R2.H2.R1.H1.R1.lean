import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2_H2_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2_H2_R1_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → 3 ≤ Fintype.card V → G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) → ¬ G.IsBipartite →
    G.pathCoverNumber = 2 →
    (∀ S : Finset V, Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < 2 + S.card) →
    (∀ B : Finset V, (G.induce (B : Set V)).IsBipartite →
      B.card = G.largestInducedBipartiteSubgraphSize → (G.induce (B : Set V)).pathCoverNumber = 1) →
    (∀ a b : V, G.Adj a b →
      G.largestInducedForestSize < (G.deleteEdges {s(a, b)}).largestInducedForestSize) →
    (∀ (B X Y : Finset V), B.card = G.largestInducedBipartiteSubgraphSize →
      Disjoint X Y → X ∪ Y = B →
      (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) → (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) →
      X.card = Y.card ∧ G.largestInducedForestSize = X.card + 1 ∧
      (∀ W ⊆ Y, 2 ≤ W.card →
        W.card ≤ (X.filter (fun x => 2 ≤ (W.filter (fun y => G.Adj x y)).card)).card) ∧
      (∀ W ⊆ X, 2 ≤ W.card →
        W.card ≤ (Y.filter (fun y => 2 ≤ (W.filter (fun x => G.Adj y x)).card)).card) ∧
      (∀ o : V, o ∉ B → (G.induce ((({o} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber = 1) ∧
      (∀ o : V, o ∉ B → ∀ y ∈ Y, ¬ G.Adj o y → 2 ≤ (X.filter (fun x => G.Adj o x)).card) ∧
      (∀ o : V, o ∉ B → ∀ x ∈ X, ¬ G.Adj o x → 2 ≤ (Y.filter (fun y => G.Adj o y)).card)) →
    2 + G.largestInducedBipartiteSubgraphSize + 1 ≤ 2 * G.largestInducedForestSize

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → 3 ≤ Fintype.card V → G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) → ¬ G.IsBipartite →
    G.pathCoverNumber = 2 →
    (∀ S : Finset V, Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < 2 + S.card) →
    (∀ B : Finset V, (G.induce (B : Set V)).IsBipartite →
      B.card = G.largestInducedBipartiteSubgraphSize → (G.induce (B : Set V)).pathCoverNumber = 1) →
    (∀ a b : V, G.Adj a b →
      G.largestInducedForestSize < (G.deleteEdges {s(a, b)}).largestInducedForestSize) →
    (∀ (B X Y : Finset V), B.card = G.largestInducedBipartiteSubgraphSize →
      Disjoint X Y → X ∪ Y = B →
      (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) → (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) →
      X.card = Y.card ∧ G.largestInducedForestSize = X.card + 1 ∧
      (∀ W ⊆ Y, 2 ≤ W.card →
        W.card ≤ (X.filter (fun x => 2 ≤ (W.filter (fun y => G.Adj x y)).card)).card) ∧
      (∀ W ⊆ X, 2 ≤ W.card →
        W.card ≤ (Y.filter (fun y => 2 ≤ (W.filter (fun x => G.Adj y x)).card)).card) ∧
      (∀ o : V, o ∉ B → (G.induce ((({o} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber = 1) ∧
      (∀ o : V, o ∉ B → ∀ y ∈ Y, ¬ G.Adj o y → 2 ≤ (X.filter (fun x => G.Adj o x)).card) ∧
      (∀ o : V, o ∉ B → ∀ x ∈ X, ¬ G.Adj o x → 2 ≤ (Y.filter (fun y => G.Adj o y)).card)) →
    2 + G.largestInducedBipartiteSubgraphSize + 1 ≤ 2 * G.largestInducedForestSize

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2_H2_R1.H1 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2_H2_R1_H1_R1
