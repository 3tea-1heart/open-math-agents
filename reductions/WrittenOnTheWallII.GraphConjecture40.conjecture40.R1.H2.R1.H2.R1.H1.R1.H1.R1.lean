import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1_H2_R1_H1_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), Fintype.card V ≤ 10 → 3 ≤ Fintype.card V →
    G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) →
    ¬ G.IsBipartite →
    G.pathCoverNumber ≤ 2 →
    (∀ S : Finset V, Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < 2 + S.card) →
    G.largestInducedBipartiteSubgraphSize + 2 = 2 * G.largestInducedForestSize →
    (∀ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      A.card + 1 ≤ G.largestInducedForestSize) →
    (∀ B : Finset V, (G.induce (B : Set V)).IsBipartite →
      B.card = G.largestInducedBipartiteSubgraphSize →
      (G.induce (B : Set V)).pathCoverNumber ≤ 1 ∧
      2 < (G.induce ((Bᶜ : Finset V) : Set V)).pathCoverNumber ∧
      ∀ X Y : Finset V, Disjoint X Y → X ∪ Y = B →
        (∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) → (∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b) →
        ∃ x ∈ X, ∃ y ∈ Y, ¬ G.Adj x y) →
    (∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) →
      (G.induce (S : Set V)ᶜ).Connected) →
    (∀ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      A.card + 1 = G.largestInducedForestSize →
      (∀ x y : V, x ∉ A → y ∉ A → x ≠ y → ¬ G.Adj x y →
        ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b) ∧
      (∀ x y : V, x ∉ A → y ∉ A → G.Adj x y →
        ∃ a ∈ A, G.Adj x a ∧ G.Adj y a) ∧
      (∀ I : Finset V, Disjoint A I → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → 2 ≤ I.card →
        I.card ≤ Set.ncard {a : V | a ∈ A ∧ 2 ≤ Set.ncard {u : V | u ∈ I ∧ G.Adj a u}}) ∧
      (∀ U : Finset V, Disjoint A U → (∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v) →
        Set.ncard {a : V | a ∈ A ∧ ∃ u ∈ U, G.Adj a u} = U.card →
        ∀ d ∈ A, (∃ u ∈ U, G.Adj d u) →
        ∀ w : V, w ∉ A → w ∉ U → (∀ u ∈ U, ¬ G.Adj w u) → G.Adj d w)) →
    G.pathCoverNumber ≤ 1

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), 10 < Fintype.card V → 3 ≤ Fintype.card V →
    G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) →
    ¬ G.IsBipartite →
    G.pathCoverNumber ≤ 2 →
    (∀ S : Finset V, Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < 2 + S.card) →
    G.largestInducedBipartiteSubgraphSize + 2 = 2 * G.largestInducedForestSize →
    (∀ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      A.card + 1 ≤ G.largestInducedForestSize) →
    (∀ B : Finset V, (G.induce (B : Set V)).IsBipartite →
      B.card = G.largestInducedBipartiteSubgraphSize →
      (G.induce (B : Set V)).pathCoverNumber ≤ 1 ∧
      2 < (G.induce ((Bᶜ : Finset V) : Set V)).pathCoverNumber ∧
      ∀ X Y : Finset V, Disjoint X Y → X ∪ Y = B →
        (∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) → (∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b) →
        ∃ x ∈ X, ∃ y ∈ Y, ¬ G.Adj x y) →
    (∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) →
      (G.induce (S : Set V)ᶜ).Connected) →
    (∀ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      A.card + 1 = G.largestInducedForestSize →
      (∀ x y : V, x ∉ A → y ∉ A → x ≠ y → ¬ G.Adj x y →
        ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b) ∧
      (∀ x y : V, x ∉ A → y ∉ A → G.Adj x y →
        ∃ a ∈ A, G.Adj x a ∧ G.Adj y a) ∧
      (∀ I : Finset V, Disjoint A I → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → 2 ≤ I.card →
        I.card ≤ Set.ncard {a : V | a ∈ A ∧ 2 ≤ Set.ncard {u : V | u ∈ I ∧ G.Adj a u}}) ∧
      (∀ U : Finset V, Disjoint A U → (∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v) →
        Set.ncard {a : V | a ∈ A ∧ ∃ u ∈ U, G.Adj a u} = U.card →
        ∀ d ∈ A, (∃ u ∈ U, G.Adj d u) →
        ∀ w : V, w ∉ A → w ∉ U → (∀ u ∈ U, ¬ G.Adj w u) → G.Adj d w)) →
    G.pathCoverNumber ≤ 1

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 V _ _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1_H2_R1_H1_R1_H1_R1
