import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R1_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V), Fintype.card V ≤ 10 → Disjoint A B →
    A ∪ B = Finset.univ →
    (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) →
    (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) →
    5 ≤ A.card →
    A.card = B.card →
    G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) →
    G.pathCoverNumber = 2 →
    (∀ S : Finset V,
      Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < 2 + S.card) →
    (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b →
      (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).pathCoverNumber < 2) →
    (∀ S ⊆ A, 2 ≤ S.card →
      S.card ≤ (B.filter (fun b => 2 ≤ (S.filter (fun a => G.Adj a b)).card)).card) →
    (∀ T ⊆ B, 2 ≤ T.card →
      T.card ≤ (A.filter (fun a => 2 ≤ (T.filter (fun b => G.Adj b a)).card)).card) →
    (∃ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b ∧ G.degree a + G.degree b < A.card) →
    Fintype.card V + 3 ≤ 2 * G.largestInducedForestSize

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V), 10 < Fintype.card V → Disjoint A B →
    A ∪ B = Finset.univ →
    (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) →
    (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) →
    5 ≤ A.card →
    A.card = B.card →
    G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) →
    G.pathCoverNumber = 2 →
    (∀ S : Finset V,
      Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < 2 + S.card) →
    (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b →
      (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).pathCoverNumber < 2) →
    (∀ S ⊆ A, 2 ≤ S.card →
      S.card ≤ (B.filter (fun b => 2 ≤ (S.filter (fun a => G.Adj a b)).card)).card) →
    (∀ T ⊆ B, 2 ≤ T.card →
      T.card ≤ (A.filter (fun a => 2 ≤ (T.filter (fun b => G.Adj b a)).card)).card) →
    (∃ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b ∧ G.degree a + G.degree b < A.card) →
    Fintype.card V + 3 ≤ 2 * G.largestInducedForestSize

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R1.H1 := by
  intro h1 h2 V _ _ G _ A B
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G A B h
  · exact h2 V G A B (Nat.lt_of_not_ge h)

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R1_H1_R1
