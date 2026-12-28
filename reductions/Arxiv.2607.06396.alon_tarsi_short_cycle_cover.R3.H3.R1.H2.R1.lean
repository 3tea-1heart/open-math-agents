import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H3_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H3_R1_H2_R1

open Finset SimpleGraph Arxiv.«2607.06396»

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.IsBridgeless →
    (∀ v, G.degree v = 3) →
    (¬ ((∀ a (p : G.Walk a a), p.IsCycle → 5 ≤ p.length) ∧
    (∀ S : Finset V,
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ S) →
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∉ S) →
      5 ≤ (G.edgeFinset.filter (fun e =>
        ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v))).card) ∧
    (∃ F : SimpleGraph V, F ≤ G ∧
      (∀ v : V, Nat.card {u : V // F.Adj v u} = 2) ∧
      Nat.card {D : F.ConnectedComponent //
        Odd (Nat.card {v : V // F.connectedComponentMk v = D})} = 2))) →
    (¬ (∃ A B D : Finset (Sym2 V), A ∪ B ∪ D = G.edgeFinset ∧
    Disjoint A B ∧ Disjoint A D ∧ Disjoint B D ∧
    (∀ v, Even ((A ∪ B).filter (v ∈ ·)).card) ∧
    (∀ v, Even ((A ∪ D).filter (v ∈ ·)).card) ∧
    (∀ v, Even ((B ∪ D).filter (v ∈ ·)).card))) →
    (¬ (∀ a (p : G.Walk a a), p.IsCycle → 17 ≤ p.length)) →
    (∀ (V' : Type) [Fintype V'] [DecidableEq V'] (G' : SimpleGraph V')
      [DecidableRel G'.Adj], Fintype.card V' < Fintype.card V →
      G'.IsBridgeless → ∃ C : Multiset (SimpleGraph.Cycle G'), IsCycleCover G' C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G'.edgeFinset.card) →
    ∃ C : Multiset (SimpleGraph.Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → G.IsBridgeless →
    (∀ v, G.degree v = 3) →
    (¬ ((∀ a (p : G.Walk a a), p.IsCycle → 5 ≤ p.length) ∧
    (∀ S : Finset V,
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ S) →
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∉ S) →
      5 ≤ (G.edgeFinset.filter (fun e =>
        ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v))).card) ∧
    (∃ F : SimpleGraph V, F ≤ G ∧
      (∀ v : V, Nat.card {u : V // F.Adj v u} = 2) ∧
      Nat.card {D : F.ConnectedComponent //
        Odd (Nat.card {v : V // F.connectedComponentMk v = D})} = 2))) →
    (¬ (∃ A B D : Finset (Sym2 V), A ∪ B ∪ D = G.edgeFinset ∧
    Disjoint A B ∧ Disjoint A D ∧ Disjoint B D ∧
    (∀ v, Even ((A ∪ B).filter (v ∈ ·)).card) ∧
    (∀ v, Even ((A ∪ D).filter (v ∈ ·)).card) ∧
    (∀ v, Even ((B ∪ D).filter (v ∈ ·)).card))) →
    (¬ (∀ a (p : G.Walk a a), p.IsCycle → 17 ≤ p.length)) →
    (∀ (V' : Type) [Fintype V'] [DecidableEq V'] (G' : SimpleGraph V')
      [DecidableRel G'.Adj], Fintype.card V' < Fintype.card V →
      G'.IsBridgeless → ∃ C : Multiset (SimpleGraph.Cycle G'), IsCycleCover G' C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G'.edgeFinset.card) →
    ∃ C : Multiset (SimpleGraph.Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H3_R1.H2 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H3_R1_H2_R1
