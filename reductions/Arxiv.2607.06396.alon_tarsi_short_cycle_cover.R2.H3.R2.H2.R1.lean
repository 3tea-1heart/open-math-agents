import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H3_R2

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H3_R2_H2_R1

open Finset SimpleGraph Arxiv.«2607.06396»
open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.IsBridgeless →
    (¬ ∃ A B : SimpleGraph V,
      A ≤ G ∧ B ≤ G ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
      A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
      Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = G.edgeFinset) →
    (∃ S : Finset V, (G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v)).card = 3) →
    2 * #G.edgeFinset < 5 * ((Finset.univ.filter fun v => G.degree v ≠ 0).card - 1) →
    (¬ ∃ S T F D : Finset (Sym2 V),
      S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ F ⊆ G.edgeFinset ∧ D ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ v, Even (F.filter (v ∈ ·)).card) ∧ (∀ v, Even (D.filter (v ∈ ·)).card) ∧
      ((S ∪ T) ∪ F) ∪ D = G.edgeFinset ∧
      5 * (#(D ∩ ((S ∪ T) ∪ F)) + #(F ∩ (S ∪ T)) + min #(S ∩ T) (min #(S \ T) #(T \ S))) ≤ 2 * #G.edgeFinset) →
    (¬ (∃ W : Finset V,
      (G.edgeFinset.filter fun e => ∃ u ∈ W, ∃ v, v ∉ W ∧ e = s(u, v)).card = 3 ∧
      (∃ u ∈ W, ∃ v ∈ W, G.Adj u v) ∧ (∃ u ∉ W, ∃ v ∉ W, G.Adj u v))) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * #G.edgeFinset

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 10 < Fintype.card V → G.IsBridgeless →
    (¬ ∃ A B : SimpleGraph V,
      A ≤ G ∧ B ≤ G ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
      A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
      Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = G.edgeFinset) →
    (∃ S : Finset V, (G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v)).card = 3) →
    2 * #G.edgeFinset < 5 * ((Finset.univ.filter fun v => G.degree v ≠ 0).card - 1) →
    (¬ ∃ S T F D : Finset (Sym2 V),
      S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ F ⊆ G.edgeFinset ∧ D ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ v, Even (F.filter (v ∈ ·)).card) ∧ (∀ v, Even (D.filter (v ∈ ·)).card) ∧
      ((S ∪ T) ∪ F) ∪ D = G.edgeFinset ∧
      5 * (#(D ∩ ((S ∪ T) ∪ F)) + #(F ∩ (S ∪ T)) + min #(S ∩ T) (min #(S \ T) #(T \ S))) ≤ 2 * #G.edgeFinset) →
    (¬ (∃ W : Finset V,
      (G.edgeFinset.filter fun e => ∃ u ∈ W, ∃ v, v ∉ W ∧ e = s(u, v)).card = 3 ∧
      (∃ u ∈ W, ∃ v ∈ W, G.Adj u v) ∧ (∃ u ∉ W, ∃ v ∉ W, G.Adj u v))) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * #G.edgeFinset

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H3_R2.H2 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H3_R2_H2_R1
