import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Finset SimpleGraph
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1 (four_matchings)

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.IsBridgeless → (∃ v, Odd (G.degree v)) → (∀ v, G.degree v ≤ 3) → (∀ v, G.degree v ≠ 2) → (∀ v, G.degree v ≠ 0) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    (¬ ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      15 * Arxiv.«2607.06396».totalLength D ≤ #G.edgeFinset) →
    (¬ ((∀ v, G.degree v = 3) ∧ ∃ M : Fin 4 → Finset (Sym2 V), (∀ i, M i ⊆ G.edgeFinset) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card = 1) ∧ (∀ e ∈ G.edgeFinset, ∃ i, e ∈ M i))) →
    (¬ ((∀ v, G.degree v = 3) ∧ (∃ (p q : V) (M : Fin 3 → Finset (Sym2 V)), G.Adj p q ∧ (∃ c : Cycle G, s(p, q) ∈ c.edges ∧
      15 * c.length ≤ #G.edgeFinset + 20) ∧ (∀ x, G.Adj p x → G.Adj q x → False) ∧
      (∀ i, M i ⊆ G.edgeFinset) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card ≤ 1) ∧ (∀ i, ∀ e ∈ M i, p ∉ e ∧ q ∉ e) ∧
      (∀ e ∈ G.edgeFinset, p ∉ e → q ∉ e → ∃ i, e ∈ M i)))) →
    (¬ ((∀ v, G.degree v = 3) ∧ (∃ (p q : V) (M : Fin 3 → Finset (Sym2 V)), G.Adj p q ∧ (∀ x, G.Adj p x → G.Adj q x → False) ∧
      (∀ i, M i ⊆ G.edgeFinset) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card ≤ 1) ∧ (∀ i, ∀ e ∈ M i, p ∉ e ∧ q ∉ e) ∧
      (∀ e ∈ G.edgeFinset, p ∉ e → q ∉ e → ∃ i, e ∈ M i)))) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → G.IsBridgeless → (∃ v, Odd (G.degree v)) → (∀ v, G.degree v ≤ 3) → (∀ v, G.degree v ≠ 2) → (∀ v, G.degree v ≠ 0) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    (¬ ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      15 * Arxiv.«2607.06396».totalLength D ≤ #G.edgeFinset) →
    (¬ ((∀ v, G.degree v = 3) ∧ ∃ M : Fin 4 → Finset (Sym2 V), (∀ i, M i ⊆ G.edgeFinset) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card = 1) ∧ (∀ e ∈ G.edgeFinset, ∃ i, e ∈ M i))) →
    (¬ ((∀ v, G.degree v = 3) ∧ (∃ (p q : V) (M : Fin 3 → Finset (Sym2 V)), G.Adj p q ∧ (∃ c : Cycle G, s(p, q) ∈ c.edges ∧
      15 * c.length ≤ #G.edgeFinset + 20) ∧ (∀ x, G.Adj p x → G.Adj q x → False) ∧
      (∀ i, M i ⊆ G.edgeFinset) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card ≤ 1) ∧ (∀ i, ∀ e ∈ M i, p ∉ e ∧ q ∉ e) ∧
      (∀ e ∈ G.edgeFinset, p ∉ e → q ∉ e → ∃ i, e ∈ M i)))) →
    (¬ ((∀ v, G.degree v = 3) ∧ (∃ (p q : V) (M : Fin 3 → Finset (Sym2 V)), G.Adj p q ∧ (∀ x, G.Adj p x → G.Adj q x → False) ∧
      (∀ i, M i ⊆ G.edgeFinset) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card ≤ 1) ∧ (∀ i, ∀ e ∈ M i, p ∉ e ∧ q ∉ e) ∧
      (∀ e ∈ G.edgeFinset, p ∉ e → q ∉ e → ∃ i, e ∈ M i)))) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
