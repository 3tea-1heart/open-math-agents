import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Finset SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.IsBridgeless → (∃ v, Odd (G.degree v)) → (∀ v, G.degree v ≤ 3) → (∃ v w, v ≠ w ∧ G.degree v = 2 ∧ G.degree w = 2) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    (¬ ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      15 * Arxiv.«2607.06396».totalLength D ≤ #G.edgeFinset) →
    (¬ ∃ (S T : Finset (Sym2 V)) (c : Cycle G), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → e ∈ c.edges) ∧
      15 * c.length ≤ #G.edgeFinset + 20 * #(G.edgeFinset \ (S ∪ T))) →
    (¬ ∃ φ : Sym2 V → Fin 15, ∀ K : Finset (Fin 15), (∀ w, Even (K ∩
      (![{0, 4, 5}, {0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 9}, {5, 10, 13}, {6, 11, 14}, {7, 10, 12}, {8, 11, 13}, {9, 12, 14}] : Fin 10 → Finset (Fin 15)) w).card) →
      ∀ v, Even ((G.edgeFinset.filter (fun e => φ e ∈ K)).filter (v ∈ ·)).card) →
(¬ ∃ (S T J : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      J ⊆ G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ v, Even ((J.filter (v ∈ ·)).card + ((S \ T).filter (v ∈ ·)).card)) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → e ∉ J → ∃ c ∈ D, e ∈ c.edges) ∧
      5 * (#(S ∪ T) + #(J ∩ (S ∪ T)) + 3 * #(J \ (S ∪ T)) + Arxiv.«2607.06396».totalLength D) ≤
        7 * #G.edgeFinset) →
    (∀ v w, G.Adj v w → G.degree v = 2 → G.degree w ≠ 2) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → G.IsBridgeless → (∃ v, Odd (G.degree v)) → (∀ v, G.degree v ≤ 3) → (∃ v w, v ≠ w ∧ G.degree v = 2 ∧ G.degree w = 2) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    (¬ ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      15 * Arxiv.«2607.06396».totalLength D ≤ #G.edgeFinset) →
    (¬ ∃ (S T : Finset (Sym2 V)) (c : Cycle G), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → e ∈ c.edges) ∧
      15 * c.length ≤ #G.edgeFinset + 20 * #(G.edgeFinset \ (S ∪ T))) →
    (¬ ∃ φ : Sym2 V → Fin 15, ∀ K : Finset (Fin 15), (∀ w, Even (K ∩
      (![{0, 4, 5}, {0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 9}, {5, 10, 13}, {6, 11, 14}, {7, 10, 12}, {8, 11, 13}, {9, 12, 14}] : Fin 10 → Finset (Fin 15)) w).card) →
      ∀ v, Even ((G.edgeFinset.filter (fun e => φ e ∈ K)).filter (v ∈ ·)).card) →
(¬ ∃ (S T J : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      J ⊆ G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ v, Even ((J.filter (v ∈ ·)).card + ((S \ T).filter (v ∈ ·)).card)) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → e ∉ J → ∃ c ∈ D, e ∈ c.edges) ∧
      5 * (#(S ∪ T) + #(J ∩ (S ∪ T)) + 3 * #(J \ (S ∪ T)) + Arxiv.«2607.06396».totalLength D) ≤
        7 * #G.edgeFinset) →
    (∀ v w, G.Adj v w → G.degree v = 2 → G.degree w ≠ 2) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
