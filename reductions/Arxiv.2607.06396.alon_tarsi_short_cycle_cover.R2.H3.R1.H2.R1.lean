import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H3_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H3_R1_H2_R1

open SimpleGraph Finset Arxiv.«2607.06396»
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → (G.IsBridgeless ∧
  (¬ ∃ A B : SimpleGraph V,
    A ≤ G ∧ B ≤ G ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
    A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
    Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = G.edgeFinset) ∧
  2 * #G.edgeFinset < 5 * ((univ.filter fun v => G.degree v ≠ 0).card - 1)) →
  ∀ v : V, G.degree v = 3 →
    ∃ (k : ℕ) (a : Fin k → V) (p : ∀ i, G.Walk v (a i)) (D : Multiset (Cycle G)),
      (∀ i, G.Adj (a i) v) ∧ (∀ i, (p i).IsPath) ∧
      (∀ i, v ∉ (p i).support.tail) ∧ (∀ c ∈ D, v ∉ c.walk.support) ∧
      (∀ i, 1 < (p i).length) ∧
      (∀ e ∈ G.edgeFinset, (∃ c ∈ D, e ∈ c.edges) ∨
        ∃ i, e ∈ (p i).edges ∨ e = s(a i,v)) ∧
      5 * (k + (totalLength D + ∑ i, (p i).length)) ≤ 7 * #G.edgeFinset

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → (G.IsBridgeless ∧
  (¬ ∃ A B : SimpleGraph V,
    A ≤ G ∧ B ≤ G ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
    A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
    Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = G.edgeFinset) ∧
  2 * #G.edgeFinset < 5 * ((univ.filter fun v => G.degree v ≠ 0).card - 1)) →
  ∀ v : V, G.degree v = 3 →
    ∃ (k : ℕ) (a : Fin k → V) (p : ∀ i, G.Walk v (a i)) (D : Multiset (Cycle G)),
      (∀ i, G.Adj (a i) v) ∧ (∀ i, (p i).IsPath) ∧
      (∀ i, v ∉ (p i).support.tail) ∧ (∀ c ∈ D, v ∉ c.walk.support) ∧
      (∀ i, 1 < (p i).length) ∧
      (∀ e ∈ G.edgeFinset, (∃ c ∈ D, e ∈ c.edges) ∨
        ∃ i, e ∈ (p i).edges ∨ e = s(a i,v)) ∧
      5 * (k + (totalLength D + ∑ i, (p i).length)) ≤ 7 * #G.edgeFinset

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H3_R1.H2 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H3_R1_H2_R1
