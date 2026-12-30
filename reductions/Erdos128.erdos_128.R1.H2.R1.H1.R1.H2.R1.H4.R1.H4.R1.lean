import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R1_H4_R1

/-!
Split H4 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1

open Finset SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → G.CliqueFree 3 → 12 ≤ Fintype.card V →
    934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V) →
    10 * Fintype.card V * G.edgeSet.ncard <
      6 * (∑ v, (G.neighborSet v).ncard ^ 2) + Fintype.card V ^ 3 →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (Fintype.card V - 1 - (G.neighborSet v).ncard) * (Fintype.card V - 2 * (G.neighborSet v).ncard)) →
    (∃ v : V, 200 * (G.neighborSet v).ncard < 63 * Fintype.card V) →
    (∃ u v : V, G.Adj u v ∧ Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) →
    (∃ u' v' : V, G.Adj u' v' ∧ 2 * ((G.neighborSet u').ncard + (G.neighborSet v').ncard) < Fintype.card V) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      Fintype.card V ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → G.CliqueFree 3 → 12 ≤ Fintype.card V →
    934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V) →
    10 * Fintype.card V * G.edgeSet.ncard <
      6 * (∑ v, (G.neighborSet v).ncard ^ 2) + Fintype.card V ^ 3 →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (Fintype.card V - 1 - (G.neighborSet v).ncard) * (Fintype.card V - 2 * (G.neighborSet v).ncard)) →
    (∃ v : V, 200 * (G.neighborSet v).ncard < 63 * Fintype.card V) →
    (∃ u v : V, G.Adj u v ∧ Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) →
    (∃ u' v' : V, G.Adj u' v' ∧ 2 * ((G.neighborSet u').ncard + (G.neighborSet v').ncard) < Fintype.card V) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      Fintype.card V ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
