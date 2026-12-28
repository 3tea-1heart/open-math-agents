import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1_H1_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos128_erdos_128_R2_H3_R1_H1_R1_H2_R1

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2 OMA.R_Erdos128_erdos_128_R2_H3_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (w : Fin 6 → V), Fintype.card V ≤ 10 → 12 ≤ Fintype.card V →
    Even (Fintype.card V) →
    G.Connected →
    (∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z) →
    (∀ c' : G.Coloring (Fin 3),
      ∑ i : Fin 3, {v : V | c v = i}.ncard ^ 2 ≤
        ∑ i : Fin 3, {v : V | c' v = i}.ncard ^ 2) →
    (∀ i : Fin 6, c (w i) = Fin.ofNat 3 i.val) →
    (∀ i : Fin 6, G.Adj (w i) (w (i + 1))) →
    (∀ u : V, {i : Fin 6 | G.Adj u (w i)}.ncard ≤ 2) →
    (∑ i : Fin 6, (G.neighborSet (w i)).ncard ≤ 2 * Fintype.card V) →
    (∃ v : V, 3 * (G.neighborSet v).ncard < Fintype.card V) →
    3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ v : V, Fintype.card V ≤ 25 * (G.neighborSet v).ncard) →
    (∀ u v : V, u ≠ v →
      4 * Fintype.card V ≤ 25 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) + 3) →
    (∀ A : Set V, 37 * Fintype.card V ^ 2 <
      1250 * ((G.induce A).edgeSet.ncard + (G.induce Aᶜ).edgeSet.ncard)) →
    (∀ (c' : G.Coloring (Fin 3)) (i : Fin 3),
      37 * Fintype.card V < 250 * {v : V | c' v = i}.ncard) →
    (∃ a b d e : V, a ≠ d ∧ b ≠ e ∧ G.Adj a b ∧ G.Adj b d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b d e f : V, a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
      d ≠ e ∧ d ≠ f ∧ e ≠ f ∧ G.Adj a b ∧ G.Adj b d ∧ G.Adj d e ∧ G.Adj e f ∧ G.Adj f a) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2 OMA.R_Erdos128_erdos_128_R2_H3_R1

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (w : Fin 6 → V), 10 < Fintype.card V → 12 ≤ Fintype.card V →
    Even (Fintype.card V) →
    G.Connected →
    (∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z) →
    (∀ c' : G.Coloring (Fin 3),
      ∑ i : Fin 3, {v : V | c v = i}.ncard ^ 2 ≤
        ∑ i : Fin 3, {v : V | c' v = i}.ncard ^ 2) →
    (∀ i : Fin 6, c (w i) = Fin.ofNat 3 i.val) →
    (∀ i : Fin 6, G.Adj (w i) (w (i + 1))) →
    (∀ u : V, {i : Fin 6 | G.Adj u (w i)}.ncard ≤ 2) →
    (∑ i : Fin 6, (G.neighborSet (w i)).ncard ≤ 2 * Fintype.card V) →
    (∃ v : V, 3 * (G.neighborSet v).ncard < Fintype.card V) →
    3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ v : V, Fintype.card V ≤ 25 * (G.neighborSet v).ncard) →
    (∀ u v : V, u ≠ v →
      4 * Fintype.card V ≤ 25 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) + 3) →
    (∀ A : Set V, 37 * Fintype.card V ^ 2 <
      1250 * ((G.induce A).edgeSet.ncard + (G.induce Aᶜ).edgeSet.ncard)) →
    (∀ (c' : G.Coloring (Fin 3)) (i : Fin 3),
      37 * Fintype.card V < 250 * {v : V | c' v = i}.ncard) →
    (∃ a b d e : V, a ≠ d ∧ b ≠ e ∧ G.Adj a b ∧ G.Adj b d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b d e f : V, a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
      d ≠ e ∧ d ≠ f ∧ e ≠ f ∧ G.Adj a b ∧ G.Adj b d ∧ G.Adj d e ∧ G.Adj e f ∧ G.Adj f a) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2 OMA.R_Erdos128_erdos_128_R2_H3_R1

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R1_H1_R1.H2 := by
  intro h1 h2 V _ G c w
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G c w h
  · exact h2 V G c w (Nat.lt_of_not_ge h)

end OMA.R_Erdos128_erdos_128_R2_H3_R1_H1_R1_H2_R1
