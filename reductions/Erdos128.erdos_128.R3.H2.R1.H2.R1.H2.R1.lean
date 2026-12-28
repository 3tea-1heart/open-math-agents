import OMAReductions.R_Erdos128_erdos_128_R3_H2_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos128_erdos_128_R3_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R3

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → G.CliqueFree 3 →
    100 ∣ Fintype.card V → ¬G.Colorable 3 → 1000 ≤ Fintype.card V →
    (∃ a b : V, a ≠ b ∧ G.neighborSet a ⊆ G.neighborSet b ∧
      (G.neighborSet a).ncard = (2*Fintype.card V+23)/25+1 ∧
      ∀ u : V, u ≠ a → (G.neighborSet a).ncard < (G.neighborSet u).ncard) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (↑I : Set V) →
      23*#I+2*Fintype.card V < 25*({x | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v)=v) ∧ ∀ v, G.Adj v (τ v)) →
    (∀ D : Finset V, 24*#D ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard ≤ (Fintype.card V)^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → G.CliqueFree 3 →
    100 ∣ Fintype.card V → ¬G.Colorable 3 → 1000 ≤ Fintype.card V →
    (∃ a b : V, a ≠ b ∧ G.neighborSet a ⊆ G.neighborSet b ∧
      (G.neighborSet a).ncard = (2*Fintype.card V+23)/25+1 ∧
      ∀ u : V, u ≠ a → (G.neighborSet a).ncard < (G.neighborSet u).ncard) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (↑I : Set V) →
      23*#I+2*Fintype.card V < 25*({x | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v)=v) ∧ ∀ v, G.Adj v (τ v)) →
    (∀ D : Finset V, 24*#D ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard ≤ (Fintype.card V)^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Erdos128_erdos_128_R3_H2_R1_H2_R1_H2_R1
