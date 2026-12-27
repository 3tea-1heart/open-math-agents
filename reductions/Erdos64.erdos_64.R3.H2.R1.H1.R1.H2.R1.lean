import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H1_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (K : SimpleGraph V) [Fintype V] [DecidableRel K.Adj] (a b : V), Fintype.card V ≤ 10 → K.Adj b a → 3 ≤ K.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, K.Adj x y) →
    (¬ ∃ t, K.Adj a t ∧ K.Adj b t) →
    (∀ x, ({y : V | ∃ f : K ≃g K, s(f b, f a) = s(x, y)} : Set V).ncard ≤ 2) →
    ∃ (k : ℕ) (v : V) (c : K.Walk v v), 2 ≤ k ∧ c.IsCycle ∧
      ((c.length = 2^k ∧ s(b,a) ∉ c.edges) ∨ (c.length + 1 = 2^k ∧ s(b,a) ∈ c.edges))

def H2 : Prop :=
  ∀ (V : Type) (K : SimpleGraph V) [Fintype V] [DecidableRel K.Adj] (a b : V), 10 < Fintype.card V → K.Adj b a → 3 ≤ K.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, K.Adj x y) →
    (¬ ∃ t, K.Adj a t ∧ K.Adj b t) →
    (∀ x, ({y : V | ∃ f : K ≃g K, s(f b, f a) = s(x, y)} : Set V).ncard ≤ 2) →
    ∃ (k : ℕ) (v : V) (c : K.Walk v v), 2 ≤ k ∧ c.IsCycle ∧
      ((c.length = 2^k ∧ s(b,a) ∉ c.edges) ∨ (c.length + 1 = 2^k ∧ s(b,a) ∈ c.edges))

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 V K _ _ a b
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V K a b h
  · exact h2 V K a b (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R1_H2_R1
