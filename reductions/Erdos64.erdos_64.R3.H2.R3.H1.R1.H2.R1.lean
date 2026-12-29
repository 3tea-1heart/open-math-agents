import OMAReductions.R_Erdos64_erdos_64_R3_H2_R3_H1_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], Fintype.card V ≤ 10 → 3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∃ a b, G.Adj a b ∧ 3 < G.degree a ∧ 3 < G.degree b) →
    (∀ (T : Finset V) (r : V), (∃ x ∈ T, x ≠ r) → (∀ x ∈ T, 3 < G.degree x) →
      ∃ x ∈ T, x ≠ r ∧ (T.filter (G.Adj x)).card ≤ 2) →
    (∀ a b, G.Adj a b → 3 < G.degree a → 3 < G.degree b →
      ∃ z : V, ∃ S : Set V, z ∈ S ∧
        ((a ∈ S ∧ a ≠ z ∧ b ∉ S) ∨ (b ∈ S ∧ b ≠ z ∧ a ∉ S)) ∧
        ∀ x ∈ S, x ≠ z → ∀ y ∉ S, G.Adj x y → s(x, y) = s(a, b)) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], 10 < Fintype.card V → 3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∃ a b, G.Adj a b ∧ 3 < G.degree a ∧ 3 < G.degree b) →
    (∀ (T : Finset V) (r : V), (∃ x ∈ T, x ≠ r) → (∀ x ∈ T, 3 < G.degree x) →
      ∃ x ∈ T, x ≠ r ∧ (T.filter (G.Adj x)).card ≤ 2) →
    (∀ a b, G.Adj a b → 3 < G.degree a → 3 < G.degree b →
      ∃ z : V, ∃ S : Set V, z ∈ S ∧
        ((a ∈ S ∧ a ≠ z ∧ b ∉ S) ∨ (b ∈ S ∧ b ≠ z ∧ a ∉ S)) ∧
        ∀ x ∈ S, x ≠ z → ∀ y ∉ S, G.Adj x y → s(x, y) = s(a, b)) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1.H2 := by
  intro h1 h2 V G _ _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H2_R1
