import OMAReductions.R_Erdos64_erdos_64_R3_H1_R1_H1_R3

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R3_H2_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], Fintype.card V ≤ 10 → 3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∃ x, G.degree x = 3 ∧ ∀ y, G.Adj x y → 3 < G.degree y) →
    (∀ x, G.degree x = 3 → (∀ y, G.Adj x y → 3 < G.degree y) →
      ∃ (z : V) (S : Set V), z ≠ x ∧ S.Nonempty ∧ x ∉ S ∧ z ∉ S ∧
        (∃ b, b ≠ x ∧ b ≠ z ∧ b ∉ S) ∧
        (∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S ∨ b = x ∨ b = z) ∧
        ((G.neighborFinset x).filter (· ∈ S)).card = 1 ∧
        ((G.neighborFinset z).filter (· ∈ S)).card = 2) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], 10 < Fintype.card V → 3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∃ x, G.degree x = 3 ∧ ∀ y, G.Adj x y → 3 < G.degree y) →
    (∀ x, G.degree x = 3 → (∀ y, G.Adj x y → 3 < G.degree y) →
      ∃ (z : V) (S : Set V), z ≠ x ∧ S.Nonempty ∧ x ∉ S ∧ z ∉ S ∧
        (∃ b, b ≠ x ∧ b ≠ z ∧ b ∉ S) ∧
        (∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S ∨ b = x ∨ b = z) ∧
        ((G.neighborFinset x).filter (· ∈ S)).card = 1 ∧
        ((G.neighborFinset z).filter (· ∈ S)).card = 2) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R3.H2 := by
  intro h1 h2 V G _ _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R3_H2_R1
