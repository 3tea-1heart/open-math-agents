import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R2

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R2_H1_R1

open SimpleGraph
open OMA.R_Erdos64_erdos_64_R3_H1_R2

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], Fintype.card V ≤ 10 → 3 ≤ G.minDegree →
    (∀ (z : V) (a b : {x : V // x ≠ z}),
      (G.induce {x : V | x ≠ z}).Reachable a b) →
    (∀ a b, G.Adj a b → ¬ ∃ x, G.Adj a x ∧ G.Adj b x) →
    (∀ a b, G.Adj a b → ∃ (k : ℕ) (p : G.Walk a b),
      2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) →
    (∀ a b (k : ℕ), G.Adj a b → 1 ≤ k → ∀ (p q : G.Walk a b),
      p.IsPath → q.IsPath → p.length = 2 ^ k → q.length = 2 ^ k →
      ∃ x, x ∈ p.support ∧ x ∈ q.support ∧ x ≠ a ∧ x ≠ b) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], 10 < Fintype.card V → 3 ≤ G.minDegree →
    (∀ (z : V) (a b : {x : V // x ≠ z}),
      (G.induce {x : V | x ≠ z}).Reachable a b) →
    (∀ a b, G.Adj a b → ¬ ∃ x, G.Adj a x ∧ G.Adj b x) →
    (∀ a b, G.Adj a b → ∃ (k : ℕ) (p : G.Walk a b),
      2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) →
    (∀ a b (k : ℕ), G.Adj a b → 1 ≤ k → ∀ (p q : G.Walk a b),
      p.IsPath → q.IsPath → p.length = 2 ^ k → q.length = 2 ^ k →
      ∃ x, x ∈ p.support ∧ x ∈ q.support ∧ x ≠ a ∧ x ≠ b) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R2.H1 := by
  intro h1 h2 V G _ _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R2_H1_R1
