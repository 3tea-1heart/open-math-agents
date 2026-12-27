import OMAReductions.R_Erdos64_erdos_64_R3_H2_R3_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R3_H2_R1_H2_R1

open SimpleGraph
open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V), Fintype.card V ≤ 10 → G.degree r = 2 → (∀ x, x ≠ r → 3 ≤ G.degree x) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∃ (c₁ c₂ : G.Walk r r), c₁.IsCycle ∧ c₂.IsCycle ∧ c₁.length % 2 ≠ c₂.length % 2) →
    (∀ (S : Finset V) (u v : V), r ∉ S → u ∈ S → v ∈ S → u ≠ v →
      (∀ a ∈ S, ∀ b, b ∉ S → G.Adj a b → a = u ∨ a = v) →
      2 ≤ (S.filter (G.Adj u)).card → 2 ≤ (S.filter (G.Adj v)).card →
      ∃ (p q : G.Walk u v), p.IsPath ∧ q.IsPath ∧ (∀ z ∈ p.support, z ∈ S) ∧
        (∀ z ∈ q.support, z ∈ S) ∧ p.length % 2 ≠ q.length % 2) →
    (∃ u v : V, ∀ p : G.Walk u v, 4 ≤ p.length) →
    (∃ a b : V, G.Adj a b ∧ a ≠ r ∧ b ≠ r ∧ ∀ z, z ≠ r → G.Adj a z → ¬ G.Adj b z) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/- ### Lemma T (every edge in a triangle forces a power-of-two cycle) -/

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V), 10 < Fintype.card V → G.degree r = 2 → (∀ x, x ≠ r → 3 ≤ G.degree x) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∃ (c₁ c₂ : G.Walk r r), c₁.IsCycle ∧ c₂.IsCycle ∧ c₁.length % 2 ≠ c₂.length % 2) →
    (∀ (S : Finset V) (u v : V), r ∉ S → u ∈ S → v ∈ S → u ≠ v →
      (∀ a ∈ S, ∀ b, b ∉ S → G.Adj a b → a = u ∨ a = v) →
      2 ≤ (S.filter (G.Adj u)).card → 2 ≤ (S.filter (G.Adj v)).card →
      ∃ (p q : G.Walk u v), p.IsPath ∧ q.IsPath ∧ (∀ z ∈ p.support, z ∈ S) ∧
        (∀ z ∈ q.support, z ∈ S) ∧ p.length % 2 ≠ q.length % 2) →
    (∃ u v : V, ∀ p : G.Walk u v, 4 ≤ p.length) →
    (∃ a b : V, G.Adj a b ∧ a ≠ r ∧ b ≠ r ∧ ∀ z, z ≠ r → G.Adj a z → ¬ G.Adj b z) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/- ### Lemma T (every edge in a triangle forces a power-of-two cycle) -/

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R3_H2_R1.H2 := by
  intro h1 h2 V G _ _ r
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G r h
  · exact h2 V G r (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R3_H2_R3_H2_R1_H2_R1
