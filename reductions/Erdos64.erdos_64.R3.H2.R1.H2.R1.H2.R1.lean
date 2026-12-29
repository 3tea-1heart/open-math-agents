import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R1_H2_R1_H2_R1

open SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (a b : V), Fintype.card V ≤ 10 → G.Adj b a → (∀ x, 2 ≤ G.degree x) → (∀ x, x ≠ a → x ≠ b → 3 ≤ G.degree x) →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, (G).Adj x y) →
    (∀ S : Finset V, S.Nonempty → ∃ x ∈ S, (S.filter (fun y => (G).Adj x y)).card ≤ 3) →
    (∃ S : Finset V, S.Nonempty ∧ ∀ x ∈ S, 3 ≤ (S.filter (G.Adj x)).card) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧
      (c.length = 2^k ∨ (c.length + 1 = 2^k ∧ s(b,a) ∈ c.edges))

variable {V : Type} [Fintype V]

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (a b : V), 10 < Fintype.card V → G.Adj b a → (∀ x, 2 ≤ G.degree x) → (∀ x, x ≠ a → x ≠ b → 3 ≤ G.degree x) →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, (G).Adj x y) →
    (∀ S : Finset V, S.Nonempty → ∃ x ∈ S, (S.filter (fun y => (G).Adj x y)).card ≤ 3) →
    (∃ S : Finset V, S.Nonempty ∧ ∀ x ∈ S, 3 ≤ (S.filter (G.Adj x)).card) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧
      (c.length = 2^k ∨ (c.length + 1 = 2^k ∧ s(b,a) ∈ c.edges))

variable {V : Type} [Fintype V]

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 V G _ _ a b
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G a b h
  · exact h2 V G a b (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R3_H2_R1_H2_R1_H2_R1
