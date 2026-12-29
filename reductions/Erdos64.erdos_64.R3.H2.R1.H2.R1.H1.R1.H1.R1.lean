import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H2_R1_H1_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph
open scoped Classical
open OMA.R_Erdos64_erdos_64_R3_H2_R1 (degreeTwo_neighbours)

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V), Fintype.card V ≤ 10 → x ≠ y → ¬ G.Adj x y → (∀ t, G.Adj x t → ¬ G.Adj t y) → (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ x → v ≠ y → 3 ≤ G.degree v) →
    (∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 2) →
    (∀ (z : V) (S : Set V), z ∈ S → x ∈ S → y ∈ S → (∃ u ∈ S, u ≠ z) →
      (∃ v, v ∉ S) → ∃ u ∈ S, u ≠ z ∧ ∃ v ∉ S, G.Adj u v) →
    (∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) ∨
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧
        (p.length + 2 = 2^k ∨ p.length + 3 = 2^k)

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V), 10 < Fintype.card V → x ≠ y → ¬ G.Adj x y → (∀ t, G.Adj x t → ¬ G.Adj t y) → (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ x → v ≠ y → 3 ≤ G.degree v) →
    (∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 2) →
    (∀ (z : V) (S : Set V), z ∈ S → x ∈ S → y ∈ S → (∃ u ∈ S, u ≠ z) →
      (∃ v, v ∉ S) → ∃ u ∈ S, u ≠ z ∧ ∃ v ∉ S, G.Adj u v) →
    (∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) ∨
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧
        (p.length + 2 = 2^k ∨ p.length + 3 = 2^k)

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 V G _ _ x y
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G x y h
  · exact h2 V G x y (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R3_H2_R1_H2_R1_H1_R1_H1_R1
