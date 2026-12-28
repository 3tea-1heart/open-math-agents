import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H2_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H1_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V), Fintype.card V ≤ 10 → G.degree r = 2 → (∀ x, x ≠ r → 3 ≤ G.degree x) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) →
    (∀ x, G.Adj r x → G.degree x = 3) →
    (∀ w, w ≠ r → ∃ x, G.Adj w x ∧ G.degree x = 3) →
    (∀ x, x ≠ r → G.degree x = 3) →
    Odd (Fintype.card V) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V), 10 < Fintype.card V → G.degree r = 2 → (∀ x, x ≠ r → 3 ≤ G.degree x) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) →
    (∀ x, G.Adj r x → G.degree x = 3) →
    (∀ w, w ≠ r → ∃ x, G.Adj w x ∧ G.degree x = 3) →
    (∀ x, x ≠ r → G.degree x = 3) →
    Odd (Fintype.card V) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1.H1 := by
  intro h1 h2 V G _ _ r
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G r h
  · exact h2 V G r (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H1_R1
