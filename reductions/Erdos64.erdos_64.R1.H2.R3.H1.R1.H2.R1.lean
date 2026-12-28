import OMAReductions.R_Erdos64_erdos_64_R1_H2_R3_H1_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R3_H1_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.Connected → (∀ v, G.degree v = 3) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∀ (W : Type) (K : SimpleGraph W) [Fintype W] [DecidableRel K.Adj],
      Nonempty W → (∀ w, K.degree w = 3) → Fintype.card W < Fintype.card V →
      ∃ (k : ℕ) (w : W) (c : K.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], 10 < Fintype.card V → G.Connected → (∀ v, G.degree v = 3) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∀ (W : Type) (K : SimpleGraph W) [Fintype W] [DecidableRel K.Adj],
      Nonempty W → (∀ w, K.degree w = 3) → Fintype.card W < Fintype.card V →
      ∃ (k : ℕ) (w : W) (c : K.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R3_H1_R1.H2 := by
  intro h1 h2 V G _ _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H2_R3_H1_R1_H2_R1
