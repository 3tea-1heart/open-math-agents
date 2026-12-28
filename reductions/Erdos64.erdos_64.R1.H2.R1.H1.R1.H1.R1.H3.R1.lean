import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1

/-!
Split H3 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1_H3_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∃ a b x y z, G.Adj a b ∧ G.Adj b x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z a) →
    (∃ a b, G.Adj a b ∧ ¬ ∃ x y z, G.Adj b x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], 10 < Fintype.card V → G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∃ a b x y z, G.Adj a b ∧ G.Adj b x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z a) →
    (∃ a b, G.Adj a b ∧ ¬ ∃ x y z, G.Adj b x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 V G _ _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1_H3_R1
