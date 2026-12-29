import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V), Fintype.card V ≤ 10 → G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c) →
    (∀ k : ℕ, 2 ≤ k → ∀ c : (cycleGraph (2^k)).Copy G, r ∈ Set.range c) →
    (∃ a x b : V, G.Adj r a ∧ G.Adj a x ∧ G.Adj x b ∧ G.Adj b r ∧ a ≠ b ∧ r ≠ x) →
    7 ≤ Fintype.card V →
    ∀ a x b : V, G.Adj r a → G.Adj a x → G.Adj x b → G.Adj b r → a ≠ b → r ≠ x →
    (∀ a2 x2 b2 : V, G.Adj r a2 → G.Adj a2 x2 → G.Adj x2 b2 → G.Adj b2 r → a2 ≠ b2 → r ≠ x2 →
      x2 = x ∧ ((a2 = a ∧ b2 = b) ∨ (a2 = b ∧ b2 = a))) →
    ∃ (n k : ℕ) (c : (cycleGraph n).Copy G),
      3 ≤ n ∧ 2 ≤ k ∧ r ∈ Set.range c ∧ (n+1=2^k ∨ n+2=2^k)

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V), 10 < Fintype.card V → G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c) →
    (∀ k : ℕ, 2 ≤ k → ∀ c : (cycleGraph (2^k)).Copy G, r ∈ Set.range c) →
    (∃ a x b : V, G.Adj r a ∧ G.Adj a x ∧ G.Adj x b ∧ G.Adj b r ∧ a ≠ b ∧ r ≠ x) →
    7 ≤ Fintype.card V →
    ∀ a x b : V, G.Adj r a → G.Adj a x → G.Adj x b → G.Adj b r → a ≠ b → r ≠ x →
    (∀ a2 x2 b2 : V, G.Adj r a2 → G.Adj a2 x2 → G.Adj x2 b2 → G.Adj b2 r → a2 ≠ b2 → r ≠ x2 →
      x2 = x ∧ ((a2 = a ∧ b2 = b) ∨ (a2 = b ∧ b2 = a))) →
    ∃ (n k : ℕ) (c : (cycleGraph n).Copy G),
      3 ≤ n ∧ 2 ≤ k ∧ r ∈ Set.range c ∧ (n+1=2^k ∨ n+2=2^k)

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 V G _ _ r
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G r h
  · exact h2 V G r (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1
