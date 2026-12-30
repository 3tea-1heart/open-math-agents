import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V), Fintype.card V ≤ 10 → G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c) →
    (∀ c : (cycleGraph 4).Copy G, r ∈ Set.range c) →
    (∃ z : V, z ≠ r ∧ ∀ v, G.Adj r v ↔ G.Adj z v) →
    8 ≤ Fintype.card V →
    ∀ z : V, z ≠ r → (∀ v, G.Adj r v ↔ G.Adj z v) →
    (∀ k : ℕ, 3 ≤ k → ¬ cycleGraph (2^k) ⊑ G) →
    ∃ (n k : ℕ) (c : (cycleGraph n).Copy G),
      3 ≤ n ∧ 2 ≤ k ∧ r ∈ Set.range c ∧ (n+1=2^k ∨ n+2=2^k)

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V), 10 < Fintype.card V → G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c) →
    (∀ c : (cycleGraph 4).Copy G, r ∈ Set.range c) →
    (∃ z : V, z ≠ r ∧ ∀ v, G.Adj r v ↔ G.Adj z v) →
    8 ≤ Fintype.card V →
    ∀ z : V, z ≠ r → (∀ v, G.Adj r v ↔ G.Adj z v) →
    (∀ k : ℕ, 3 ≤ k → ¬ cycleGraph (2^k) ⊑ G) →
    ∃ (n k : ℕ) (c : (cycleGraph n).Copy G),
      3 ≤ n ∧ 2 ≤ k ∧ r ∈ Set.range c ∧ (n+1=2^k ∨ n+2=2^k)

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 V G _ _ r
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G r h
  · exact h2 V G r (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1
