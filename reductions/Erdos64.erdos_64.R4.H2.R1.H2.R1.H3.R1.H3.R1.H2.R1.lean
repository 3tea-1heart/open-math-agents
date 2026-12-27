import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1_H3_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

open SimpleGraph Function Fin.NatCast

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    ¬ G.IsBipartite →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 7 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 9 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    Even (Fintype.card V) →
    66 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    (∃ c d : (cycleGraph 11).Copy G, ∃ v, v ∈ Set.range c ∧ v ∈ Set.range d ∧
      Set.range c ≠ Set.range d) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], 10 < Fintype.card V → G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    ¬ G.IsBipartite →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 7 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 9 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    Even (Fintype.card V) →
    66 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    (∃ c d : (cycleGraph 11).Copy G, ∃ v, v ∈ Set.range c ∧ v ∈ Set.range d ∧
      Set.range c ≠ Set.range d) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 V G _ _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
