import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H1_R1_H2_R1_H2_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.Connected →
    (∀ x, 3 ≤ G.degree x) →
    (∃ v, 3 < G.degree v) →
    (¬ ∀ x y, ∃ g : G ≃g G, g x = y) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    2 * Fintype.card V < 3 * (Finset.univ.filter (fun x => G.degree x = 3)).card →
    (∀ v, 3 < G.degree v → 2 * G.degree v + 1 ≤ Fintype.card V) →
    17 ≤ Fintype.card V →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], 10 < Fintype.card V → G.Connected →
    (∀ x, 3 ≤ G.degree x) →
    (∃ v, 3 < G.degree v) →
    (¬ ∀ x y, ∃ g : G ≃g G, g x = y) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    2 * Fintype.card V < 3 * (Finset.univ.filter (fun x => G.degree x = 3)).card →
    (∀ v, 3 < G.degree v → 2 * G.degree v + 1 ≤ Fintype.card V) →
    17 ≤ Fintype.card V →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H1_R1_H2_R1.H2 := by
  intro h1 h2 V G _ _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R4_H1_R1_H2_R1_H2_R1
