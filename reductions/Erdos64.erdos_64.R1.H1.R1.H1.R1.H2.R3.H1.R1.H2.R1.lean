import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R1_H2_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (s : V → Bool), Fintype.card V ≤ 10 → (∀ {a b}, G.Adj a b → s a ≠ s b) →
    (∀ x, (G.neighborSet x).ncard = 3) →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 6 ⊑ G) → (¬ cycleGraph 8 ⊑ G) →
    ¬ cycleGraph 10 ⊑ G →
    46 ≤ Fintype.card V →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (s : V → Bool), 10 < Fintype.card V → (∀ {a b}, G.Adj a b → s a ≠ s b) →
    (∀ x, (G.neighborSet x).ncard = 3) →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 6 ⊑ G) → (¬ cycleGraph 8 ⊑ G) →
    ¬ cycleGraph 10 ⊑ G →
    46 ≤ Fintype.card V →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R1.H2 := by
  intro h1 h2 V _ _ G s
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G s h
  · exact h2 V G s (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R1_H2_R1
