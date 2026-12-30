import OMAReductions.R_Erdos64_erdos_64_R1_H1_R2

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], Fintype.card V ≤ 10 → Nonempty V → (∀ v, G.degree v = 3) →
    (∀ (A : Set V), 2 ≤ A.ncard → (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      A.ncard + 3 ≤ {v : V | ∃ a ∈ A, G.Adj a v}.ncard) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], 10 < Fintype.card V → Nonempty V → (∀ v, G.degree v = 3) →
    (∀ (A : Set V), 2 ≤ A.ncard → (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      A.ncard + 3 ≤ {v : V | ∃ a ∈ A, G.Adj a v}.ncard) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R2.H2 := by
  intro h1 h2 V G _ _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H1_R2_H2_R1
