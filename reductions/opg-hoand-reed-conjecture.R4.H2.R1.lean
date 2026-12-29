import OMAReductions.R_opg_hoand_reed_conjecture_R4

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_hoand_reed_conjecture_R4_H2_R1

open OMA.S_opg_hoand_reed_conjecture

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), Fintype.card V ≤ 10 → 3 ≤ k → k + 1 ≤ Fintype.card V →
    (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), 10 < Fintype.card V → 3 ≤ k → k + 1 ≤ Fintype.card V →
    (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1

theorem main : H1 → H2 → OMA.R_opg_hoand_reed_conjecture_R4.H2 := by
  intro h1 h2 V _ _ G _ k
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G k h
  · exact h2 V G k (Nat.lt_of_not_ge h)

end OMA.R_opg_hoand_reed_conjecture_R4_H2_R1
