import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1_H2_R1

open Finset
open OMA.S_opg_caccetta_haggkvist_conjecture

def H1 : Prop :=
  ∀ (n r : ℕ), n ≤ 300 → ∀ (G : Digraph (Fin n)) [DecidableRel G.Adj],
    2 ≤ r → 3*r < n →
    (∀ v, ¬ G.Adj v v) → (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ v, outdegree G v = r) →
    (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    ¬ HasDirectedCycleOfLength G 3 →
    ∃ k, k ≤ ⌈(n : ℚ) / (r : ℚ)⌉₊ ∧ HasDirectedCycleOfLength G k

def H2 : Prop :=
  ∀ (n r : ℕ), 300 < n → ∀ (G : Digraph (Fin n)) [DecidableRel G.Adj],
    2 ≤ r → 3*r < n →
    (∀ v, ¬ G.Adj v v) → (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ v, outdegree G v = r) →
    (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    ¬ HasDirectedCycleOfLength G 3 →
    ∃ k, k ≤ ⌈(n : ℚ) / (r : ℚ)⌉₊ ∧ HasDirectedCycleOfLength G k

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 n r
  by_cases h : n ≤ 300
  · exact h1 n r h
  · exact h2 n r (Nat.lt_of_not_ge h)

end OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1_H2_R1
