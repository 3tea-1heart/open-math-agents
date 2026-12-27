import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R2_H2_R2

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R2_H2_R1

open Finset Function
open OMA.S_opg_caccetta_haggkvist_conjecture

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ), Fintype.card V ≤ 10 → 2 ≤ r → (∀ v, ¬ G.Adj v v) → (∀ v, r ≤ outdegree G v) →
    5 * r < Fintype.card V →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ), 10 < Fintype.card V → 2 ≤ r → (∀ v, ¬ G.Adj v v) → (∀ v, r ≤ outdegree G v) →
    5 * r < Fintype.card V →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R2.H2 := by
  intro h1 h2 V _ _ G _ r
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G r h
  · exact h2 V G r (Nat.lt_of_not_ge h)

end OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R2_H2_R1
