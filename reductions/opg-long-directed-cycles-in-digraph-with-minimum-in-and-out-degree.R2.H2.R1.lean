import OMAReductions.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2_H2_R1

open OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (d : ℕ), Fintype.card V ≤ 10 → 1 ≤ d → IsOriented G → IsStrong G →
    (∀ v, d ≤ indegree G v ∧ d ≤ outdegree G v) →
    Fintype.card V = 2 * d + 2 →
    ∃ k, 2 * d + 1 ≤ k ∧ HasDirectedCycleOfLength G k

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (d : ℕ), 10 < Fintype.card V → 1 ≤ d → IsOriented G → IsStrong G →
    (∀ v, d ≤ indegree G v ∧ d ≤ outdegree G v) →
    Fintype.card V = 2 * d + 2 →
    ∃ k, 2 * d + 1 ≤ k ∧ HasDirectedCycleOfLength G k

theorem main : H1 → H2 → OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2.H2 := by
  intro h1 h2 V _ _ G _ d
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G d h
  · exact h2 V G d (Nat.lt_of_not_ge h)

end OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2_H2_R1
