import OMAStatements.S_opg_decomposing_a_connected_graph_into_paths

/-!
# Gallai's path decomposition conjecture: tree and cyclic regime reduction

Splits Gallai's path decomposition conjecture along acyclicity into two structural regimes:
* Unconditional glue: connected graphs of order at most 1 decompose into 0 paths.
* `H1`: finite trees (`G.IsTree`, i.e., connected acyclic graphs), which decompose into
  `oddDegreeCount / 2 <= |V| / 2` edge-disjoint paths (Lovasz 1968 tree theorem);
* `H2`: cyclic open core (connected graphs containing at least one cycle).
-/

namespace OMA.R_opg_decomposing_a_connected_graph_into_paths_R4

open OMA.S_opg_decomposing_a_connected_graph_into_paths

/-- Finite tree regime: every connected acyclic graph on `n` vertices admits a decomposition
into at most `(n + 1) / 2` edge-disjoint simple paths. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.IsTree → ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m

/-- Cyclic open core: every connected graph containing a cycle admits a decomposition
into at most `(n + 1) / 2` edge-disjoint simple paths. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected → ¬ G.IsAcyclic →
    ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_decomposing_a_connected_graph_into_paths.main := by
  intro h1 h2 V _ G hconn
  by_cases hac : G.IsAcyclic
  · exact h1 V G ⟨hconn, hac⟩
  · exact h2 V G hconn hac

end OMA.R_opg_decomposing_a_connected_graph_into_paths_R4
