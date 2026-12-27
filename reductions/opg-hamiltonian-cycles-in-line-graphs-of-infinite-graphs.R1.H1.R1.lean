import OMAReductions.R_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1

/-!
# Finite vs. Infinite Vertex-Set Dichotomy for 4-Connected Line Graphs (`R1.H1`)

Splits `opg-hamiltonian-cycles-in-line-graphs-of-infinite-graphs.R1.H1` cleanly along the
fundamental finite/infinite boundary:
- `H1`: finite graphs (`Finite V`), where Thomassen's finite 4-connected line-graph conjecture
  reduces a Hamiltonian circle to a classical finite Hamiltonian cycle;
- `H2`: infinite locally finite graphs (`Infinite V`), where the Freudenthal compactification
  end space is genuinely nontrivial and represents the open infinite-graph frontier.
-/

namespace OMA.R_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1_H1_R1

open OMA.S_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs

/-- Finite vertex sets (`Finite V`): finite 4-vertex-connected line graphs. -/
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    IsFourVertexConnected G.lineGraph → HasHamiltonianCircle G.lineGraph

/-- Infinite locally finite graphs (`Infinite V`): the open infinite-graph frontier. -/
def H2 : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V), (∀ v : V, (G.neighborSet v).Finite) →
    IsFourVertexConnected G.lineGraph → HasHamiltonianCircle G.lineGraph

theorem main : H1 → H2 → OMA.R_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1.H1 := by
  intro hfin hinf V G hloc hconn
  rcases finite_or_infinite V with _ | _
  · exact hfin V G hconn
  · exact hinf V G hloc hconn

end OMA.R_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1_H1_R1
