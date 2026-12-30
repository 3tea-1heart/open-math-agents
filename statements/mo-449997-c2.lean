-- corrects: mo-449997
import Mathlib

/-!
# Rigid graphs in the plane and doubling an edge

Source: https://mathoverflow.net/questions/449997
Credit: @yhay81

The source quotes from Lovász, Graphs and Geometry (page 272), Theorem 1 (a characterization of the graphs that
are rigid in the plane), Theorem 2 (when a multigraph contains `k` edge-disjoint spanning trees) and

Corollary: a graph is rigid in the plane if and only if every graph obtained by doubling an edge of `G` contains
two edge disjoint spanning trees.

It asks how the Corollary follows from the two theorems. The statement `main` is the Corollary as quoted, for
all finite simple graphs with at least one edge.

What is corrected: the former edition also admitted graphs without edges. For these the right-hand side is
vacuous, and it could be refuted by the edgeless graph on two vertices, which says nothing about the question.
Here `G` must have an edge.

The accompanying proof refutes `main`, so the Corollary as quoted does not follow from the two theorems. The
counterexample is connected and has 7 vertices and 12 edges: two copies of `K₄` that share one vertex. Each `K₄`
splits into two edge-disjoint spanning trees, hence so does the whole graph, even before an edge is doubled; but
the decomposition into the two copies gives `5 + 5 = 10`, less than `2 * 7 - 3 = 11`. Only the `if` direction is
refuted; the `only if` direction is not treated separately.

Conventions. `Rigid in the plane` is the condition of Theorem 1, because the source asks for a derivation from
that theorem. The vertices of a piece `Gᵢ` are the endpoints of its edges, and the sum is taken in `ℤ`. A
multigraph is given by the number of copies of each edge.
-/

namespace OMA.S_mo_449997_c2

/-- The condition of Theorem 1: for every decomposition `G = G₁ ∪ ⋯ ∪ G_k` into graphs with at least one edge,
`∑ᵢ (2|V(Gᵢ)| - 3) ≥ 2n - 3`. -/
def RigidInPlane {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (k : ℕ) (P : Fin k → SimpleGraph (Fin n)),
    (∀ i, (P i).edgeSet.Nonempty) → G = ⨆ i, P i →
      ∑ i, (2 * ((P i).support.ncard : ℤ) - 3) ≥ 2 * (n : ℤ) - 3

open Classical in
/-- The number of copies of the pair `f` in the simple graph `G`: one if `f` is an edge, otherwise zero. -/
noncomputable def copies {n : ℕ} (G : SimpleGraph (Fin n)) (f : Sym2 (Fin n)) : ℕ :=
  if f ∈ G.edgeSet then 1 else 0

/-- The multigraph obtained from `G` by doubling the edge `e`: one more copy of `e`. -/
noncomputable def doubleEdge {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : Sym2 (Fin n) → ℕ :=
  fun f => if f = e then copies G f + 1 else copies G f

/-- The multigraph `M` contains two edge-disjoint spanning trees: two trees on the full vertex set that together
use each edge at most as often as it occurs in `M`. -/
def HasTwoDisjointSpanningTrees {n : ℕ} (M : Sym2 (Fin n) → ℕ) : Prop :=
  ∃ S T : SimpleGraph (Fin n), S.IsTree ∧ T.IsTree ∧ ∀ f, copies S f + copies T f ≤ M f

/-- The Corollary: a graph (with at least one edge) is rigid in the plane if and only if every graph obtained by
doubling an edge of it contains two edge-disjoint spanning trees. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.edgeSet.Nonempty →
    (RigidInPlane G ↔ ∀ e ∈ G.edgeSet, HasTwoDisjointSpanningTrees (doubleEdge G e)) := by
  sorry

end OMA.S_mo_449997_c2
