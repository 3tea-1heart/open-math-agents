-- corrects: mo-134280
import Mathlib

/-!
# Effect of removing a Hamiltonian cycle on the Laplacian spectrum

Source: https://mathoverflow.net/questions/134280 (Felix Goldberg)
Credit: @yhay81

For a graph `G` let `λ_max(G)` be the largest eigenvalue of its Laplacian matrix. Let `G` be a
graph with a Hamiltonian cycle `C`. The source asks one question: is there a non-trivial lower
bound on `λ_max(G) - λ_max(G - C)`?

The statement answers yes, with the best bound that depends only on the number `n` of vertices:
for every `n ≥ 3` the difference is at least `2 - 2 cos (2π / n)`, for every `G` and every `C`,
and for every `n ≥ 3` some `G` and `C` give equality.

The source does not say in which terms the bound should be given. Here it is given in terms of `n`;
bounds that use further data of `G` are not treated.

The former edition asserted, for each `n`, only that some positive number lies below all the
differences (with any connected spanning subgraph in the role of `C`). As there are finitely many
graphs on `n` labelled vertices, this says no more than that each difference is positive. Here the
bound is explicit and its optimality is part of the statement.

The lower bound comes from testing the Laplacian of `G` on an eigenvector for `λ_max(G - C)` that is
orthogonal to the constants, together with the smallest nonzero Laplacian eigenvalue of a cycle.
Equality holds for the complete graph.

Conventions: `V` is a finite vertex set with at least three elements (a cycle needs three vertices),
graphs are simple, `G - C` is `G` with the edges of `C` deleted and all vertices kept, and
`λ_max` is the supremum of the real spectrum of Mathlib's `SimpleGraph.lapMatrix`, which is a
finite nonempty set here, so the supremum is its largest element.
-/

namespace OMA.S_mo_134280_c2

universe u

open scoped Classical in
/-- The largest eigenvalue of the Laplacian matrix of `G`. -/
noncomputable def lambdaMax {V : Type u} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (spectrum ℝ (G.lapMatrix ℝ))

theorem main : ∀ (V : Type u) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
    (∀ (G : SimpleGraph V) (a : V) (C : G.Walk a a), C.IsHamiltonianCycle →
      2 - 2 * Real.cos (2 * Real.pi / Fintype.card V) ≤
        lambdaMax G - lambdaMax (G.deleteEdges C.edgeSet)) ∧
    (∃ (G : SimpleGraph V) (a : V) (C : G.Walk a a), C.IsHamiltonianCycle ∧
      lambdaMax G - lambdaMax (G.deleteEdges C.edgeSet) =
        2 - 2 * Real.cos (2 * Real.pi / Fintype.card V)) := by
  sorry

end OMA.S_mo_134280_c2
