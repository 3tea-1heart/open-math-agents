-- corrects: arxiv-2204.11283
import Mathlib

/-!
# Density of the products of mean distance and closeness centrality in [1, 2)

Source: https://arxiv.org/abs/2204.11283 (Thomas Britz, Xin Hu, Abdellah Islam,
Hopein Christofen Tang), the conjecture named in the last sentence of the abstract and stated at
the end of the paper.
Credit: @yhay81

The conjecture: the numbers `l(G) * C(G)`, for all connected graphs `G`, form a dense subset of the
interval `[1, 2)`. Here `l(G)` is the mean distance and `C(G)` the (normalised) closeness
centrality of `G`.

The former edition states only the lower bound `1 ≤ C(G) * l(G)`, which is a theorem of the paper,
and not the conjecture.

Conventions. The definitions of `C(v)`, `C(G)` and `l(G)` are those of the paper; `d` is the graph
distance `SimpleGraph.dist`. Graphs are finite and simple, and have at least two vertices, because
for one vertex the quotients in the definitions are `0 / 0`. `main` has two parts: all the numbers
lie in `[1, 2)` (these bounds are theorems of the paper), and every point of `[1, 2)` is in the
closure of the set of these numbers (this is the density).
-/

namespace OMA.S_arxiv_2204_11283_c2

/-- The normalised closeness centrality of a vertex: `C(v) = (n - 1) / ∑_w d(v, w)`. -/
noncomputable def vertexCloseness {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℝ :=
  ((Fintype.card V : ℝ) - 1) / ∑ w : V, (G.dist v w : ℝ)

/-- The normalised closeness centrality of a graph: the average of `C(v)` over all vertices. -/
noncomputable def closeness {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (∑ v : V, vertexCloseness G v) / (Fintype.card V : ℝ)

/-- The mean distance: `l(G) = (1 / (n (n - 1))) ∑_{u, v} d(u, v)`. -/
noncomputable def meanDistance {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  1 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) * ∑ u : V, ∑ v : V, (G.dist u v : ℝ)

/-- The set of the numbers `l(G) * C(G)` for all finite connected graphs `G` with at least two
vertices. -/
def productValues : Set ℝ :=
  {r | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    2 ≤ Fintype.card V ∧ G.Connected ∧ r = meanDistance G * closeness G}

theorem main : productValues ⊆ Set.Ico 1 2 ∧ Set.Ico 1 2 ⊆ closure productValues := by
  sorry

end OMA.S_arxiv_2204_11283_c2
