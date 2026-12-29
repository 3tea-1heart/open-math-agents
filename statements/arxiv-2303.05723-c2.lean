-- corrects: arxiv-2303.05723
import Mathlib

/-!
# Class 2 split graphs are the neighborhood-overfull ones

Source: Fernanda Couto, Diego Amaro Ferraz and Sulamita Klein, *New Results on Edge-coloring and
Total-coloring of Split Graphs*, https://arxiv.org/abs/2303.05723v2, Conjecture 2.2 (Figueiredo,
Meidanis and Mello) with Theorem 2.1.
Formalization: AI-generated, corrected version.
Credit: @JeremyDevs (original statement); corrected version by the Left to Solve team.

What changed: the original file states that connected split graphs are 3-admissible, which is known.
The question is which split graphs are Class 2 (and which are Type 2). This file states the
characterisation of Class 2 that the paper recalls as a conjecture: a chordal graph is Class 2 if and
only if it is subgraph-overfull. Split graphs are chordal, and by Theorem 2.1 a split graph is
subgraph-overfull if and only if it is neighborhood-overfull.

Choice. This is the edge-coloring half of the question, with the only criterion the paper proposes.
The paper proposes none for Type 2. A disproof would show that this criterion is wrong and would not
characterise the Class 2 split graphs. For split graphs of stretch index 2 the statement is
Theorem 2.6 of the paper. The direction from right to left is easy.

Modelling notes.
* A graph is Class 2 when its edges have no proper coloring with `Δ` colors (Vizing: `Δ + 1`
  suffice). Colors are natural numbers less than `Δ`, given on edges only, so a graph without edges
  is Class 1.
* `G` is neighborhood-overfull when some vertex `v` and its neighbors induce a graph `H` with
  `Δ(H) = d(v) = Δ(G)` that is overfull, `|E(H)| > Δ(H) ⌊|V(H)| / 2⌋`. Here `|V(H)| = Δ(G) + 1`.
* The paper assumes graphs connected; for split graphs this only removes isolated vertices.
-/

namespace OMA.S_arxiv_2303_05723_c2

/-- `G` is a split graph: its vertices split into a clique `K` and an independent set `Kᶜ`. -/
def IsSplit {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ K : Set V, G.IsClique K ∧ ∀ x ∈ Kᶜ, ∀ y ∈ Kᶜ, ¬ G.Adj x y

/-- `G` is Class 1: its edges are properly colored with `Δ(G)` colors. -/
def IsClassOne {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ c : Sym2 V → ℕ, (∀ u v : V, G.Adj u v → c s(u, v) < G.maxDegree) ∧
    ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)

/-- Some vertex of maximum degree and its neighbors induce an overfull graph. -/
def IsNeighborhoodOverfull {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v : V, G.degree v = G.maxDegree ∧
    G.maxDegree * ((G.maxDegree + 1) / 2) <
      Set.ncard {e : Sym2 V | e ∈ G.edgeSet ∧ ∀ x ∈ e, x = v ∨ G.Adj v x}

/-- A split graph is Class 2 if and only if it is neighborhood-overfull. -/
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsSplit G → (¬ IsClassOne G ↔ IsNeighborhoodOverfull G) := by
  sorry

end OMA.S_arxiv_2303_05723_c2
