-- corrects: arxiv-1812.06288
import Mathlib

/-!
# The Chen–Chvátal conjecture for graph metrics (Chvátal's Conjecture 2)

Source: https://arxiv.org/abs/1812.06288 (Vašek Chvátal, A De Bruijn-Erdős theorem in graphs?),
§3, Conjecture 2: in every finite connected graph with n vertices such that n ≥ 2, there are at
least n distinct lines or some line consists of all n vertices.

Correction (second reading): the previous version stated Conjecture 1 (every finite metric space).
The question asked on the site is the graph-metric case, Conjecture 2; a counterexample to
Conjecture 1 that is not a graph metric would refute the old statement and leave the question
open. Here the metric is the path metric `G.dist` of a connected finite simple graph
(unit edge lengths, §3: "the smallest number of edges in a path joining them").
The definitions of `line` and `lines` are those of the previous version with `dist` replaced by
`G.dist`; only the setting changes.

The line determined by distinct vertices x and y consists of x, y and every vertex z such that one
of x, y, z lies between the other two, where b lies between a and c when
d(a, b) + d(b, c) = d(a, c). The vertices x and y satisfy this condition themselves.
Since `G` is connected, `G.dist` is the true path metric (no junk value `0` for unreachable
pairs).

Literature: still open; the best general lower bound found is Ω(n^(2/3)) lines in spaces without
a universal line (Huang, arXiv:2310.15058), and recent work settles special graph classes only
(e.g. arXiv:2512.12047, graphs of diameter 3).
-/

namespace OMA.S_arxiv_1812_06288_c2

/-- The line determined by `x` and `y` in the graph metric of `G`: all `z` such that one of
`x, y, z` is between the others. -/
def line {V : Type*} (G : SimpleGraph V) (x y : V) : Set V :=
  {z | G.dist z x + G.dist x y = G.dist z y ∨ G.dist x z + G.dist z y = G.dist x y ∨
    G.dist x y + G.dist y z = G.dist x z}

/-- The set of lines determined by pairs of distinct vertices. -/
def lines {V : Type*} (G : SimpleGraph V) : Set (Set V) :=
  {L | ∃ x y : V, x ≠ y ∧ L = line G x y}

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    2 ≤ Fintype.card V →
    Fintype.card V ≤ (lines G).ncard ∨ ∃ x y : V, x ≠ y ∧ line G x y = Set.univ := by
  sorry

end OMA.S_arxiv_1812_06288_c2
