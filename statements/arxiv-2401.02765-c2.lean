-- corrects: arxiv-2401.02765
import Mathlib

/-!
# Domination numbers of graphs that are self-centered of radius 2 together with their complement

Source: https://arxiv.org/abs/2401.02765
(S. Arumugam, S. M. Hegde, S. Kulamarva, *An improved upper bound for the domination number of a graph*)
Credit: @yhay81

The class `SCC(2)` of the paper consists of the graphs `G` with
`rad(G) = diam(G) = rad(Gᶜ) = diam(Gᶜ) = 2`. The conjecture stated in the paper for this class is:
if `G ∈ SCC(2)` has order `n`, then `γ(G) ≤ ⌈√n⌉` and `γ(Gᶜ) ≤ ⌈√n⌉`.
The statement below is this conjecture, for all finite simple graphs. The proof file refutes it.

The former edition states Theorem 2.1 of the paper (a necessary condition for `γ(G) ≤ ⌊√n⌋`) and an
example, not a conjecture of the paper.

Conventions: `γ` is the minimum number of vertices in a dominating set, where `D` is dominating if every
vertex outside `D` is adjacent to a vertex of `D`. Radius and diameter are Mathlib's `ℕ∞`-valued
`radius` and `ediam`, so the value 2 includes that `G` and `Gᶜ` are connected.

Not treated: the abstract also conjectures that deciding whether `γ(G) ≤ ⌊√n⌋` or `γ(Gᶜ) ≤ ⌊√n⌋` can be
done in polynomial time for every graph; this edition says nothing about complexity. The two open-ended
problems in the conclusion of the paper are not treated either.
-/

namespace OMA.S_arxiv_2401_02765_c2

/-- `D` is a dominating set of `G`: every vertex outside `D` is adjacent to a vertex of `D`. -/
def IsDominating {V : Type} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, v ∉ D → ∃ u ∈ D, G.Adj u v

/-- The domination number: the minimum cardinality of a dominating set. -/
noncomputable def dominationNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, IsDominating G D ∧ D.card = k}

/-- The class `SCC(2)`: both `G` and its complement have radius 2 and diameter 2. -/
def IsSCC2 {V : Type} (G : SimpleGraph V) : Prop :=
  G.radius = 2 ∧ G.ediam = 2 ∧ Gᶜ.radius = 2 ∧ Gᶜ.ediam = 2

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsSCC2 G →
    dominationNumber G ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ ∧
    dominationNumber Gᶜ ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ := by
  sorry

end OMA.S_arxiv_2401_02765_c2
