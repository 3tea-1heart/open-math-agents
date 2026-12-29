-- corrects: arxiv-2302.12224
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Infinitely many infinite trees in the high-dimensional arboreal gas

Source: https://arxiv.org/abs/2302.12224 (Noah Halberstam and Tom Hutchcroft).
The high-dimensional counterpart to Corollary 1.2, as discussed in the
introduction under connectivity of the UST in low-dimensional unimodular random graphs.
The supercritical law is read in the same periodic-torus sense as Corollary 1.2.
Credit: @OriRune

Correction (second reading): the previous version asserted the conclusion only for `β` above
some `β₀(d)` ("exists β0, for all β > β0"). The question (abstract: "the conjecture that the
supercritical arboreal gas contains infinitely many infinite trees in dimensions d ≥ 5") is for
every supercritical `β`; the site counts large `β` only as partial progress. Since monotonicity
in `β` is unknown (§1: "it is also unknown whether the existence of an infinite tree is monotone
in β"), "supercritical" is read on the configuration itself: for every `β > 0` and every torus
limit `μ`, almost surely, if the forest has an infinite tree then it has infinitely many. For
`β` at which `μ` has no infinite tree the statement holds trivially. Only `main` changed; the
class of measures (subsequential limits of periodic torus laws) is the original's.
-/

namespace OMA.S_arxiv_2302_12224_c2

open Filter MeasureTheory
open scoped BigOperators Topology

abbrev Vertex (R : Type) (d : ℕ) := Fin d → R
abbrev Edge (R : Type) (d : ℕ) := Vertex R d × Fin d

/-- The index `(x, i)` denotes the undirected edge from `x` to `x + eᵢ`. -/
def edgeGraph {R : Type} [AddZeroClass R] [One R] {d : ℕ}
    (occupied : Edge R d → Prop) : SimpleGraph (Vertex R d) :=
  SimpleGraph.fromRel fun x y => ∃ i : Fin d, occupied (x, i) ∧ y = x + Pi.single i 1

/-- The torus side is indexed as `n + 3`, so positive-coordinate edge labels
are unique for undirected edges. Discarding the two smaller tori does not affect limits. -/
abbrev TorusEdge (d n : ℕ) := Edge (ZMod (n + 3)) d

def reduceEdge {d : ℕ} (n : ℕ) (e : Edge ℤ d) : TorusEdge d n :=
  (fun i => (e.1 i : ZMod (n + 3)), e.2)

noncomputable def weight {d n : ℕ} (β : ℝ) (A : Finset (TorusEdge d n)) : ℝ := by
  classical
  exact if (edgeGraph fun e => e ∈ A).IsAcyclic then β ^ A.card else 0

abbrev Configuration (d : ℕ) := Edge ℤ d → Bool

/-- Weak convergence of periodic torus laws is tested on finite all-open cylinders.
Their probabilities determine those of arbitrary finite cylinders by inclusion-exclusion. -/
noncomputable def IsTorusLimit {d : ℕ} (β : ℝ) (μ : Measure (Configuration d)) : Prop :=
  ∃ sides : ℕ → ℕ, StrictMono sides ∧
    ∀ F : Finset (Edge ℤ d),
      Tendsto (fun k =>
        (∑ A : Finset (TorusEdge d (sides k)),
          if ∀ e ∈ F, reduceEdge (sides k) e ∈ A then weight β A else 0) /
        (∑ A : Finset (TorusEdge d (sides k)), weight β A))
        atTop (𝓝 (μ {ω | ∀ e ∈ F, ω e = true}).toReal)

def HasInfinitelyManyInfiniteTrees {d : ℕ} (ω : Configuration d) : Prop :=
  let G := edgeGraph fun e => ω e = true
  G.IsAcyclic ∧ Set.Infinite {C : G.ConnectedComponent | C.supp.Infinite}

theorem main :
    ∀ d : ℕ, 5 ≤ d → ∀ β : ℝ, 0 < β → ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ],
      IsTorusLimit β μ → ∀ᵐ ω ∂μ,
        (∃ C : (edgeGraph fun e => ω e = true).ConnectedComponent, C.supp.Infinite) →
          HasInfinitelyManyInfiniteTrees ω := by
  sorry

end OMA.S_arxiv_2302_12224_c2
