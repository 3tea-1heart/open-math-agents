-- corrects: mo-366523
import Mathlib

/-!
# Metrizable subspaces of the countable power of the cofinite topology need not be disconnected

Source: https://mathoverflow.net/questions/366523
Credit: @yhay81

Let `ω_cf` be the set of natural numbers with the cofinite topology. The Problem in the source asks
whether each metrizable (or better Hausdorff) subspace of the countable power of `ω_cf` is
hereditarily disconnected, whether it is totally disconnected, and whether it is zero-dimensional.

The answer stated here is no to all three. Some metrizable subspace with more than one point is
connected (first part), and so none of the three properties holds for all metrizable subspaces
(second, third and fourth part, in the order of the source). A metrizable space is Hausdorff, so the
answer is also no for Hausdorff subspaces.

The subspace used in the proof is a copy of the set of all sequences `a` of natural numbers with
`∑ a_i / 2^i` finite, together with one point at infinity, in a suitable metrizable topology.

Conventions. `ω_cf` is `CofiniteTopology ℕ`, and its countable power is the product space
`ℕ → CofiniteTopology ℕ`. The three properties are those of the source:
* hereditarily disconnected means that connected subsets have at most one point; Mathlib calls this
  `TotallyDisconnectedSpace`;
* totally disconnected means that any two distinct points are separated by a clopen set;
* zero-dimensional means that the clopen sets form a base of the topology.

The former edition stated only that `ω_cf` and its countable power are second-countable, compact and
connected, which the source mentions as easy, and not the Problem.
-/

namespace OMA.S_mo_366523_c2

theorem main :
    (∃ X : Set (ℕ → CofiniteTopology ℕ),
      TopologicalSpace.MetrizableSpace X ∧ X.Nontrivial ∧ IsConnected X) ∧
    ¬ (∀ X : Set (ℕ → CofiniteTopology ℕ), TopologicalSpace.MetrizableSpace X →
      TotallyDisconnectedSpace X) ∧
    ¬ (∀ X : Set (ℕ → CofiniteTopology ℕ), TopologicalSpace.MetrizableSpace X →
      ∀ x y : X, x ≠ y → ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ y ∉ U) ∧
    ¬ (∀ X : Set (ℕ → CofiniteTopology ℕ), TopologicalSpace.MetrizableSpace X →
      TopologicalSpace.IsTopologicalBasis {U : Set X | IsClopen U}) := by
  sorry

end OMA.S_mo_366523_c2
