-- corrects: mo-169196
import Mathlib

/-!
# Actions and representations of profinite groups

Source: https://mathoverflow.net/questions/169196
Credit: @yhay81

Let `p` be a prime, `G` a finitely generated profinite group of order coprime to `p`, and let
`V = ℤ_p^ℕ`, with the product topology, be a profinite `G`-module. The source asks two questions:

1. Must `V` contain a closed, nontrivial, finitely generated `G`-submodule? (Finitely generated as
   a profinite group, in the topological sense, forgetting the action of `G`.)
2. Must `V` contain a nontrivial pair of closed and trivially intersecting `G`-submodules?

The theorem states that the answer to both is yes. The former edition states only the first one.

Conventions:
* A profinite group is a compact, Hausdorff, totally disconnected topological group; `G` is
  finitely generated if some finite subset generates a dense subgroup.
* The order of `G` is coprime to `p` if the index of every open subgroup is coprime to `p`.
* A `G`-module structure on `V` is a jointly continuous action of `G` by additive maps, and a
  `G`-submodule is an additive subgroup stable under `G`.
* In 1, nontrivial means different from `0` and from `V`. In 2, a nontrivial pair is a pair of
  nonzero submodules; as they intersect in `0`, both are then different from `V`.

The source also restates question 2 in dual form (2.a and 2.b, about a discrete `G`-module
structure on a countable direct sum of copies of `C_{p^∞}`). These reformulations are not stated
separately here.
-/

namespace OMA.S_mo_169196_c2

/-- The additive subgroup `W` of `V` is a closed `G`-submodule. -/
def IsClosedGSubmodule (G : Type*) {V : Type*} [Group G] [AddCommGroup V] [TopologicalSpace V]
    [DistribMulAction G V] (W : AddSubgroup V) : Prop :=
  IsClosed (W : Set V) ∧ ∀ g : G, ∀ x ∈ W, g • x ∈ W

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      [DistribMulAction G (ℕ → ℤ_[p])] [ContinuousSMul G (ℕ → ℤ_[p])],
      (∃ s : Finset G, Dense (Subgroup.closure (s : Set G) : Set G)) →
      (∀ U : Subgroup G, IsOpen (U : Set G) → Nat.Coprime U.index p) →
      (∃ W : AddSubgroup (ℕ → ℤ_[p]), IsClosedGSubmodule G W ∧ W ≠ ⊥ ∧ W ≠ ⊤ ∧
        ∃ s : Finset (ℕ → ℤ_[p]),
          (AddSubgroup.closure (s : Set (ℕ → ℤ_[p]))).topologicalClosure = W) ∧
      (∃ A B : AddSubgroup (ℕ → ℤ_[p]), IsClosedGSubmodule G A ∧ IsClosedGSubmodule G B ∧
        A ≠ ⊥ ∧ B ≠ ⊥ ∧ A ⊓ B = ⊥) := by
  sorry

end OMA.S_mo_169196_c2
