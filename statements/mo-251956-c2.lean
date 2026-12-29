-- corrects: mo-251956
import Mathlib

/-!
# Finite groups with a complex representation that is free away from the origin

Source: https://mathoverflow.net/questions/251956
Credit: @yhay81

The question: for which finite groups `G` is there a complex representation (of dimension at least
one) on which `G` acts freely on the complement of the origin? In other words, which finite groups
are isomorphic to finite matrix groups in which `A - I` is invertible for all `A ≠ I`?

The former edition only stated the background remark that a commutative group with this property is
cyclic. This edition states the answer to the question itself, for all finite groups. It is the
answer given by Geoff Robinson in a comment under the question: these groups are precisely the
Frobenius complements.

The accompanying Lean proof is a write-up of a standard argument. From a complex representation one
passes to an invariant lattice and reduces it modulo a prime. Conversely, `G` acts freely on
the elements other than `1` of some nontrivial elementary abelian `p`-subgroup of the kernel, and
`p` does not divide the order of `G`.
This gives an idempotent of the group ring over `ℤ/p`, which is lifted to `ℤ/p^k` for every `k ≥ 1`;
the lifts yield a nonzero `ℤ[G]`-lattice and hence a complex representation.

Conventions.

* The representation is a homomorphism `ρ : G → GLₙ(ℂ)` with `n ≥ 1`. For a square matrix `A`,
  invertibility of `A - I` means that `A v = v` only for `v = 0`, and the condition is written in
  this second form for every `ρ g` with `g ≠ 1`. It implies that `ρ` is injective, so `G` is
  isomorphic to the matrix group `ρ(G)`.
* `G` is a Frobenius complement if it acts by automorphisms on some nontrivial finite group `N`
  (the Frobenius kernel) such that no `g ≠ 1` fixes an element of `N` other than `1`. For `G ≠ 1`
  this says that the semidirect product `N ⋊ G` is a Frobenius group with kernel `N` and
  complement `G`. The other usual definition (`G` is isomorphic to a proper nontrivial subgroup `H`
  of a finite group such that `H` meets each conjugate by an element outside `H` trivially) is
  equivalent to this one for `G ≠ 1`, by the theorem of Frobenius that the kernel is a subgroup.
* The trivial group satisfies both sides (every representation of it is free in this sense, and it
  acts on every `N`), so it needs no separate treatment.
-/

namespace OMA.S_mo_251956_c2

/-- `G` has a complex representation of dimension `n ≥ 1` in which no `g ≠ 1` fixes a nonzero
vector, i.e. `G` acts freely on the complement of the origin. -/
def HasFreeComplexRepresentation (G : Type) [Group G] : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ,
    ∀ g : G, g ≠ 1 → ∀ v : Fin n → ℂ,
      (ρ g : Matrix (Fin n) (Fin n) ℂ).mulVec v = v → v = 0

/-- `G` acts by automorphisms on a nontrivial finite group `N` so that no `g ≠ 1` fixes an element
of `N` other than `1`; for `G ≠ 1`, this says that `G` is the complement of the Frobenius group
`N ⋊ G`. -/
def IsFrobeniusComplement (G : Type) [Group G] : Prop :=
  ∃ (N : Type) (_ : Group N) (_ : Finite N) (_ : Nontrivial N) (φ : G →* MulAut N),
    ∀ g : G, g ≠ 1 → ∀ x : N, φ g x = x → x = 1

/-- A finite group has a complex representation that is free on the complement of the origin if and
only if it is a Frobenius complement. -/
theorem main : ∀ (G : Type) [Group G] [Finite G],
    HasFreeComplexRepresentation G ↔ IsFrobeniusComplement G := by
  sorry

end OMA.S_mo_251956_c2
