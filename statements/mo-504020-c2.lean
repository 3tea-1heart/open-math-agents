-- corrects: mo-504020
import Mathlib

/-!
# Do affinely homeomorphic state spaces force isometric duals of operator systems?

Source: https://mathoverflow.net/questions/504020
Credit: @yhay81

The question: let `S` and `T` be unital separable operator systems whose state spaces (inside the
dual spaces `S^*` and `T^*`) are affinely homeomorphic. Must `S^*` and `T^*` be isometrically
isomorphic?

The former edition stated only the positivity criterion `c = b̄`, `a ≥ 2|b|` for the two operator
systems of a comment, and not the question. This edition states the question itself, as the
universal claim that the answer is always yes.

Conventions.
* A (concrete, unital) operator system is a norm closed linear subspace `S` of a unital C*-algebra
  `A` that contains `1` and is closed under the adjoint. No other condition is put on `A`.
* `S` has the norm of `A`, and `S^* = StrongDual ℂ S` is the space of all bounded complex linear
  functionals on `S` with the dual norm.
* A state of `S` is a bounded linear functional `φ` with `φ 1 = 1` that takes real nonnegative
  values at the elements of `S` that are positive in `A`. The state space has the weak* topology,
  which is the topology of `WeakDual ℂ S`.
* An affine homeomorphism is a homeomorphism that respects the convex combinations
  `t x + (1 - t) y`, `0 ≤ t ≤ 1`.
* Isometrically isomorphic means that there is some surjective complex linear isometry between the
  two dual spaces. It need not be related to the given map of the state spaces.

The claim is false. The two operator systems come from a comment by Narutaka Ozawa under the
question: `{a + b z + c z̄}` in the continuous functions on the unit circle, and the matrices
`[[a, 2b], [2c, a]]`. That comment also gives the positivity criterion, which makes the state spaces
affinely homeomorphic. The same comment says that the two systems are not isometric, and a later
comment by Ozawa gives a reason: `ℓ_∞^2` embeds isometrically into the second but not into the
first. Since the spaces are finite-dimensional, their duals are then not isometric either. The proof
given here passes from the duals to the two systems in the same way, and shows by a computation that
there is no surjective linear isometry between them.
-/

namespace OMA.S_mo_504020_c2

/-- A unital operator system: a closed self-adjoint subspace of a unital C*-algebra containing
the unit. -/
structure IsOperatorSystem {A : Type} [CStarAlgebra A] (S : Submodule ℂ A) : Prop where
  one_mem : (1 : A) ∈ S
  star_mem : ∀ x ∈ S, star x ∈ S
  closed : IsClosed (S : Set A)

/-- The states of `S`: the positive unital bounded functionals, inside the dual of `S` with the
weak* topology. -/
def stateSpace {A : Type} [CStarAlgebra A] [PartialOrder A] (S : Submodule ℂ A) :
    Set (WeakDual ℂ S) :=
  {φ | (∀ x : S, (x : A) = 1 → φ x = 1) ∧ ∀ x : S, 0 ≤ (x : A) → ∃ r : ℝ, 0 ≤ r ∧ φ x = r}

/-- There is a homeomorphism from `K` onto `L` that respects convex combinations. -/
def AffinelyHomeomorphic {E F : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (K : Set E) (L : Set F) : Prop :=
  ∃ e : K ≃ₜ L, ∀ (x y z : K) (t : ℝ), 0 ≤ t → t ≤ 1 →
    (z : E) = t • (x : E) + (1 - t) • (y : E) →
    (e z : F) = t • (e x : F) + (1 - t) • (e y : F)

/-- If the state spaces of two separable unital operator systems are affinely homeomorphic, then
their dual spaces are isometrically isomorphic. -/
theorem main : ∀ (A B : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (S : Submodule ℂ A) (T : Submodule ℂ B),
    IsOperatorSystem S → IsOperatorSystem T →
    TopologicalSpace.SeparableSpace S → TopologicalSpace.SeparableSpace T →
    AffinelyHomeomorphic (stateSpace S) (stateSpace T) →
    Nonempty (StrongDual ℂ S ≃ₗᵢ[ℂ] StrongDual ℂ T) := by
  sorry

end OMA.S_mo_504020_c2
