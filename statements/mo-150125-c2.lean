-- corrects: mo-150125
import Mathlib

/-!
# Equivariant diffeomorphisms between finitely punctured discs in the plane

Source: https://mathoverflow.net/questions/150125
Credit: @yhay81

The source takes two subsets `A`, `B` of the plane that are homeomorphic to the open annulus, lets `G`
be the group of all isometries of the plane that preserve both `A` and `B`, and asks whether there is
always a smooth diffeomorphism `f : A → B` with `f ∘ φ = φ ∘ f` for every `φ` in `G`. It then asks the
same question for `A` and `B` homeomorphic to the open disc with finitely many points removed.

This edition treats the second question. `Question n` is that question for `n` removed points, and
the theorem says that the answer is no for every `n ≥ 2`. The case `n = 1`, which is the first question
of the source (annuli), and the case `n = 0` are not treated. In the counterexample the removed points
lie symmetrically on the horizontal axis for `A` and on the vertical axis for `B`; the points of `A` and
of `B` fixed by the reflection in the horizontal axis then form different numbers of intervals.

The former edition only stated properties of the dilation by `2` between two concentric round shells.

Conventions: `A` and `B` have the same number `n` of punctures, since otherwise they are not even
homeomorphic. They are given as open sets, so that they carry the smooth structure of the plane.
-/

namespace OMA.S_mo_150125_c2

open scoped Manifold ContDiff

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- `A` is homeomorphic to the open unit disc with `n` of its points removed. -/
def IsPuncturedDisc (n : ℕ) (A : Set Plane) : Prop :=
  ∃ S : Finset Plane, (S : Set Plane) ⊆ Metric.ball 0 1 ∧ S.card = n ∧
    Nonempty (A ≃ₜ (Metric.ball (0 : Plane) 1 \ (S : Set Plane) : Set Plane))

/-- The question for `n` punctures: any two such `A` and `B` admit a smooth diffeomorphism `f` from `A`
onto `B` that commutes with every isometry `φ` of the plane satisfying `φ (A) = A` and `φ (B) = B`. -/
def Question (n : ℕ) : Prop :=
  ∀ A B : TopologicalSpace.Opens Plane,
    IsPuncturedDisc n (A : Set Plane) → IsPuncturedDisc n (B : Set Plane) →
    ∃ f : A ≃ₘ^∞⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ B,
      ∀ φ : Plane ≃ᵢ Plane, φ '' (A : Set Plane) = A → φ '' (B : Set Plane) = B →
        ∀ x y : A, (y : Plane) = φ x → (f y : Plane) = φ (f x)

theorem main : ∀ n : ℕ, 2 ≤ n → ¬ Question n := by
  sorry

end OMA.S_mo_150125_c2
