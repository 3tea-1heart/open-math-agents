-- corrects: mo-320319
import Mathlib

/-!
# Are there exotic twisted doubles of compact 4-manifolds?

Source: https://mathoverflow.net/questions/320319

The question: are there a smooth compact 4-manifold `X` with boundary and a diffeomorphism `τ` of
`∂X`, extending to a homeomorphism but not to a diffeomorphism of `X`, such that the twisted double
`X ∪_τ (-X)` is not diffeomorphic to the double `X ∪_id (-X)`?

What changed: `X` is now compact, as in the definitions of the question. Without this, an open
manifold could prove the original statement without answering the question.

## Conventions

* `B` is a 3-manifold embedded by `b` onto the boundary of `X`, and `τ` is a diffeomorphism of `B`.
* `IsDouble b τ` for a 4-manifold `D` without boundary: two smooth closed copies of `X` cover `D`
  and meet exactly along the boundary, glued by `τ`.
* `main` is the negation of "the two doubles are always diffeomorphic".

## Not covered

The analogous question in dimensions greater than 4.
-/

namespace OMA.S_mo_320319_c2

open Manifold Set
open scoped Manifold ContDiff

abbrev R (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev HalfSpace := EuclideanHalfSpace 4

/-- The smooth boundary is represented by an embedded boundaryless three-manifold. -/
def IsBoundaryRealization {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    [ChartedSpace HalfSpace X] [IsManifold (𝓡∂ 4) ∞ X]
    [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B] (b : B → X) : Prop :=
  Topology.IsClosedEmbedding b ∧ ContMDiff (𝓡 3) (𝓡∂ 4) ∞ b ∧
    (∀ z, Function.Injective (mfderiv (𝓡 3) (𝓡∂ 4) b z)) ∧
    range b = (𝓡∂ 4).boundary X

/-- The two smooth copies cover the double and meet exactly at the prescribed boundary gluing. -/
def IsDouble {X B D : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace D]
    [ChartedSpace HalfSpace X] [IsManifold (𝓡∂ 4) ∞ X]
    [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    [ChartedSpace (R 4) D] [IsManifold (𝓡 4) ∞ D]
    (b : B → X) (τ : B ≃ₘ⟮𝓡 3, 𝓡 3⟯ B) : Prop :=
  ∃ left right : X → D,
    (∀ e ∈ [left, right], Topology.IsClosedEmbedding e ∧
      ContMDiff (𝓡∂ 4) (𝓡 4) ∞ e ∧
      ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) e x)) ∧
    range left ∪ range right = univ ∧
    ∀ x y, left x = right y ↔ ∃ z : B, x = b z ∧ y = b (τ z)

/-- Is there a boundary twist whose double is exotic relative to the identity double? -/
theorem main :
    ¬ (∀ (X B D E : Type)
        [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
        [ChartedSpace HalfSpace X] [IsManifold (𝓡∂ 4) ∞ X]
        [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
        [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
        [TopologicalSpace D] [T2Space D] [SecondCountableTopology D]
        [ChartedSpace (R 4) D] [IsManifold (𝓡 4) ∞ D]
        [TopologicalSpace E] [T2Space E] [SecondCountableTopology E]
        [ChartedSpace (R 4) E] [IsManifold (𝓡 4) ∞ E]
        (b : B → X) (τ : B ≃ₘ⟮𝓡 3, 𝓡 3⟯ B),
      IsBoundaryRealization b →
      (∃ h : X ≃ₜ X, ∀ z, h (b z) = b (τ z)) →
      (¬ ∃ h : X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X, ∀ z, h (b z) = b (τ z)) →
      IsDouble (D := D) b (Diffeomorph.refl (𝓡 3) B ∞) →
      IsDouble (D := E) b τ →
      Nonempty (D ≃ₘ⟮𝓡 4, 𝓡 4⟯ E)) := by
  sorry

end OMA.S_mo_320319_c2
