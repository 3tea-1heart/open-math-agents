-- corrects: mo-168463
import Mathlib

/-!
# splitting subsets of cardinals

Source: https://mathoverflow.net/questions/168463 (skew, 28 May 2014)
Credit: @sobrien032

The first question ranges over all infinite ground-model cardinals κ.
The Boolean values represent one name splitting every unbounded ground-model
subset of the initial ordinal of κ, including singular κ.

Forcing is presented by the positive elements of a nontrivial complete Boolean algebra,
with smaller elements the stronger conditions. This order is separative, and the usual
dense Boolean completion of a separative poset preserves the density below each condition.
`DenseBelow p D` requires that all elements of `D` be positive and below `p`, and that
every positive condition below `p` have an element of `D` below it. Uniform density
requires the least size of such a set to be κ at every positive condition.

`GroundOrdinal` is the ordered type of the initial ordinal of κ, in the ground model. It has
no largest element, so `IsCofinal X` expresses unboundedness. The whole family `b` and
each `X` are ground-model objects in this Boolean-valued reading. The value `b α` is the
Boolean truth value of α belonging to the name. The suprema over `X` of these values and
of their complements express the two nonempty intersections. The supremum over each
strict final segment expresses unboundedness of the name. All these statements have
Boolean truth value top. This formulation requires no preservation of the cardinality
or cofinality of the ground-model ordinal by forcing.
-/

namespace OMA.S_mo_168463_c2

universe u

/-- A dense set of positive conditions in the cone below `p`. -/
def DenseBelow {B : Type u} [CompleteBooleanAlgebra B] (p : B) (D : Set B) : Prop :=
  (∀ d ∈ D, d ≠ ⊥ ∧ d ≤ p) ∧ ∀ q ≤ p, q ≠ ⊥ → ∃ d ∈ D, d ≤ q

/-- The initial ordinal of the ground-model cardinal. -/
abbrev GroundOrdinal (κ : Cardinal.{u}) := κ.ord.ToType

/-- Uniformly κ-dense Boolean forcing adds an unbounded splitter on κ. -/
theorem main :
    ∀ (κ : Cardinal.{u}), Cardinal.aleph0 ≤ κ →
    ∀ (B : Type u) [CompleteBooleanAlgebra B] [Nontrivial B],
      (∀ p : B, p ≠ ⊥ →
        IsLeast {μ : Cardinal.{u} | ∃ D : Set B, DenseBelow p D ∧ Cardinal.mk D = μ} κ) →
      ∃ b : GroundOrdinal κ → B,
        (∀ β : GroundOrdinal κ, (⨆ α : Set.Ioi β, b α) = ⊤) ∧
        ∀ X : Set (GroundOrdinal κ), IsCofinal X →
          (⨆ α : X, b α) = ⊤ ∧ (⨆ α : X, (b α)ᶜ) = ⊤ := by
  sorry

end OMA.S_mo_168463_c2
