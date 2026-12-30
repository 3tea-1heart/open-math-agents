-- corrects: mo-223262
import Mathlib

/-!
# The role of the index set in the product of uncountably many topological spaces

Source: https://mathoverflow.net/questions/223262
Credit: @yhay81

For a family of topological spaces `X i`, `i ∈ I`, let `X = ∏ X i` with the product topology. The
question asks whether there is a topological property that `X` has when `|I| = ℵ_β`, but does not
have when `|I| = ℵ_α`, for some `0 < α < β`. As a comment under the question says, a topological
property is a property that is preserved by homeomorphisms.

The former edition stated a claim from a comment instead (a power `X ^ I` of a separable space with
at least two points is separable if and only if `I` is countable). That claim is not the question: it does
not compare two uncountable cardinals.

This edition answers the question for every pair `0 < α < β`, with an explicit property:
no point has a neighbourhood base with fewer than `ℵ_β` members. In the language of cardinal
functions: the character of the space at each of its points is at least `ℵ_β`.

1. This property is preserved by homeomorphisms.
2. Let all factors be first countable T1 spaces with at least two points (for instance, metrizable
   spaces with at least two points). If `|I| = ℵ_β`, the product has the property. If
   `|I| = ℵ_α`, the product does not have it.
3. Some restriction on the factors is needed, for every pair `α < β`: there are a family of `ℵ_β`
   spaces and a family of `ℵ_α` spaces, all of them compact Hausdorff with at least two points,
   whose products are homeomorphic. So no property that is preserved by homeomorphisms can hold for
   all products of `ℵ_β` such spaces and fail for all products of `ℵ_α` such spaces.

Conventions. `ℵ_ α` is Mathlib's `Cardinal.aleph α`, so `ℵ_ 0 = ℵ₀`. A set `B` of subsets is a
neighbourhood base at `y` if a set is a neighbourhood of `y` exactly when it contains a member
of `B`. The members of `B` need not be open.

The use of cardinal functions is suggested in a comment under the question, and an answer quotes
Hodel's Example 11.8, by which the character of the Cantor cube `2 ^ κ` is `κ`.
-/

namespace OMA.S_mo_223262_c2

open Cardinal Topology

/-- Every neighbourhood base at every point of `Y` has at least `κ` members. -/
def CharacterAtLeast (κ : Cardinal.{0}) (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ (y : Y) (B : Set (Set Y)), (𝓝 y).HasBasis (fun U => U ∈ B) id → κ ≤ #B

/-- For all `0 < α < β`: the property `CharacterAtLeast (ℵ_ β)` is preserved by homeomorphisms; it
holds for products of `ℵ_ β` factors and fails for products of `ℵ_ α` factors (first countable T1
factors with at least two points); for arbitrary compact Hausdorff factors with at least two points
the products of two families of these sizes can be homeomorphic. -/
theorem main : ∀ α β : Ordinal.{0}, 0 < α → α < β →
    (∀ (Y Z : Type) [TopologicalSpace Y] [TopologicalSpace Z], Nonempty (Y ≃ₜ Z) →
      (CharacterAtLeast (ℵ_ β) Y ↔ CharacterAtLeast (ℵ_ β) Z)) ∧
    (∀ (I : Type) (X : I → Type) [∀ i, TopologicalSpace (X i)] [∀ i, T1Space (X i)]
      [∀ i, FirstCountableTopology (X i)] [∀ i, Nontrivial (X i)],
      (#I = ℵ_ β → CharacterAtLeast (ℵ_ β) (∀ i, X i)) ∧
      (#I = ℵ_ α → ¬ CharacterAtLeast (ℵ_ β) (∀ i, X i))) ∧
    (∃ (I J : Type) (X : I → Type) (Y : J → Type)
      (_ : ∀ i, TopologicalSpace (X i)) (_ : ∀ j, TopologicalSpace (Y j)),
      #I = ℵ_ β ∧ #J = ℵ_ α ∧
      (∀ i, CompactSpace (X i) ∧ T2Space (X i) ∧ Nontrivial (X i)) ∧
      (∀ j, CompactSpace (Y j) ∧ T2Space (Y j) ∧ Nontrivial (Y j)) ∧
      Nonempty ((∀ i, X i) ≃ₜ (∀ j, Y j))) := by
  sorry

end OMA.S_mo_223262_c2
