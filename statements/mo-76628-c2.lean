-- corrects: mo-76628
import Mathlib

/-!
# Hilbert class fields of quadratic fields have unbounded degree

Source: https://mathoverflow.net/questions/76628
Credit: @yhay81

The source asks two questions about the Hilbert class fields of quadratic fields: is there any
method to find them, and "Is there any bound for their dimensions?" This edition states the
answer to the second question, read as asking for one bound that is valid for all quadratic
fields. A comment under the question answers it: "no by genus theory: The more primes that
divide d, the bigger the class group."

The former edition stated only that `ℤ[√-d]` is not a UFD for `d > 1` with `d ≡ 1 (mod 4)`,
which concerns an example in the source and neither of its two questions.

Statement: for every `N` there are a real quadratic field `K` and an imaginary quadratic field `K`
whose Hilbert class field has degree greater than `N` over `K`. So there is no such bound, not even
for the real or for the imaginary quadratic fields alone.

Conventions. The Hilbert class field of `K` is the maximal abelian extension of `K` that is
unramified at all finite and all infinite places. We found no existence theorem for it in Mathlib.
So that the statement is not empty, `DegreeExceeds K N` also asserts that `K` has an unramified
abelian extension of degree greater than `N`, besides saying that every Hilbert class field of `K`
has degree greater than `N`.

Not treated: the first question (a method to find the Hilbert class field), bounds that depend on
the field, and the example in the source about `ℚ(√d, i)` and `ℚ(√-d)`.
-/

namespace OMA.S_mo_76628_c2

open NumberField

/-- `L/K` is an abelian extension of number fields, unramified at all finite and infinite places. -/
structure IsUnramifiedAbelian (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : Prop where
  abelian : IsAbelianGalois K L
  finite : ∀ (P : Ideal (𝓞 L)) [P.IsPrime], P ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 K) P
  infinite : IsUnramifiedAtInfinitePlaces K L

/-- `H` is a Hilbert class field of `K`: it is an unramified abelian extension of `K`, and every
unramified abelian extension of `K` embeds into it over `K`. -/
structure IsHilbertClassField (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra K H] : Prop where
  unramified : IsUnramifiedAbelian K H
  maximal : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
    IsUnramifiedAbelian K L → Nonempty (L →ₐ[K] H)

/-- Some unramified abelian extension of `K` has degree greater than `N`, and every Hilbert class
field of `K` has degree greater than `N`. -/
def DegreeExceeds (K : Type) [Field K] [NumberField K] (N : ℕ) : Prop :=
  (∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
    IsUnramifiedAbelian K L ∧ N < Module.finrank K L) ∧
  ∀ (H : Type) [Field H] [NumberField H] [Algebra K H],
    IsHilbertClassField K H → N < Module.finrank K H

/-- No bound on the degree of the Hilbert class field holds for all real quadratic fields, and none
holds for all imaginary quadratic fields. -/
theorem main : ∀ N : ℕ,
    (∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ IsTotallyReal K ∧ DegreeExceeds K N) ∧
    (∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ IsTotallyComplex K ∧ DegreeExceeds K N) := by
  sorry

end OMA.S_mo_76628_c2
