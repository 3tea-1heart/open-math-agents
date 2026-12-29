import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Bézout's theorem for non-proper intersections

Question by Josh Zahl, https://mathoverflow.net/questions/130013
Credit for the prior translation in PR #227793 goes to @SirMacke.
This strengthening and its proof are by @Polymath45.

A one-dimensional variety plus embedded points means that each irreducible component
is a curve and the scheme is reduced at the generic point of each component. This
is the usual reduced-variety interpretation of the question. Embedded points are
the distinct nonminimal associated primes of the coordinate ring. They are automatically
maximal in this setting, and are counted without multiplicity. The inequality also
covers the empty scheme and zero or constant input polynomials.
-/

namespace OMA.S_mo_130013

open MvPolynomial

theorem main : ∀ P : Fin 4 → MvPolynomial (Fin 4) ℂ,
    (∀ p ∈ (Ideal.span (Set.range P)).minimalPrimes,
      ringKrullDim (MvPolynomial (Fin 4) ℂ ⧸ p) = 1) →
    (∀ p ∈ (Ideal.span (Set.range P)).minimalPrimes,
      ∀ _ : p.IsPrime, IsReduced (Localization.AtPrime p ⧸
        (Ideal.span (Set.range P)).map (algebraMap _ (Localization.AtPrime p)))) →
    (associatedPrimes (MvPolynomial (Fin 4) ℂ)
        (MvPolynomial (Fin 4) ℂ ⧸ Ideal.span (Set.range P)) \
      (Ideal.span (Set.range P)).minimalPrimes).ncard ≤ ∏ j, (P j).totalDegree := by
  sorry

end OMA.S_mo_130013
