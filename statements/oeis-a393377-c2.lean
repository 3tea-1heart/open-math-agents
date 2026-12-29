-- corrects: oeis-a393377
import Mathlib

/-!
# A393377: Mahler measure of irreducible polynomials with coefficients -1, 0, 1

Source: https://oeis.org/A393377
Credit: @max-otc

The question: does every irreducible, non-cyclotomic polynomial of any degree, other than `x` and
`-x`, with all coefficients in `{-1, 0, 1}`, have Mahler measure at least
`λ = 1.17628081825991750654407...`?

What changed: the original statement did not ask that the polynomial be irreducible. It covered
more polynomials, so a counterexample to it would not answer the question.

## Conventions

* The Mahler measure is the absolute value of the leading coefficient times the product of
  `max 1 |z|` over the complex roots `z`, with multiplicity.
* The constant `λ` is defined as the Mahler measure of Lehmer's polynomial of degree 10, which has
  the printed decimals.
* Non-cyclotomic means different from every cyclotomic polynomial and from its opposite.
-/

namespace OMA.S_oeis_a393377_c2

open Polynomial

/-- Mahler measure of an integer polynomial. -/
noncomputable def mahler (p : ℤ[X]) : ℝ :=
  |(p.leadingCoeff : ℝ)| *
    (((p.map (Int.castRingHom ℂ)).roots).map (fun z => max 1 ‖z‖)).prod

/-- Lehmer's polynomial X^10+X^9-X^7-X^6-X^5-X^4-X^3+X+1. -/
noncomputable def lehmer : ℤ[X] :=
  X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

/-- Every such polynomial has Mahler measure at least that of Lehmer's polynomial. -/
theorem main :
    ∀ p : ℤ[X], (∀ i, p.coeff i ∈ ({-1, 0, 1} : Set ℤ)) → Irreducible p →
      p ≠ X → p ≠ -X → (∀ n : ℕ, p ≠ cyclotomic n ℤ ∧ p ≠ -cyclotomic n ℤ) →
      mahler lehmer ≤ mahler p := by
  sorry

end OMA.S_oeis_a393377_c2
