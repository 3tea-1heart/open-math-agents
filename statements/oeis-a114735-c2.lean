-- corrects: oeis-a114735
import Mathlib

/-!
# A114735: the least odd index of a flat cyclotomic polynomial of order 5 and of order 6

Source: https://oeis.org/A114735

The cyclotomic polynomial `Phi_k` is flat if all its coefficients are in `{-1, 0, 1}`. For odd `k`
its order is the number of distinct prime factors of `k`. The question: are
`746443728915 = 3 * 5 * 31 * 929 * 1727939` and
`7800513423460801052132265 = 3 * 5 * 31 * 929 * 1727941 * 10450224300389` the least odd `k` for
which `Phi_k` is flat of order 5 and of order 6?

What changed: the original statement asked whether flat cyclotomic polynomials of every order exist.
That is another question. Here the two conjectured least values are stated.

The negation of `main` says that one of the two polynomials is not flat, or that a smaller odd `k`
of the same order gives a flat one.
-/

namespace OMA.S_oeis_a114735_c2

/-- All coefficients of the `k`-th cyclotomic polynomial are in `{-1, 0, 1}`. -/
def Flat (k : ℕ) : Prop :=
  ∀ i : ℕ, ((Polynomial.cyclotomic k ℤ).coeff i).natAbs ≤ 1

/-- The least odd `k` with `Phi_k` flat of order 5, and the least one of order 6. -/
theorem main :
    IsLeast {k : ℕ | Odd k ∧ k.primeFactors.card = 5 ∧ Flat k} 746443728915 ∧
    IsLeast {k : ℕ | Odd k ∧ k.primeFactors.card = 6 ∧ Flat k} 7800513423460801052132265 := by
  sorry

end OMA.S_oeis_a114735_c2
