-- corrects: oeis-a349500
import Mathlib

/-!
# A349500: two consecutive harmonic numbers

Source: https://oeis.org/A349500
Credit: @trnorga

A harmonic (Ore) number is a positive integer whose divisors have an integer harmonic mean. The
question: are there two consecutive integers that are both harmonic numbers? `main` says that
there are none.

What changed: the original statement was Ore's conjecture that 1 is the only odd harmonic number.
It implies that there is no such pair, but it is not the question: an odd harmonic number alone
would not give a pair.

The harmonic mean of the divisors of `n` is `n * τ(n) / σ(n)`, so it is an integer when `σ(n)`
divides `n * τ(n)`. An explicit pair would prove the negation of `main`.
-/

namespace OMA.S_oeis_a349500_c2

/-- `n` is a harmonic divisor number, that is, an Ore number (A001599): `n` is positive and
the harmonic mean `n * tau(n) / sigma(n)` of its divisors is an integer. -/
def IsHarmonic (n : ℕ) : Prop :=
  0 < n ∧ n.divisors.sum (fun d => d) ∣ n * n.divisors.card

/-- No two consecutive integers are both harmonic numbers. -/
theorem main :
    ∀ n : ℕ, IsHarmonic n → ¬ IsHarmonic (n + 1) := by
  sorry

end OMA.S_oeis_a349500_c2
