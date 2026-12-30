-- corrects: oeis-a275083
import Mathlib

/-!
# A275083: integers 0 or 1 modulo 4 not of the form `x^3 + y^2 + z^2`

Source: https://oeis.org/A275083
Credit: Sudharsan Rajendiran

The question: are there exactly 18 positive integers `n` congruent to 0 or 1 modulo 4 that cannot
be written as `n = x^3 + y^2 + z^2` with `x`, `y`, `z` nonnegative integers, namely the 18 listed
terms?

What changed: the original statement also said that there are infinitely many exceptions in each
of the classes 2 and 3 modulo 4, which the page does not ask. That claim is left out.

`Rep n` says that `n` is of this form.
-/

namespace OMA.S_oeis_a275083_c2

/-- `n` is of the form `x^3 + y^2 + z^2` with nonnegative integers `x, y, z`. -/
def Rep (n : ℕ) : Prop := ∃ x y z : ℕ, n = x ^ 3 + y ^ 2 + z ^ 2

/-- The 18 listed terms. -/
def known : Finset ℕ :=
  {120, 312, 813, 2136, 2680, 3224, 4404, 5340, 6420, 10060, 11320, 11824, 14008, 15856, 26544,
    28804, 34392, 47984}

/-- The exceptions are exactly the 18 listed numbers. -/
theorem main :
    ∀ n : ℕ, 0 < n → (n % 4 = 0 ∨ n % 4 = 1) → (¬ Rep n ↔ n ∈ known) := by
  sorry

end OMA.S_oeis_a275083_c2
