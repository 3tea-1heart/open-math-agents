-- corrects: oeis-a348033
import Mathlib

/-!
# A348033: unitary divisors `d` of `n` with `d * σ(d) = n`

Source: https://oeis.org/A348033
Credit: Sudharsan Rajendiran

Let `a n` be the number of unitary divisors `d` of `n` with `d * σ(d) = n`. The question: is
`a x = 0` for every term `x > 1` of A019278?

What changed: the original statement took for A019278 the numbers with `σ(σ(x)) = 2 x`. The page
says `x > 1`, so 1 must be a term, and `σ(σ(1)) = 1` is not 2. Here A019278 is the list of the
numbers `x` that divide `σ(σ(x))`, which contains 1.

A divisor `d` of `n` is unitary when `d` and `n / d` are coprime.
-/

namespace OMA.S_oeis_a348033_c2

open ArithmeticFunction

/-- A348033(n): the number of unitary divisors `d` of `n` with `sigma(d) * d = n`. -/
def a (n : ℕ) : ℕ :=
  (n.divisors.filter (fun d => Nat.Coprime d (n / d) ∧ sigma 1 d * d = n)).card

/-- No term `x > 1` of A019278 has a unitary divisor `d` with `d * σ(d) = x`. -/
theorem main :
    ∀ x : ℕ, 1 < x → x ∣ sigma 1 (sigma 1 x) → a x = 0 := by
  sorry

end OMA.S_oeis_a348033_c2
