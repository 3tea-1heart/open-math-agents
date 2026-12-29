-- corrects: oeis-a087711
import Mathlib

/-!
# OEIS A087711: smallest m such that m - n and m + n are both prime

Source: https://oeis.org/A087711
Credit: Sudharsan Rajendiran

For `n ≥ 1`, let `m` range over the integers greater than `n`, and let
* `a(n)` be the smallest `m` such that `m - n` and `m + n` are both prime;
* `b(n)` be the smallest `m` such that `phi(m-n) + sigma(m+n) = 2m`;
* `c(n)` be the smallest `m` such that `phi(m+n) + sigma(m-n) = 2m`;
* `d(n)` be the smallest `m` such that `phi(m-n) + sigma(m+n) = phi(m+n) + sigma(m-n)`.

Conjecture (Jahangeer Kholdi and Farideh Firoozbakht, 2014): `a(n) = b(n) = c(n) = d(n)` for every
positive integer `n`. The existence of `a(n)`, i.e. that `2n` is a difference of two primes, is
part of the claim.

The entry prints `2n` twice where `2m` is meant: with `n < m`, `sigma(m+n) > 2n`, so the printed
equation for `b(n)` has no solution. This version uses `2m`, as the question on the site does.

What changed: the original statement defined `a n` by `sInf`, which is `0` when no such `m`
exists, so it held for such an `n` by a junk value. Here one number `m` is asked to be the least
element of all four sets, which includes its existence.

Conventions: `n < m` makes the natural subtraction `m - n` exact; `phi` is `Nat.totient` and
`sigma` is `ArithmeticFunction.sigma 1`.
-/

namespace OMA.S_oeis_a087711_c2

/-- For every `n ≥ 1` the four minima `a(n)`, `b(n)`, `c(n)`, `d(n)` exist and are equal. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ,
      IsLeast {k : ℕ | n < k ∧ (k - n).Prime ∧ (k + n).Prime} m ∧
      IsLeast {k : ℕ | n < k ∧
        Nat.totient (k - n) + ArithmeticFunction.sigma 1 (k + n) = 2 * k} m ∧
      IsLeast {k : ℕ | n < k ∧
        Nat.totient (k + n) + ArithmeticFunction.sigma 1 (k - n) = 2 * k} m ∧
      IsLeast {k : ℕ | n < k ∧
        Nat.totient (k - n) + ArithmeticFunction.sigma 1 (k + n) =
          Nat.totient (k + n) + ArithmeticFunction.sigma 1 (k - n)} m := by
  sorry

end OMA.S_oeis_a087711_c2
