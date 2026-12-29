-- corrects: oeis-a369463
import Mathlib

/-!
# Numbers 12m - 1 not of the form pq + pr + qr (OEIS A369463)

Source: https://oeis.org/A369463
Credit: @jarrettbranch

A369463 lists the numbers of the form `12m - 1` with no representation as `pq + pr + qr` with
three odd primes `p ≤ q ≤ r`. It begins `11, 23, 35, 47, 59, 83, …`. The question: is this
a finite sequence, with the last term a(285) = 50688947 = 12*4224079 - 1?

What changed: the original statement was only that the sequence is finite. The last term and its
index are now stated. They imply the finiteness.

Conventions:
* `m ≥ 1`, i.e. `n ≡ 11 (mod 12)`, `n > 0`. Odd primes are primes `≠ 2`; the order `p ≤ q ≤ r`
  does not affect representability, so it is dropped.
* Control (computed): below 1.2 * 10^8 there are exactly 285 terms, the last being 50688947.
-/

namespace OMA.S_oeis_a369463_c2

/-- The set of the terms of A369463. -/
def terms : Set ℕ :=
  {n : ℕ | n % 12 = 11 ∧ ¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧
    r ≠ 2 ∧ n = p * q + p * r + q * r}

/-- The last term is 50688947, and there are 285 terms. -/
theorem main : IsGreatest terms 50688947 ∧ terms.ncard = 285 := by
  sorry

end OMA.S_oeis_a369463_c2
