-- corrects: oeis-a330024
import Mathlib

/-!
# A330024: zeros in the decimal expansion of `2 ^ n`

Source: https://oeis.org/A330024
Credit: @jarrettbranch

Let `z n` be the number of digits 0 in the decimal expansion of `2 ^ n`, and `a n = ⌊n / z n⌋`,
with `a n = 0` if `z n = 0`. The question: is `a n = 33` for all sufficiently large `n`?

What changed: the original statement was the related conjecture that each digit occurs exactly `m`
times in only finitely many powers of 2. It does not give the value 33.

The division of natural numbers rounds down, and `n / 0 = 0`, which is the convention of the page.
-/

namespace OMA.S_oeis_a330024_c2

/-- `n` divided by the number of zeros in the decimal expansion of `2 ^ n`, rounded down. -/
def a (n : ℕ) : ℕ := n / (Nat.digits 10 (2 ^ n)).count 0

/-- The sequence is eventually constant, equal to 33. -/
theorem main :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a n = 33 := by
  sorry

end OMA.S_oeis_a330024_c2
