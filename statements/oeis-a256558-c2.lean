-- corrects: oeis-a256558
import Mathlib

/-!
# A256558: Number of ways to write n = p + floor(k*(k+1)/4), where p is a prime and k is a positive integer.

Source: https://oeis.org/A256558
Credit: @divmxnd0x

The question, part (i) of the conjecture of Zhi-Wei Sun in the entry: can every integer `n > 1` be
written as `n = p + floor(k*(k+1)/4)` with `p` prime and `k` a positive integer?

What changed: the original statement also contained part (ii) of the entry, on
`p + floor((k^2 - 1)/m)`. The page does not ask it, and it is left out.

Formalization notes:
* `floor` of a quotient of natural numbers is natural-number division in `ℕ`.
* With this definition the number of representations for `n = 1, ..., 20` is
  0, 1, 2, 1, 2, 2, 2, 3, 1, 3, 1, 4, 2, 3, 1, 3, 3, 3, 2, 4 (data of A256558).
-/

namespace OMA.S_oeis_a256558_c2

/-- Part (i), the question of the page. -/
theorem main :
    ∀ n : ℕ, 1 < n → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p + k * (k + 1) / 4 := by
  sorry

end OMA.S_oeis_a256558_c2
