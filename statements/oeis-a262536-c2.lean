-- corrects: oeis-a262536
import Mathlib

/-!
# A262536: a lower bound for |x^n + y^n - z^n|

Source: https://oeis.org/A262536
Credit: @jarrettbranch

The question (Zhi-Wei Sun, part (i) of a conjecture): is `|x^n + y^n - z^n| ≥ 2^n - 2` for all
integers `n > 3` and `x, y, z > 0` with `{x, y} ≠ {1, z}`, except for `n = 5`, `{x, y} = {13, 16}`,
`z = 17`?

What changed: the original statement joined this with parts (ii) and (iii) of the conjecture, on
primes between `x^n + y^n` or `x^n - y^n` and `z^n`. A counterexample to one of those would have
refuted it without answering the question. Here only part (i) is stated.

## Conventions

* Unordered pairs are compared as `Sym2 ℕ`: `s(x, y) ≠ s(1, z)`.
* The absolute value is taken in `ℤ`. In the exceptional case, `13^5 + 16^5 - 17^5 = 12`.

## Not covered

Parts (ii) and (iii).
-/

namespace OMA.S_oeis_a262536_c2

/-- The single exception `n = 5`, `{x, y} = {13, 16}`, `z = 17`. -/
def Exception (n x y z : ℕ) : Prop := n = 5 ∧ s(x, y) = s(13, 16) ∧ z = 17

/-- `|x^n + y^n - z^n|` is at least `2^n - 2` for `n > 3`, outside the trivial cases and the single
exception. -/
theorem main :
    ∀ n x y z : ℕ, 3 < n → 0 < x → 0 < y → 0 < z → s(x, y) ≠ s(1, z) → ¬ Exception n x y z →
      (2 : ℤ) ^ n - 2 ≤ |(x : ℤ) ^ n + (y : ℤ) ^ n - (z : ℤ) ^ n| := by
  sorry

end OMA.S_oeis_a262536_c2
