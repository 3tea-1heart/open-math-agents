-- corrects: oeis-a260418
import Mathlib

/-!
# A260418: Number of ways to write 12*n+5 as 4*x^4 + 4*y^2 + z^2, where x is a nonnegative integer, and y and z are positive integers.

Source: https://oeis.org/A260418
Credit: @divmxnd0x

The question, part (i) of the conjecture of Zhi-Wei Sun in the entry: is `a(n) > 0` for all
`n = 0, 1, 2, ...`, and is `a(n) = 1` only for
`n = 0, 4, 54, 159, 289, 999, 1175, 1404, 16391, 39688`?

What changed: the original statement also contained parts (ii) and (iii) of the entry, on
`3x^4 + 24y^2 + z^2` and `3x^4 + 9y^2 + z^2`. The page does not ask them, and they are left out.

Formalization notes:
* `a n` counts triples `(x, y, z)` with `x ≥ 0`, `y, z ≥ 1`; each coordinate of a solution is at
  most `12n + 5`, so counting inside `range (12n + 6)` gives the full count.
* With this definition `a 0, ..., a 19` = 1, 2, 2, 2, 1, 3, 2, 4, 3, 2, 3, 2, 5, 2, 3, 3, 2, 4, 3, 3
  (data of A260418), and the `n < 2000` with `a n ≤ 1` are 0, 4, 54, 159, 289, 999, 1175, 1404.
-/

namespace OMA.S_oeis_a260418_c2

/-- A260418(n): the number of `(x, y, z)`, `x ≥ 0`, `y, z ≥ 1`, with `12n + 5 = 4x^4 + 4y^2 + z^2`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (12 * n + 6) ×ˢ Finset.range (12 * n + 6) ×ˢ Finset.range (12 * n + 6)).filter
    fun t => 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ 12 * n + 5 = 4 * t.1 ^ 4 + 4 * t.2.1 ^ 2 + t.2.2 ^ 2).card

/-- Part (i), the question of the page. -/
theorem main :
    (∀ n : ℕ, 0 < a n) ∧
      (∀ n : ℕ, a n = 1 ↔
        n ∈ ({0, 4, 54, 159, 289, 999, 1175, 1404, 16391, 39688} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a260418_c2
