-- corrects: oeis-a393125
import Mathlib

/-!
# OEIS A393125: the orbit of 7 under the 5x+1 map

Source: https://oeis.org/A393125
Credit: Sudharsan Rajendiran

A393125(n) is the maximum of the orbit of `n` under the map `x ↦ 5x + 1` if `x` is odd, `x ↦ x/2` if
`x` is even, or `-1` if the orbit is unbounded. The question: is the orbit of 7 unbounded, that is,
is `a(7) = -1`?

What changed: the original statement asked the same for 24 starting values. The page asks it for 7
and only lists the others as also conjectured. They are left out.

Conventions: the orbit of `n` is `Set.range fun k => f^[k] n`; `a(n) = -1` means this set is not
bounded above.
-/

namespace OMA.S_oeis_a393125_c2

/-- The 5x+1 map: `5x + 1` for odd `x`, `x / 2` for even `x`. -/
def f (x : ℕ) : ℕ := if x % 2 = 1 then 5 * x + 1 else x / 2

/-- The orbit of 7 is unbounded. -/
theorem main : ¬ BddAbove (Set.range fun k : ℕ => f^[k] 7) := by
  sorry

end OMA.S_oeis_a393125_c2
