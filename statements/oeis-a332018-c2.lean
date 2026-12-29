-- corrects: oeis-a332018
import Mathlib

/-!
# A332018: the `5x+1` map with the factors `2` and `3` removed

Source: https://oeis.org/A332018
Credit: @stoyanov-x

Let `r m` be `m` with all factors 2 and 3 removed. The map is `a n = r n` if `n` is even or
divisible by 3, and `a n = r (5 * n + 1)` otherwise. The question has two parts: every trajectory
of a positive integer is eventually periodic (it reaches 1 or enters a cycle), and there are only
finitely many cycles in total.

What changed: the original statement had only the first part. The finiteness of the number of
cycles is added.

The union of the cycles is the set of the positive periodic points of `a`. Each cycle is finite,
so there are finitely many cycles exactly when this set is finite. The value `a 1 = r 6 = 1` makes
1 a cycle of length 1.
-/

namespace OMA.S_oeis_a332018_c2

/-- Remove all factors `2` and `3` from `n`. -/
def removeTwoThree (n : ℕ) : ℕ :=
  n / (2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n)

/-- The `5x+1` map after the successive dividing steps have been removed. -/
def a (n : ℕ) : ℕ :=
  if n % 2 = 0 ∨ n % 3 = 0 then
    removeTwoThree n
  else
    removeTwoThree (5 * n + 1)

/-- Every trajectory is eventually periodic, and there are finitely many periodic points. -/
theorem main :
    (∀ n : ℕ, 0 < n → ∃ k m : ℕ, 0 < m ∧ a^[k + m] n = a^[k] n) ∧
    {n : ℕ | 0 < n ∧ n ∈ Function.periodicPts a}.Finite := by
  sorry

end OMA.S_oeis_a332018_c2
