-- corrects: oeis-a119018
import Mathlib

/-!
# A119018: smallest unused number sharing a factor with n and with a(n-1)

Source: https://oeis.org/A119018
Credit: @jarrettbranch

The sequence starts with `a(1) = 1` and `a(2) = 2`. For `n ≥ 3`, `a(n)` is the smallest positive
integer not yet used that has a common factor with `n` and one with `a(n-1)`. It begins 1, 2, 6, 4,
10, 8, 14, 12, 3, 15. The question: does every integer greater than 1 occur?

What changed: the original statement applied the rule already at `n = 2`, where no integer has a
common factor with `a(1) = 1`. The infimum of the empty set then gave `a(2) = 0`, and the sequence
that followed was another one. Here `a(2) = 2` is given, as in the question.

`terms n` is the list `[a(1), ..., a(n+2)]`. The next term `a(n+3)` is the least element of a set
that is not empty: it contains all large multiples of `(n+3) * a(n+2)`, and `a(n+2) ≥ 2`.
-/

namespace OMA.S_oeis_a119018_c2

/-- `terms n = [a(1), ..., a(n+2)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | n + 1 =>
    let L := terms n
    L ++ [sInf {m | 1 ≤ m ∧ m ∉ L ∧ Nat.gcd m (n + 3) ≠ 1 ∧ Nat.gcd m (L.getLast?.getD 1) ≠ 1}]

/-- Every integer greater than 1 occurs in the sequence. -/
theorem main : ∀ m : ℕ, 2 ≤ m → ∃ n : ℕ, m ∈ terms n := by
  sorry

end OMA.S_oeis_a119018_c2
