-- corrects: oeis-a356431
import Mathlib

/-!
# A356431: least unused number sharing a factor with `a (n - 1)` and with its number of divisors

Source: https://oeis.org/A356431
Credit: Sudharsan Rajendiran

`a 1 = 1`, `a 2 = 2`, and for `n > 2` the term `a n` is the smallest positive integer not
occurring earlier that shares a factor greater than 1 with `a (n - 1)` and shares a factor greater
than 1 with the number of divisors of `a (n - 1)`. The question: does every positive integer
appear, that is, is the sequence a permutation of the positive integers?

What changed: the original statement also said that the only fixed points are 1 and 2. The source
only mentions this as likely. It is left out.

`terms k` is the list of the first `k + 2` terms, newest first. `a 0 = 0` is not used.
-/

namespace OMA.S_oeis_a356431_c2

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (l.headD 0) ∧
    1 < Nat.gcd k (Nat.divisors (l.headD 0)).card}

/-- The first `k + 2` terms of A356431, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A356431(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

/-- The sequence is a permutation of the positive integers. -/
theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a356431_c2
