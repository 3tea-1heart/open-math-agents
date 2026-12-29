-- corrects: oeis-a354727
import Mathlib

/-!
# A354727: least unused number sharing a factor with the previous term, new signed difference

Source: https://oeis.org/A354727
Credit: Sudharsan Rajendiran

`a 1 = 1`, `a 2 = 2`, and for `n > 2` the term `a n` is the smallest positive integer that has not
yet appeared, shares a factor greater than 1 with `a (n - 1)` and gives a signed difference
`a n - a (n - 1)` different from all earlier differences. The question: is the sequence a
permutation of the positive integers?

What changed: the original statement also said that there is no fixed point besides eight known
ones. The source only mentions this as an observation. It is left out.

`terms k` is the list of the first `k + 2` terms, newest first. A next term always exists, so
`sInf` is never taken over the empty set. `a 0 = 0` is not used.
-/

namespace OMA.S_oeis_a354727_c2

/-- The signed differences `a(k) - a(k-1)` of the terms in `l` (listed newest first). -/
def diffs (l : List ℕ) : List ℤ :=
  (l.zip l.tail).map fun p => (p.1 : ℤ) - p.2

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0) ∧
    (m : ℤ) - (l.headD 0 : ℤ) ∉ diffs l}

/-- The first `k + 2` terms of A354727, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A354727(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

/-- The sequence is a permutation of the positive integers. -/
theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a354727_c2
