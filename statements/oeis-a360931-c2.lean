-- corrects: oeis-a360931
import Mathlib

/-!
# A360931: difference with the previous term shares a factor with the term before

Source: https://oeis.org/A360931
Credit: Sudharsan Rajendiran

`a 1 = 2`, `a 2 = 3`, and for `n > 2` the term `a n` is the smallest number greater than 1 that
has not appeared and for which `|a n - a (n - 1)|` has a common factor greater than 1 with
`a (n - 2)`. The question: is the sequence a permutation of the integers greater than 1?

What changed: the original statement also listed all fixed points. The source only observes them
in the first 100000 terms. That claim is left out.

`terms k` is the list of the first `k + 2` terms, newest first. A next term always exists, so
`sInf` is never taken over the empty set. `a 0` is not used.
-/

namespace OMA.S_oeis_a360931_c2

/-- The next term after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 1 < m ∧ m ∉ l ∧ 1 < Nat.gcd (Int.natAbs ((m : ℤ) - (l.getD 0 0 : ℤ))) (l.getD 1 0)}

/-- The first `k + 2` terms, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2]
  | k + 1 => next (terms k) :: terms k

/-- A360931(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- The sequence is a permutation of the integers greater than 1. -/
theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m} := by
  sorry

end OMA.S_oeis_a360931_c2
