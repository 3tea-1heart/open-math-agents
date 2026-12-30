-- corrects: oeis-a387231
import Mathlib

/-!
# A387231: least unused number sharing a factor with, or coprime to, the previous term

Source: https://oeis.org/A387231
Credit: Sudharsan Rajendiran

`a 1 = 1`, `a 2 = 2`, and for `n > 2` the term `a n` is the smallest unused positive integer that
shares a factor greater than 1 with `a (n - 1)` if `a (n - 1) > a (n - 2)`, and that is coprime to
`a (n - 1)` if `a (n - 1) < a (n - 2)`. The question: is the sequence a permutation of the
positive integers?

What changed: the original statement also said that there is no fixed point besides twelve known
ones. The page only mentions this as likely. It is left out.

`terms k` is the list of the first `k + 2` terms, newest first. A next term always exists, so
`sInf` is never taken over the empty set. `a 0 = 0` is not used.
-/

namespace OMA.S_oeis_a387231_c2

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧
    ((l.getD 1 0 < l.headD 0 ∧ 1 < Nat.gcd m (l.headD 0)) ∨
      (l.headD 0 < l.getD 1 0 ∧ Nat.gcd m (l.headD 0) = 1))}

/-- The first `k + 2` terms of A387231, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A387231(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

/-- The sequence is a permutation of the positive integers. -/
theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a387231_c2
