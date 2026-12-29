-- corrects: oeis-a372975
import Mathlib

/-!
# OEIS A372975: EKG-like sequence with omega(a(n)) different from omega(a(n-1))

Source: https://oeis.org/A372975
Credit: Sudharsan Rajendiran

A372975 (offset 1): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest unused positive
number such that `a(n)` shares a factor with `a(n-1)` while `omega(a(n)) ≠ omega(a(n-1))`, where
`omega` is the number of distinct prime factors (A001221). The question: is the sequence a
permutation of the positive integers?

What changed: the original statement also contained the secondary question of the page, that the
eleven known fixed points are the only ones. It is left out.

Conventions: `omega k` is `k.primeFactors.card`; sharing a factor is `1 < Nat.gcd k a(n-1)`. The next
term is the `sInf` of the set of admissible `k` (positive, unused). `terms k` lists the first `k + 2`
terms, newest first. A permutation of the positive integers is stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a372975_c2

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (l.headD 0) ∧
    k.primeFactors.card ≠ (l.headD 0).primeFactors.card}

/-- The first `k + 2` terms of A372975, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A372975(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a372975_c2
