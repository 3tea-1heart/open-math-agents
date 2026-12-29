-- corrects: oeis-a373998
import Mathlib

/-!
# OEIS A373998: coprime to the two previous terms, not to all earlier ones

Source: https://oeis.org/A373998
Credit: Sudharsan Rajendiran

A373998: `a(1) = 1`, `a(2) = 2`, `a(3) = 3`, `a(4) = 5`; for `n > 4`, `a(n)` is the smallest unused
positive number that is coprime to `a(n-1)` and `a(n-2)` but has a common factor with at least one of
`a(1), ..., a(n-3)`. The question (conjecture of Scott R. Shannon, June 2024): is the sequence a
permutation of the positive integers?

What changed: the original statement also said that the six known fixed points are the only ones and
that the primes appear in increasing order. The page only reports these as observations. They are
left out.

Conventions: `terms k` is the list `[a(k+4), ..., a(1)]` (newest first). For `L = [a(n-1), a(n-2),
a(n-3), ...]` the next term is the least `m > 0` not in `L`, coprime to `L[0]` and `L[1]`, with
`1 < gcd(m, x)` for some `x ∈ L.drop 2`. The offset is 1; the value at `n = 0` is junk and is excluded.
-/

namespace OMA.S_oeis_a373998_c2

/-- The next term after the newest-first list `L = [a(n-1), a(n-2), a(n-3), ...]`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.Coprime m (L.getD 0 0) ∧ Nat.Coprime m (L.getD 1 0) ∧
    ∃ x ∈ L.drop 2, 1 < Nat.gcd m x}

/-- `terms k = [a(k+4), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [5, 3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A373998(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n ≤ 4 then [1, 2, 3, 5].getD (n - 1) 0 else (terms (n - 4)).headD 0

/-- The sequence is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n} := by
  sorry

end OMA.S_oeis_a373998_c2
