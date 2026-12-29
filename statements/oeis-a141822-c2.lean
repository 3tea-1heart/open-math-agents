-- corrects: oeis-a141822
import Mathlib

/-!
# A141822: fractions k/n with all partial quotients at most 2

Source: https://oeis.org/A141822
Credit: @JeremyDevs

For `n ≥ 2` let `a(n)` be the least `A` such that some `k` with `1 ≤ k < n` and `gcd(k, n) = 1` has
all partial quotients of the continued fraction of `k/n` at most `A`. The question: is there an
`N0` such that `a(n) = 2` for all `n > N0`?

What changed: the original statement was Zaremba's conjecture, `a(n) ≤ 5` for all `n`. The source
gives it as a related statement, and says that it does not answer the question.

## Conventions

* For `0 < k < n` the continued fraction `[0; b_1, ..., b_s]` of `k/n` is the one given by the
  Euclidean algorithm. `cfMax k n` is the largest of the `b_i`.
* The last partial quotient is at least 2, so `a(n) ≥ 2` always, and `a(n) = 2` says that some `k`
  has `cfMax k n ≤ 2`.

## Not covered

Zaremba's conjecture, and the largest `n` with `a(n) = 4` and with `a(n) = 5`.
-/

namespace OMA.S_oeis_a141822_c2

/-- The largest partial quotient in the continued fraction of k/n (computed by the Euclidean
algorithm); 0 for k = 0. -/
def cfMax (k n : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | k + 1 => max (n / (k + 1)) (cfMax (n % (k + 1)) (k + 1))
termination_by k
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

/-- For every large `n` some `k` coprime to `n` has all partial quotients of `k/n` at most 2. -/
theorem main : ∃ N0 : ℕ, ∀ n : ℕ, N0 < n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Coprime k n ∧ cfMax k n ≤ 2 := by
  sorry

end OMA.S_oeis_a141822_c2
