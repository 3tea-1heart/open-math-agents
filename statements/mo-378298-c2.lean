-- corrects: mo-378298
import Mathlib

/-!
# How far past p_n must one look for a prime q with (p_n + q)/2 prime?

Source: https://mathoverflow.net/questions/378298
Formalization: AI-generated, corrected version.
Credit: @jarrettbranch (original statement); corrected version by the Left to Solve team.

Question: for the `n`-th prime `p_n` (`p_1 = 2`), let `V(n)` be the least `k ≥ 1` such that
`(p_n + p_{n+k})/2` is prime. "Find an upper bound for `V(n)`; in particular, is
`V(n) ≤ U(n) := √(log log n) · (log n)^2`?" (the asker's conjecture, `log` natural).

What changed. The original stated only that some larger prime `q` with `(p + q)/2` prime exists,
which the source presupposes (via Goldbach) and which says nothing about `V(n)`. The statement
below is the asker's conjecture `V(n) ≤ U(n)`, read for all sufficiently large `n`: the source
gives no range, `U(n)` is defined only for `n ≥ 3` and is below `1` for the first few `n`
(`U(3) ≈ 0.37`), and the site's question text names "all sufficiently large `n`" as an admissible
range. `V(n) ≤ U(n)` is written as: some `k` with `1 ≤ k ≤ U(n)` works.

Conventions: `p_n = Nat.nth Nat.Prime (n - 1)` (Mathlib's `Nat.nth` is `0`-indexed, so
`Nat.nth Nat.Prime 0 = 2`); for `n ≥ 2` both primes are odd, so the division by `2` is exact.
-/

namespace OMA.S_mo_378298_c2

/-- The `n`-th prime, `1`-indexed: `p 1 = 2`, `p 2 = 3`, .... -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The asker's bound `U(n) = √(log log n) · (log n)^2`. -/
noncomputable def U (n : ℕ) : ℝ := Real.sqrt (Real.log (Real.log n)) * Real.log n ^ 2

/-- For all sufficiently large `n`, `V(n) ≤ U(n)`. -/
theorem main : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ U n ∧ ((p n + p (n + k)) / 2).Prime := by
  sorry

end OMA.S_mo_378298_c2
