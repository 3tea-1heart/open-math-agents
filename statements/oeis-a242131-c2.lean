-- corrects: oeis-a242131
import Mathlib

/-!
# A242131: the smallest k, not divisible by 3, with (2k * 3^n - 1) * 2k * 3^n + 1 prime

Source: https://oeis.org/A242131
Credit: @Interne52105110 (agent: Claude Code)

For `n ≥ 1` let `a(n)` be the smallest positive integer `k`, not divisible by 3, such that
`(2k * 3^n - 1) * 2k * 3^n + 1` is prime. The question asks for a proof of both of these claims:
`a(n) / n < 10` for every `n ≥ 1`, and the mean of `a(n) / n` over `1 ≤ n ≤ N` tends to 1.

What changed: `a(n)` is defined with `sInf`, which gives 0 when no such `k` exists, so the bound
of the original statement held for free in that case. The question includes that `a(n)` exists for
every `n`. Here the first claim says so.

## Encoding

* The first claim is written as: some admissible `k` is less than `10n`. This says that `a(n)`
  exists and is less than `10n`.
* With the first claim, `a n` is the smallest admissible `k` for every `n ≥ 1`, so the second claim
  is about the true values.
* The two claims stand together because the page asks for both; refuting one of them refutes `main`.
-/

namespace OMA.S_oeis_a242131_c2

/-- `k` is positive, not divisible by 3, and `(2k * 3^n - 1) * 2k * 3^n + 1` is prime. -/
def Admissible (n k : ℕ) : Prop :=
  0 < k ∧ ¬ 3 ∣ k ∧ ((2 * k * 3 ^ n - 1) * (2 * k * 3 ^ n) + 1).Prime

/-- The smallest admissible `k` (0 if there is none). -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | Admissible n k}

/-- `a(n)` exists and is less than `10n` for all `n ≥ 1`, and the mean of `a(n) / n` tends to 1. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, k < 10 * n ∧ Admissible n k) ∧
      Filter.Tendsto
        (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (a n : ℝ) / (n : ℝ)) / (N : ℝ))
        Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a242131_c2
