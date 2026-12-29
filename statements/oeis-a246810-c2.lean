-- corrects: oeis-a246810
import Mathlib

/-!
# A246810: the number of primes between prime(m) and prime(m)^(1 + 1/m)

Source: https://oeis.org/A246810
Credit: @JeremyDevs

For `m ≥ 1` let `np(m)` be the number of primes `p` with `prime(m) < p < prime(m)^(1 + 1/m)`. The
question: is there, for every `n ≥ 1`, some `m ≥ 1` with `np(m) = n`?

What changed: the original statement was Firoozbakht's conjecture, `np(m) ≥ 1` for every `m`. The
source calls it a different question.

## Conventions

* `pr k` is the `k`-th prime, with `pr 1 = 2`. `Nat.nth` counts from 0.
* Both inequalities are strict. The power is the real power.
* The set of primes counted is bounded, hence finite, so `Set.ncard` is its number of elements.
-/

namespace OMA.S_oeis_a246810_c2

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The number of primes strictly between `prime(m)` and `prime(m)^(1 + 1/m)`. -/
noncomputable def np (m : ℕ) : ℕ :=
  Set.ncard {p : ℕ | p.Prime ∧ pr m < p ∧ (p : ℝ) < (pr m : ℝ) ^ (1 + 1 / (m : ℝ))}

/-- Every `n ≥ 1` is a value of `np`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ np m = n := by
  sorry

end OMA.S_oeis_a246810_c2
