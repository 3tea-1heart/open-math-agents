-- corrects: oeis-a117581
import Mathlib

/-!
# A117581: the largest n with n and n - 1 both prime(k)-smooth, for 21 ≤ k ≤ 33

Source: https://oeis.org/A117581
Credit: Sudharsan Rajendiran

`a(k)` is the largest integer `n` such that all prime factors of `n` and of `n - 1` are at most the
`k`-th prime. The question: is it true that `a(21) = 2286831727304145`,
`a(22) = ... = a(26) = 9591468737351909376`, `a(27) = ... = a(32) = 19316158377073923834001` and
`a(33) = 124225935845233319439174`?

What changed: the original statement assumed an effective abc conjecture. Under that hypothesis the
values are already known. The question asks for an unconditional proof, so the hypothesis is
removed.

## Conventions

* `m` is `p`-smooth when every prime factor of `m` is at most `p`, so 1 is smooth. `m ≥ 2` keeps
  `m - 1 ≥ 1`.
* The set of these `m` is finite (Størmer) and contains 2, so its `sSup` in `ℕ` is its largest
  element.
* The `k`-th prime is `Nat.nth Nat.Prime (k - 1)`.
-/

namespace OMA.S_oeis_a117581_c2

/-- `m` is `p`-smooth: every prime factor of `m` is at most `p`. -/
def Smooth (p m : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p

/-- A117581(k): the largest `m ≥ 2` with `m` and `m - 1` both `prime(k)`-smooth. -/
noncomputable def a (k : ℕ) : ℕ :=
  sSup {m : ℕ | 2 ≤ m ∧ Smooth (Nat.nth Nat.Prime (k - 1)) m ∧
    Smooth (Nat.nth Nat.Prime (k - 1)) (m - 1)}

/-- The thirteen values, without hypothesis. -/
theorem main :
    a 21 = 2286831727304145 ∧
      (∀ k : ℕ, 22 ≤ k → k ≤ 26 → a k = 9591468737351909376) ∧
      (∀ k : ℕ, 27 ≤ k → k ≤ 32 → a k = 19316158377073923834001) ∧
      a 33 = 124225935845233319439174 := by
  sorry

end OMA.S_oeis_a117581_c2
