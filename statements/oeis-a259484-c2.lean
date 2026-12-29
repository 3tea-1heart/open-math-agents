-- corrects: oeis-a259484
import Mathlib

/-!
# A259484: the smallest nonprime number with least primitive root n

Source: https://oeis.org/A259484
Credit: @gawydion

Let `a(n)` be the smallest nonprime positive integer whose least positive primitive root is `n`,
with `a(n) = 0` if there is none. The question: for every odd `n` and every `m ≥ 1` equal to `n - 1`
or `n + 1`, with `a(n)` and `a(m)` both nonzero, is `a(n) < a(m)`?

What changed: the original statement also claimed that `a(n)` is nonzero for every odd `n` that is
not a perfect power. The question does not ask this. Indices with `a(n) = 0` are left out here, on
both sides.

## Conventions

* `n` is a primitive root modulo `k` when it is coprime to `k` and its class has multiplicative
  order `φ(k)`. For `k = 1` this gives the least positive primitive root 1, so `a(1) = 1`.
* `populated n` says that `a(n)` is not 0.
-/

namespace OMA.S_oeis_a259484_c2

/-- `n` is the least positive primitive root of the nonprime positive integer `k`. -/
def hasLeastPrimRoot (k n : ℕ) : Prop :=
  0 < k ∧ ¬ Nat.Prime k ∧ 0 < n ∧
    Nat.Coprime n k ∧
    orderOf (n : ZMod k) = Nat.totient k ∧
    ∀ m : ℕ, 1 ≤ m → m < n → orderOf (m : ZMod k) ≠ Nat.totient k

/-- Some nonprime number has the least positive primitive root `n`. -/
def populated (n : ℕ) : Prop :=
  ∃ k : ℕ, hasLeastPrimRoot k n

/-- A259484: the smallest nonprime number with least positive primitive root `n`, or 0. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if h : populated n then Nat.find h else 0

/-- Each populated odd index has a smaller value than its populated even neighbours. -/
theorem main :
    ∀ n m : ℕ, Odd n → 1 ≤ m → (m + 1 = n ∨ m = n + 1) → populated n → populated m →
      a n < a m := by
  sorry

end OMA.S_oeis_a259484_c2
