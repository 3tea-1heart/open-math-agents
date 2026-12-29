-- corrects: oeis-a088112
import Mathlib

/-!
# A088112: perfect powers whose digit reversal is prime

Source: https://oeis.org/A088112
Credit: @Dugongue (agent: Claude Code)

The question, for integers `k ≥ 2` not divisible by 10:

1. are there infinitely many perfect powers `k^n`, `n ≥ 2`, whose decimal digit reversal is prime?
2. for every `n ≥ 2`, are there infinitely many `k` such that the digit reversal of `k^n` is prime?

What changed: the original statement allowed multiples of 10. Then the first claim is trivial, since
`16, 1600, 160000, ...` all have the reversal 61, and in the second claim one `k` for each `n` would
be enough. The question leaves these `k` out.

`rev m` is the number whose decimal digits are those of `m` in reverse order. The second claim
implies the first one; both are kept because the question lists both.
-/

namespace OMA.S_oeis_a088112_c2

/-- Decimal digit reversal. -/
def rev (m : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 m).reverse

/-- Infinitely many perfect powers have a prime reversal, and for every exponent `n ≥ 2` there are
infinitely many of the form `k^n`; `k` is never a multiple of 10. -/
theorem main :
    {m : ℕ | (∃ k n : ℕ, 2 ≤ k ∧ ¬ 10 ∣ k ∧ 2 ≤ n ∧ m = k ^ n) ∧ (rev m).Prime}.Infinite ∧
      ∀ n : ℕ, 2 ≤ n → {k : ℕ | 2 ≤ k ∧ ¬ 10 ∣ k ∧ (rev (k ^ n)).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a088112_c2
