-- corrects: oeis-a020735
import Mathlib

/-!
# A020735: every odd n ≥ 5 is m^2 + m + p with m ≥ 1 and p prime (Sun's conjecture)

Source: https://oeis.org/A020735
Credit: @Nealanio

The question: can every odd integer `n ≥ 5` be written as `n = m^2 + m + p` with an integer
`m ≥ 1` and a prime `p`?

What changed: the original statement allowed `m = 0`, which makes the claim trivial for every
prime `n`. The site's question takes `m ≥ 1`; the entry itself does not say which `m` are allowed.

The negation of `main` gives an odd `n ≥ 5` with no such representation. For the smallest case,
`5 = 1^2 + 1 + 3`.
-/

namespace OMA.S_oeis_a020735_c2

/-- Every odd `n ≥ 5` is `m^2 + m + p` with `m ≥ 1` and `p` prime. -/
theorem main : ∀ n : ℕ, n % 2 = 1 → 5 ≤ n →
    ∃ m p : ℕ, 1 ≤ m ∧ Nat.Prime p ∧ n = m ^ 2 + m + p := by
  sorry

end OMA.S_oeis_a020735_c2
