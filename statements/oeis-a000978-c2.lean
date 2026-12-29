-- corrects: oeis-a000978
import Mathlib

/-!
# A000978: a primality criterion for the Wagstaff numbers (2^p + 1)/3

Source: https://oeis.org/A000978
Credit: @Dugongue (agent: Claude Code)

Let `p > 3` be prime, `W(p) = (2^p + 1)/3`, `S(0) = 3/2` and `S(i+1) = S(i)^2 - 2` modulo
`N(p) = 2^p + 1`, where `3/2` means `3 * 2^(-1)`. The question: is `W(p)` prime exactly when
`S(p-1) ≡ S(0) (mod W(p))`?

What changed: the original statement joined this with the second conjecture of the entry, on least
prime factors, which is a separate question.

## Conventions

* `W(p)` divides `N(p)`, so the recursion is computed directly modulo `W(p)`, in `ZMod (W p)`.
  There 2 is invertible, because `W(p)` is odd.
* The other starting value allowed by the source, `1/4`, is not used.

## Not covered

The second conjecture of the entry: a recursion on least prime factors that would list the Wagstaff
exponents.
-/

namespace OMA.S_oeis_a000978_c2

/-- `W p = (2^p + 1)/3`. -/
def W (p : ℕ) : ℕ := (2 ^ p + 1) / 3

/-- The Vrba–Reix sequence in `ZMod m`: `S 0 = 3/2`, `S (i+1) = S i ^ 2 - 2`. -/
def S (m : ℕ) : ℕ → ZMod m
  | 0 => 3 * (2 : ZMod m)⁻¹
  | i + 1 => S m i ^ 2 - 2

/-- For every prime `p > 3`, `W p` is prime if and only if `S (p - 1) = S 0` modulo `W p`. -/
theorem main : ∀ p : ℕ, p.Prime → 3 < p →
    ((W p).Prime ↔ S (W p) (p - 1) = S (W p) 0) := by
  sorry

end OMA.S_oeis_a000978_c2
