-- corrects: oeis-a133223
import Mathlib

/-!
# A133223: primes with two given digits and a given digit sum

Source: https://oeis.org/A133223
Credit: @divmxnd0x

The question: for all digits `0 < a < b < 10` with `gcd(a, b) = 1` and `ab` not a multiple of 10,
and every integer `s > 90` not divisible by 3, is there a prime whose decimal digits are all in
`{a, b}` and whose digit sum is `s`?

What changed: the original statement treated only the digits 2 and 3, for `s > 10`, a separate
conjecture of the source. Neither statement implies the other. Here the main conjecture is stated,
for all pairs of digits.

A counterexample is a finite check, since the digit sum bounds the number of digits.

## Not covered

The conjectures for the pair 2, 3 with `s > 10` and for the pair 3, 4 with `s > 18`.
-/

namespace OMA.S_oeis_a133223_c2

/-- For every admissible pair of digits `a < b` and every `s > 90` not divisible by 3 there is a
prime with all digits in `{a, b}` and digit sum `s`. -/
theorem main : ∀ a b s : ℕ, 0 < a → a < b → b < 10 → Nat.Coprime a b → ¬ 10 ∣ a * b →
    90 < s → ¬ 3 ∣ s →
    ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = a ∨ d = b) ∧ (Nat.digits 10 p).sum = s := by
  sorry

end OMA.S_oeis_a133223_c2
