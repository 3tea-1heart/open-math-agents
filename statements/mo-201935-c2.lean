-- corrects: mo-201935
import Mathlib

/-!
# A question on Pythagorean triples

Source: https://mathoverflow.net/questions/201935
Credit: @yhay81

The question: a triple `(a, b, c)` of natural numbers is Pythagorean if `a^2 + b^2 = c^2`. Is there
a characterization of those Pythagorean triples for which `a * b` is a square residue modulo `c^2`?

The answer stated here covers all Pythagorean triples, primitive or not: `a * b` is a square modulo
`c^2` if and only if every prime factor of `c / gcd(a, b)` is congruent to `1` modulo `8`.
(For a primitive triple this says that every prime factor of `c` is congruent to `1` modulo `8`.)

What was wrong with the former edition: it stated only that `2ab` is always a square modulo `c^2`,
and that for primitive triples `ab` is a square exactly when `2` is. It gave no characterization in
terms of the triple, and it left out the non-primitive triples.

Conventions. `Square residue modulo c^2` means congruent to a square modulo `c^2`; it is not
required that `ab` is prime to `c`, which holds only for primitive triples. With that extra
requirement the answer is: the primitive triples that satisfy the same criterion. The only triple
left out is `(0, 0, 0)`, by the hypothesis `0 < c`. If `a = 0` or `b = 0` then `ab = 0` is a square and
`c / gcd(a, b) = 1` has no prime factor, so both sides hold. The number `gcd(a, b)` always divides
`c`, so the division is exact.

Where the argument comes from. The congruence `(a + b)^2 = 2ab` modulo `c^2`, which reduces the
primitive case to the residue `2`, is from the comments on the question. The same comment, citing
math.stackexchange.com/questions/180002, gives the condition `p^2` congruent to `1` modulo `16`
(that is, `p` congruent to `1` or `7` modulo `8`) on the prime factors `p` of `c^2`. For a primitive
triple every prime factor of `c` is congruent to `1` modulo `4`, which leaves `1` modulo `8`. The
posted answer removes common factors `2`; dividing by the whole `gcd(a, b)`, which leads to
`c / gcd(a, b)`, is added here.
The answer posted under the MathOverflow question (the multiples by powers of two of
`(m^2 - n^2, 2mn, m^2 + n^2)` with `m` divisible by `4` and `n` congruent to `1, -1, 7, -7` modulo
`16`) is not correct as it stands: `m = 8`, `n = 1` gives the triple `(63, 16, 65)`, and `63 * 16` is
not a square modulo `5`, hence not modulo `65^2`.
-/

namespace OMA.S_mo_201935_c2

/-- For a Pythagorean triple `(a, b, c)` with `c > 0`, the product `a * b` is a square modulo `c^2`
if and only if every prime factor of `c / gcd(a, b)` is congruent to `1` modulo `8`. -/
theorem main : ∀ a b c : ℕ, 0 < c → a ^ 2 + b ^ 2 = c ^ 2 →
    (IsSquare ((a * b : ℕ) : ZMod (c ^ 2)) ↔
      ∀ p : ℕ, p.Prime → p ∣ c / Nat.gcd a b → p % 8 = 1) := by
  sorry

end OMA.S_mo_201935_c2
