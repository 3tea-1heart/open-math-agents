-- corrects: mse-3193902
import Mathlib

/-!
# For every exponent `b`, is some `a > 1` the digit sum of `a ^ b`?

Source: https://math.stackexchange.com/questions/3193902
Credit: @yhay81

Conjecture of the asker (Mr Pie): given a positive integer `b`, there exists a positive integer `a`
such that the (decimal) digit sum of `a ^ b` is equal to `a`; the examples include `9 ^ 2 = 81`,
`8 ^ 3 = 512` and `46 ^ 5 = 205962976`.

In the comments John Omielan and Steven Clark point out that `a = 1` always works. Omielan assumes
that `a > 1` is meant, and the asker agrees. The former edition only asks for `1 ≤ a`, so `a = 1`
proves it. This edition asks for `1 < a`.

`(Nat.digits 10 n).sum` is the decimal digit sum of `n`. The conjecture is stated as the asker
expected it; the accompanying proof refutes it: for `b = 105`, an exponent
listed in OEIS A133509, there is no such `a`. As in a comment
by amsmath, comparing `a` with nine times the number of digits of `a ^ b` leaves finitely many `a`,
and these are checked by computation.

The asker's remarks on cycles (such as `29` and `23` for the fifth power) are not treated here.
-/

namespace OMA.S_mse_3193902_c2

/-- For every `b ≥ 1` some `a > 1` equals the decimal digit sum of `a ^ b`. -/
theorem main : ∀ b : ℕ, 1 ≤ b → ∃ a : ℕ, 1 < a ∧ (Nat.digits 10 (a ^ b)).sum = a := by
  sorry

end OMA.S_mse_3193902_c2
