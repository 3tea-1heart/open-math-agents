import Mathlib

/-!
# Odd squares with exactly four nonzero binary digits

Source: https://lefttosolve.com/p/odd-squares-four-binary-digits (community proposal; the question is
Conjecture 2 of Aloui and coauthors, proposed by Bennett, Bugeaud and Mignotte,
https://personal.math.ubc.ca/~bennett/BeBuMi-Camb-2012.pdf)

For a natural number `m`, let `s₂(m)` be the number of ones in the binary expansion of `m`.

Question. Is it true that every odd positive integer `n` with `s₂(n^2) = 4` belongs to
`{13, 15, 47, 111}`?

Conventions:
- The question is stated in the affirmative, as it is asked: every odd `n` with `s₂(n^2) = 4` is one
  of `13, 15, 47, 111`.
- `s₂` is written as the sum of the base-two digits, `(Nat.digits 2 m).sum`. Every base-two digit is
  `0` or `1`, so this sum is the number of ones in the binary expansion. `Nat.digits 2 0` is the empty
  list, whose sum is `0`.
- `n` ranges over the natural numbers; `Odd n` already excludes `n = 0`.
- The finiteness of the set of such `n`, which the source says is known, is not part of the question
  and is not stated here.

Credit: @ahmedeidmansy
-/

namespace OMA.S_odd_squares_four_binary_digits

/-- Every odd `n` whose square has exactly four ones in binary is one of `13`, `15`, `47` or `111`. -/
theorem main :
    ∀ n : ℕ, Odd n → (Nat.digits 2 (n ^ 2)).sum = 4 → n = 13 ∨ n = 15 ∨ n = 47 ∨ n = 111 := by
  sorry

end OMA.S_odd_squares_four_binary_digits
