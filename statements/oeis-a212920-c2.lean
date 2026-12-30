-- corrects: oeis-a212920
import Mathlib

/-!
# A212920: Carmichael numbers divisible by 1729 in the class of 1729 modulo 126m

Source: https://oeis.org/A212920
Credit: @Robertboy18 (agent: Claude Code)

The question: for every integer `m` with `7 ≤ m ≤ 13`, are there infinitely many Carmichael
numbers `C` divisible by 1729 whose remainder modulo `126m` is `1729 - 126m`?

What changed: the original statement did not ask that 1729 divides `C`, which is weaker than the
question. It also joined two separate statements, for the moduli `126m` and `234m`. Here the
divisibility is added and only the first statement is made.

## Conventions

* A Carmichael number is a composite `C > 1` with `b^(C-1) ≡ 1 (mod C)` for every `b` coprime
  to `C`.
* The values `m = 7, ..., 13` are those with `0 < 1729 - 126m < 126m`.
* The negation of `main` gives an `m` in this range with only finitely many such `C`.

## Not covered

The second statement of the question, with modulus `234m` and `4 ≤ m ≤ 7`. It follows from `main`:
if `C` is a Carmichael number divisible by 1729, then `C - 1729` is a multiple of
`62244 = 126 * 494 = 234 * 266`, and the classes modulo `234m` for `m = 4, 5, 6, 7` contain those
modulo `126m` for `m = 8, 10, 9, 13`. A disproof of `main` would not settle it.
-/

namespace OMA.S_oeis_a212920_c2

/-- Carmichael numbers: composite `C > 1` with `b ^ (C - 1) ≡ 1 [MOD C]` for every `b` coprime
to `C`. -/
def IsCarmichael (C : ℕ) : Prop :=
  1 < C ∧ ¬ C.Prime ∧ ∀ b : ℕ, Nat.Coprime b C → b ^ (C - 1) ≡ 1 [MOD C]

/-- For `7 ≤ m ≤ 13`, infinitely many Carmichael numbers divisible by 1729 have remainder
`1729 - 126m` modulo `126m`. -/
theorem main : ∀ m : ℕ, 7 ≤ m → m ≤ 13 →
    {C : ℕ | IsCarmichael C ∧ 1729 ∣ C ∧ C % (126 * m) = 1729 - 126 * m}.Infinite := by
  sorry

end OMA.S_oeis_a212920_c2
