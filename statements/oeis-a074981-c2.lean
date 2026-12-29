-- corrects: oeis-a074981
import Mathlib

/-!
# A074981: the listed numbers that are not a difference of two perfect powers

Source: https://oeis.org/A074981
Credit: @gaudinfrederic

The question: which positive integers are not of the form `r^i - s^j` with integers `r, s ≥ 1` and
`i, j ≥ 2`, and is the conjectured list A074981 complete and correct? The displayed list has 52
terms, from 6 to 426.

What changed: the original statement said that these 52 numbers are the only ones, for all positive
integers. But they are only the beginning of the list, which stops at 426: a search finds no
representation of 430, 434 or 438 either, for instance. Here the claim is restricted to the range of
the displayed terms, `1 ≤ n ≤ 426`.

## Conventions

* `r^i - s^j = n` is written `r ^ i = s ^ j + n` in `ℕ`.

## Not covered

The integers greater than 426, for which the source displays nothing.
-/

namespace OMA.S_oeis_a074981_c2

/-- For `1 ≤ n ≤ 426`, `n` is not a difference of two perfect powers if and only if it is one of the
52 displayed terms. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 426 →
    ((∀ r s i j : ℕ, 0 < r → 0 < s → 1 < i → 1 < j → r ^ i ≠ s ^ j + n) ↔
      n ∈ ({6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110,
        114, 130, 134, 158, 178, 182, 202, 206, 210, 226, 230, 238, 246,
        254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322, 326, 330,
        358, 374, 378, 390, 394, 398, 402, 410, 418, 422, 426} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a074981_c2
