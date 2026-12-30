-- corrects: oeis-a400984
import Mathlib

/-!
# Collatz trajectories of k that contain k + 1 (OEIS A400984)

Source: https://oeis.org/A400984
Credit: @jarrettbranch

A400984 lists the numbers `k > 1` whose trajectory under the Collatz map `T` (A014682:
`T(n) = n/2` for even `n`, `(3n+1)/2` for odd `n`) contains `k + 1`. Its known terms are
`3, 7, 9, 19, 25, 91, 121, 166, 243, 250, 333, 376, 432, 487, 649, 667, 865, 889, 1153, 2307, 3643`.
The question: is the sequence finite?

What changed: the original statement was that the sequence consists exactly of these 21 terms. The
page asks for the finiteness and mentions the exact list only as the ideal answer. A further term
would have refuted the original without answering the question.

The trajectory of `k` is `T^[j] k` for `j ≥ 0`. The value `j = 0` gives `k`, never `k + 1`.
-/

namespace OMA.S_oeis_a400984_c2

/-- The Collatz map A014682. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- A400984 is finite. -/
theorem main : {k : ℕ | 1 < k ∧ ∃ j, T^[j] k = k + 1}.Finite := by
  sorry

end OMA.S_oeis_a400984_c2
