-- corrects: oeis-a344072
import Mathlib

/-!
# A344072: even fundamental discriminants with class number `2n`

Source: https://oeis.org/A344072
Credit: Sudharsan Rajendiran

For `n ≥ 1` let `a n` be the smallest even `k > 0` such that `-k` is a fundamental discriminant
and the imaginary quadratic field of discriminant `-k` has class number `2 n`, and `a n = 0` if
there is none. The question: is `a n > 0` for every `n ≥ 1`?

What changed: the original statement joined another conjecture, a comparison with the smallest
discriminant of either parity. The page calls it a related question. It is left out.

## Conventions

* The even `k` in question are `k = 4 j` with `j` squarefree and `j ≡ 1` or `2 (mod 4)`. The field
  is then `ℚ(√(-j))`, built as `AdjoinRoot (X^2 + j)`, and `h j` is its class number.
* `sInf` of the empty set is 0, the convention of the page.
-/

namespace OMA.S_oeis_a344072_c2

open Polynomial

open Classical in
/-- The class number of `Q(sqrt(-k))` (and `0` if `X^2 + k` were reducible, which does not happen
for `k ≥ 1`). -/
noncomputable def h (k : ℕ) : ℕ :=
  if hk : Irreducible (X ^ 2 + C (k : ℚ)) then
    have := Fact.mk hk
    NumberField.classNumber (AdjoinRoot (X ^ 2 + C (k : ℚ)))
  else 0

/-- A344072(n): the least even fundamental discriminant `k` with `h(-k) = 2n`, or `0`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ j : ℕ, k = 4 * j ∧ Squarefree j ∧ (j % 4 = 1 ∨ j % 4 = 2) ∧ h j = 2 * n}

/-- Every positive even integer is the class number of a field with even discriminant. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a344072_c2
