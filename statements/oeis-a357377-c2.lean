-- corrects: oeis-a357377
import Mathlib

/-!
# A357377: least unused number whose difference with the previous term is a new string

Source: https://oeis.org/A357377
Credit: Sudharsan Rajendiran

`a 0 = 0`, and for `n > 0` the term `a n` is the smallest positive integer not occurring earlier
such that the decimal expansion of `|a n - a (n - 1)|` does not appear in the string obtained by
concatenating the decimal expansions of `a 0, ..., a (n - 1)`. The question: does every positive
integer appear?

What changed: the original statement also listed all fixed points. The source only mentions them
as an observation. That claim is left out.

`dstr x` is the list of the decimal digits of `x`, most significant first, with `dstr 0 = [0]`.
Appearing in the string means being a contiguous sublist. `terms k` is `[a k, ..., a 0]`.
-/

namespace OMA.S_oeis_a357377_c2

/-- The decimal digit string of `x`, most significant digit first, with `dstr 0 = [0]`. -/
def dstr (x : ℕ) : List ℕ := if x = 0 then [0] else (Nat.digits 10 x).reverse

/-- The next term after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧
    ¬ List.IsInfix (dstr (Int.natAbs ((m : ℤ) - (l.headD 0 : ℤ)))) (l.reverse.flatMap dstr)}

/-- `terms k` is `[a k, ..., a 1, a 0]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => next (terms k) :: terms k

/-- A357377(n). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).headD 0

/-- After `a 0 = 0` the sequence is a permutation of the positive integers. -/
theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a357377_c2
