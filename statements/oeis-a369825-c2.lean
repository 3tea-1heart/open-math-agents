-- corrects: oeis-a369825
import Mathlib

/-!
# OEIS A369825: when does the radical quotient equal one?

Source: https://oeis.org/A369825, comment (i).
Michael De Vlieger's notes: https://oeis.org/A369825/a369825.txt, §4(i).
OEIS text and data: OEIS Foundation, CC BY-SA 4.0.
Credit: @AlfredMelson

The source uses one-based indices and the initial terms `a(1) = 1`, `a(2) = 2`.
At step `n ≥ 3`, divide the radical of the product of all previous terms by
the radical of `a(n-2)`; choose the least positive unused multiple of that quotient.
`history n` contains exactly the first `n` terms. The value `a 0 = 0` is only
an indexing convention and never occurs in a history or in the range of the statement.

The question: is there any `n > 2` for which the two radicals are equal, other than `n = 4, 7, 16`,
which give the terms 3, 5, 7? The statement says that there is none, which is what the page expects.

What changed: the original statement was the related conjecture of the page, on the value of `a(n)`
when the two radicals are equal. It did not say whether this happens again.

The minimization is nonempty on every reachable history: all its terms are positive,
its second-last term divides its product, and hence the denominator radical divides
the numerator radical. The quotient `w` is therefore positive, and
`w * (history.sum + 1)` is a positive multiple larger than every term in the history.
-/

namespace OMA.S_oeis_a369825_c2

open UniqueFactorizationMonoid

/-- The source's `rad(r(n)) / rad(a(n-2))`, for the list of previous terms. -/
noncomputable def quotient (l : List ℕ) : ℕ :=
  radical l.prod / radical (l[l.length - 2]!)

/-- The least positive multiple of the quotient not already in the history. -/
noncomputable def nextTerm (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ quotient l ∣ m ∧ m ∉ l}

/-- The first `n` terms, with the two prescribed seeds followed by the greedy rule. -/
noncomputable def history : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let l := history n
    l ++ [if n = 0 then 1 else if n = 1 then 2 else nextTerm l]

/-- The one-based sequence; the index-zero value is unused. -/
noncomputable def a (n : ℕ) : ℕ := (history n).getLastD 0

/-- The radicals are equal only at `n = 4, 7, 16`. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    radical (a (n - 2)) = radical ((history (n - 1)).prod) → n = 4 ∨ n = 7 ∨ n = 16 := by
  sorry

end OMA.S_oeis_a369825_c2
