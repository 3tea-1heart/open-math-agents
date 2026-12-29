-- corrects: mo-315969
import Mathlib

/-!
# The smallest positive `a, b, c` with `a/(b+c) + b/(a+c) + c/(a+b)` an integer `> 2`

The question: find the smallest positive integers `a, b, c` for which
`N = a/(b+c) + b/(a+c) + c/(a+b)` is an integer greater than `2`. The minimum is over all
`N > 2`, not for one fixed `N`. The source believes the triple
`a = 6383088000457968550863626020707964592827`,
`b = 86901761472912010754925122912564100123`,
`c = 2743260400516683056616306684496286550899825`, with `N = 424`, is the smallest.

Source: https://mathoverflow.net/questions/315969
Formalization: AI-generated, corrected version.
Credit: @Genbox (original statement); corrected version compiled and checked by @EternalNeww.

Reading chosen.
* The source says "smallest in some sense". The problem text names `max(a, b, c)` as the
  natural measure of size, and this file uses it.
* The statement is the source's belief: the least value of `max(a, b, c)` over all positive
  triples giving an integer `N > 2` equals the `max` of the candidate, which is its `c`.
  `IsLeast` also asserts that the candidate itself is a solution (it gives `N = 424`).
  A disproof exhibits a positive triple with integer `N > 2` and a smaller maximum.
* `mo-315969` only checked that two displayed triples give `4` and `424`; minimality was
  not stated.

Conventions.
* `f` is computed in `ℚ`. For positive `a, b, c` every denominator is at least `2`, so
  Lean's `x / 0 = 0` never occurs.
-/

namespace OMA.S_mo_315969_c2

/-- The expression `a/(b+c) + b/(a+c) + c/(a+b)` over `ℚ`. -/
def f (a b c : ℕ) : ℚ := (a : ℚ) / (b + c) + (b : ℚ) / (a + c) + (c : ℚ) / (a + b)

theorem main :
    IsLeast {m : ℕ | ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ max a (max b c) = m ∧
        ∃ N : ℤ, 2 < N ∧ f a b c = (N : ℚ)}
      2743260400516683056616306684496286550899825 := by
  sorry

end OMA.S_mo_315969_c2
