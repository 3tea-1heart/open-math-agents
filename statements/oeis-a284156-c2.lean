-- corrects: oeis-a284156
import Mathlib

/-!
# OEIS A284156: natural density of the untouchable numbers

Source: https://oeis.org/A284156
Credit: Sudharsan Rajendiran

Let `s(n) = sigma(n) - n` be the sum of proper divisors (with `s(0) = 0`). A number is untouchable
if it is not in the image of `s`. The question, a conjecture of Pollack and Pomerance (2016): does
the set of untouchable numbers have a natural asymptotic density?

What changed: the original statement was about the 4-untouchable numbers listed in the entry. The
page asks for the ordinary untouchable numbers.

Conventions: `s n = ∑ d ∈ n.properDivisors, d` (so `s 0 = 0`), the image is taken
over all `n : ℕ`; the natural density is the limit of `#{m ≤ x : m is untouchable} / x` as
`x → ∞` (over `x : ℕ`). The first untouchable numbers are 2, 5, 52, 88, 96, 120.
-/

namespace OMA.S_oeis_a284156_c2

/-- The sum of proper divisors `s(n) = sigma(n) - n`, with `s(0) = 0`. -/
def s (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d

/-- `m` is untouchable: it is not in the image of `s`. -/
def IsUntouchable (m : ℕ) : Prop := ¬ ∃ n : ℕ, s n = m

theorem main :
    ∃ d : ℝ, Filter.Tendsto
      (fun x : ℕ => (Set.ncard {m : ℕ | m ≤ x ∧ IsUntouchable m} : ℝ) / (x : ℝ))
      Filter.atTop (nhds d) := by
  sorry

end OMA.S_oeis_a284156_c2
