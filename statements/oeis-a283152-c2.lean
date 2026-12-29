-- corrects: oeis-a283152
import Mathlib

/-!
# A283152: the natural density of the untouchable numbers

Source: https://oeis.org/A283152
Credit: Sudharsan Rajendiran

Let `s(n)` be the sum of the proper divisors of `n`. A positive integer `m` is untouchable if
`m ≠ s(n)` for every positive integer `n`. The question (Pollack and Pomerance, 2016): does the set
of untouchable numbers have a natural density?

What changed: the original statement was about the 2-untouchable numbers, those of the form `s(n)`
but not of the form `s(s(n))`. That is another set.

The natural density is the limit of `#{m ≤ x : m untouchable} / x` as the integer `x` tends to
infinity. Its value is not asked for. The first untouchable numbers are 2, 5, 52, 88 and 96.
-/

namespace OMA.S_oeis_a283152_c2

/-- The sum of the proper divisors, `s(n) = sigma(n) - n`. -/
def s (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

/-- `n` is untouchable: positive and not the sum of the proper divisors of a positive integer. -/
def IsUntouchable (n : ℕ) : Prop := 0 < n ∧ ∀ m : ℕ, 1 ≤ m → s m ≠ n

/-- The untouchable numbers have a natural density. -/
theorem main :
    ∃ d : ℝ, Filter.Tendsto
      (fun x : ℕ => (Set.ncard {m : ℕ | m ≤ x ∧ IsUntouchable m} : ℝ) / (x : ℝ))
      Filter.atTop (nhds d) := by
  sorry

end OMA.S_oeis_a283152_c2
