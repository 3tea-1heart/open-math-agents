-- corrects: oeis-a002071
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.VecNotation

/-!
# A002071: the number of pairs x, x+1 of prime(n)-smooth integers, for 20 ≤ n ≤ 36

Source: https://oeis.org/A002071

`a(n)` is the number of integers `x ≥ 1` such that all prime factors of `x` and of `x + 1` are at
most the `n`-th prime. The question: determine `a(n)` for `20 ≤ n ≤ 36`, without any unproved
hypothesis. The source gives 17 values that follow from an effective abc conjecture.

What changed: the original statement assumed this effective abc conjecture. Under that hypothesis
the values are already known. Here the same values are stated without hypothesis.

## Conventions

* `Nat.nth Nat.Prime (19 + i)` is the `(20 + i)`-th prime, since `Nat.nth` counts from 0.
* The set is finite by a theorem of Størmer, so `ncard` is its number of elements.
-/

namespace OMA.S_oeis_a002071_c2

/-- The `x ≥ 1` such that every prime factor of `x` and of `x + 1` is at most `bound`. -/
def smoothPairs (bound : ℕ) : Set ℕ :=
  {x | 0 < x ∧ ∀ p : ℕ, p.Prime → p ∣ x * (x + 1) → p ≤ bound}

/-- The values for `n = 20, ..., 36`. -/
def counts : Fin 17 → ℕ :=
  ![4839, 6040, 7441, 9179, 11134, 13374, 16167, 19507, 23367,
    27949, 33233, 39283, 46166, 54150, 63428, 74007, 86125]

/-- The 17 values, without hypothesis. -/
theorem main :
    ∀ i : Fin 17, (smoothPairs (Nat.nth Nat.Prime (19 + i.val))).ncard = counts i := by
  sorry

end OMA.S_oeis_a002071_c2
