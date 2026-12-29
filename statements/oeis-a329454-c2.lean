-- corrects: oeis-a329454
import Mathlib

/-!
# A329454: exactly three prime sums among any four consecutive terms

Source: https://oeis.org/A329454
Credit: @retiredrats

The question: is there an infinite sequence `a 0, a 1, ...` of distinct nonnegative integers such
that, for every `n`, exactly three of the six sums `a (n + i) + a (n + j)` with `0 ≤ i < j ≤ 3`
are prime?

What changed: the original statement also asked that the lexicographically earliest such sequence
contain every nonnegative integer. That is another conjecture, which the page does not ask.

Pairs of positions are counted, so equal sums from different pairs count separately.
-/

namespace OMA.S_oeis_a329454_c2

/-- The number of unordered pairs of positions whose terms sum to a prime. -/
def primeSumCount (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun ij : Fin 4 × Fin 4 =>
    ij.1 < ij.2 ∧ (a (n + ij.1.val) + a (n + ij.2.val)).Prime).card

/-- Such an infinite sequence exists. -/
theorem main :
    ∃ a : ℕ → ℕ, Function.Injective a ∧ ∀ n : ℕ, primeSumCount a n = 3 := by
  sorry

end OMA.S_oeis_a329454_c2
