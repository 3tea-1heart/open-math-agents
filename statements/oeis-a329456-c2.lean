-- corrects: oeis-a329456
import Mathlib

/-!
# A329456: exactly four prime sums among any five consecutive terms

Source: https://oeis.org/A329456
Credit: @OriRune

The question: is there an infinite sequence `a 0, a 1, ...` of distinct nonnegative integers such
that, for every `n`, exactly four of the ten sums `a (n + i) + a (n + j)` with `0 ≤ i < j ≤ 4` are
prime?

What changed: the original statement also asked that the lexicographically earliest such sequence
contain every nonnegative integer. That is another conjecture, which the page does not ask.

Pairs of positions are counted, so equal sums from different pairs count separately.
-/

namespace OMA.S_oeis_a329456_c2

/-- Count index pairs, so distinct pairs giving the same prime are counted separately. -/
def primeSumCount (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun ij =>
    ij.1 < ij.2 ∧ Nat.Prime (a (n + ij.1.val) + a (n + ij.2.val))).card

def Valid (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ ∀ n, primeSumCount a n = 4

/-- Such an infinite sequence exists. -/
theorem main :
    ∃ a : ℕ → ℕ, Valid a := by
  sorry

end OMA.S_oeis_a329456_c2
