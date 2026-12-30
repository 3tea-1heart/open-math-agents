-- corrects: oeis-a347344
import Mathlib

/-!
# A347344: twin primes that stay twin when the leading digit is repeated

Source: https://oeis.org/A347344
Credit: @jarrettbranch

Let `D x` be `x` with its leading decimal digit repeated, for instance `D 659 = 6659`. The
question: are there infinitely many `k` such that `(k, k + 2)` and `(D k, D (k + 2))` are both
twin prime pairs?

What changed: the original statement only asked that the four numbers be prime. It accepted
`k = 29`, where the leading digit changes and `D 31 = 331` is not `D 29 + 2 = 231`. The condition
`D (k + 2) = D k + 2` is added, and the first such `k` is 659.
-/

namespace OMA.S_oeis_a347344_c2

/-- `x` with its most significant digit repeated. -/
def D (x : ℕ) : ℕ := (Nat.digits 10 x).getLastD 0 * 10 ^ (Nat.digits 10 x).length + x

/-- There are infinitely many such `k`. -/
theorem main :
    {k : ℕ | k.Prime ∧ (k + 2).Prime ∧ (D k).Prime ∧ (D (k + 2)).Prime ∧
      D (k + 2) = D k + 2}.Infinite := by
  sorry

end OMA.S_oeis_a347344_c2
