-- corrects: oeis-a066812
import Mathlib

/-!
# A066812: the growth of the k with phi(k + 1) = phi(k - 1)

Source: https://oeis.org/A066812
Credit: @Dugongue (agent: Claude Code)

Let `a(1) < a(2) < ...` be the integers `k ≥ 1` such that `φ(k + 1) = φ(k - 1)`. The question: is
there a constant `c` with `2 < c < 2.1` such that `a(n) = n^(c + o(1))`?

What changed: the original statement asked for `a(n) / n^c → 1`, which is strictly stronger: a
constant factor or a logarithm would already refute it. Here `log a(n) / log n → c`, which is what
`a(n) = n^(c + o(1))` means.

## Conventions

* `a n` is indexed from 1. If there were only finitely many such `k`, then `a n` would be 0 for
  large `n`, the quotient would tend to 0, and `main` would be false. So `main` includes that the
  sequence is infinite.
* `φ(0) = 0`, so `k = 1` is not a term. The sequence starts `5, 8, 9, 11, 27`.
-/

namespace OMA.S_oeis_a066812_c2

/-- `IsPhiEqualNeighbor k` holds when `k ≥ 1` and `φ(k + 1) = φ(k - 1)`. -/
def IsPhiEqualNeighbor (k : ℕ) : Prop :=
  1 ≤ k ∧ Nat.totient (k + 1) = Nat.totient (k - 1)

/-- The `n`-th such `k`, for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsPhiEqualNeighbor (n - 1)

/-- For some `c` with `2 < c < 2.1`, `log a(n) / log n` tends to `c`. -/
theorem main :
    ∃ c : ℝ, 2 < c ∧ c < 21 / 10 ∧
      Filter.Tendsto (fun n : ℕ => Real.log (a n : ℝ) / Real.log (n : ℝ))
        Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a066812_c2
