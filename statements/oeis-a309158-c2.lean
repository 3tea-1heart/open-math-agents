-- corrects: oeis-a309158
import Mathlib

/-!
# A309158: prime cutoffs that give all even differences

Source: https://oeis.org/A309158

For `n ≥ 2` let `a n` be the smallest prime larger than `prime n` such that every even number from
2 to `prime n - 1` is a difference of two primes in the interval from `prime n` to `a n`. The
three questions:

1. does `a n` exist for every `n ≥ 2`?
2. is `a n = 2 * prime n - 1` for only finitely many `n`?
3. is `a n = a (n - 1)` for infinitely many `n`?

What changed: the original statement contained a fourth claim, `a n ≤ 3 * prime n`, which the page
does not ask. It is left out.

The page treats the three questions separately: after the existence of `a`, the conjuncts are in
this order.

`nthPrime n` is the `n`-th prime with `nthPrime 1 = 2`. In the third question `n ≥ 3`, because
`a 1` is not defined.
-/

namespace OMA.S_oeis_a309158_c2

noncomputable def nthPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

def AdmissibleCutoff (p m : ℕ) : Prop :=
  p < m ∧ m.Prime ∧ ∀ d : ℕ, 2 ≤ d → d ≤ p - 1 → Even d →
    ∃ r : ℕ, p ≤ r ∧ r + d ≤ m ∧ r.Prime ∧ (r + d).Prime

/-- The three conjectures of the page. -/
theorem main :
    ∃ a : ℕ → ℕ,
      (∀ n : ℕ, 2 ≤ n → IsLeast {m | AdmissibleCutoff (nthPrime n) m} (a n)) ∧
      {n : ℕ | 2 ≤ n ∧ a n = 2 * nthPrime n - 1}.Finite ∧
      {n : ℕ | 3 ≤ n ∧ a n = a (n - 1)}.Infinite := by
  sorry

end OMA.S_oeis_a309158_c2
