-- corrects: oeis-a023192
import Mathlib

/-!
# A023192: the prime patterns that recur infinitely often on n consecutive integers

Source: https://oeis.org/A023192
Credit: @Dugongue (agent: Claude Code)

The pattern of `n` consecutive integers `k, k+1, ..., k+n-1` marks each of them as prime or
composite. A pattern is excluded by divisibility if, for some prime `q`, the positions of its
primes cover all residues modulo `q`. The question: for every `n ≥ 1`, are the patterns that occur
infinitely often exactly those not excluded by divisibility, so that `a(n)` is their number?

What changed: the original statement treated only `n = 3`, where the question comes down to the
twin prime conjecture. Here it is stated for every length `n`.

## Conventions

* The source does not say how `a(n)` is computed. The reading by divisibility is the one given with
  the question; for `n = 3` it gives the five patterns ccc, ccp, cpc, pcc and pcp.
* A pattern is a function `f : Fin n → Bool`, with `f i = true` when `k + i` is prime. The integers
  0 and 1 count as not prime, which changes nothing for patterns that occur infinitely often.
* An excluded pattern occurs only finitely often: that direction is elementary. The open content is
  that every other pattern occurs infinitely often.
-/

namespace OMA.S_oeis_a023192_c2

/-- For every `n ≥ 1`, a pattern of length `n` occurs infinitely often if and only if, for every
prime `q`, the positions of its primes miss some residue modulo `q`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ f : Fin n → Bool,
    ({k : ℕ | ∀ i : Fin n, (f i = true ↔ Nat.Prime (k + (i : ℕ)))}.Infinite ↔
      ∀ q : ℕ, q.Prime → ∃ r : ZMod q, ∀ i : Fin n, f i = true → ((i : ℕ) : ZMod q) ≠ r) := by
  sorry

end OMA.S_oeis_a023192_c2
