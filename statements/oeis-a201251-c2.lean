-- corrects: oeis-a201251
import Mathlib

/-!
# A201251: gaps between prime septuplets (p, p+2, p+8, p+12, p+14, p+18, p+20)

Source: https://oeis.org/A201251
Credit: Sudharsan Rajendiran

A gap is the difference between the first primes of two consecutive prime septuplets of this type,
and it is a record gap if it is larger than every preceding gap. The question: is there a constant
`C` such that every record gap that ends at the septuplet with first prime `p` is at most
`C (log p)^8`?

What changed: the original statement fixed the constant 0.02. A gap above that bound would have
refuted it without answering the question. Here only the existence of a constant is asked.

## Conventions

* `main` speaks of all gaps, not only of the record ones. This is the same claim: a gap that is not
  a record is at most as large as an earlier record gap, which ends at a smaller prime.
* `log` is the natural logarithm. In `main` the gap goes from `p` to `q`, and `q` is its end.
-/

namespace OMA.S_oeis_a201251_c2

/-- `p` is the initial prime of a prime septuplet `(p, p+2, p+8, p+12, p+14, p+18, p+20)`. -/
def IsSeptStart (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ (p + 8).Prime ∧ (p + 12).Prime ∧ (p + 14).Prime ∧
    (p + 18).Prime ∧ (p + 20).Prime

/-- For some constant `C`, every gap that ends at `q` is at most `C (log q)^8`. -/
theorem main : ∃ C : ℝ, ∀ p q : ℕ, IsSeptStart p → IsSeptStart q → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ IsSeptStart r) →
    (q : ℝ) - (p : ℝ) ≤ C * (Real.log (q : ℝ)) ^ 8 := by
  sorry

end OMA.S_oeis_a201251_c2
