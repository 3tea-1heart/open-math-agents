-- corrects: oeis-a201051
import Mathlib

/-!
# A201051: gaps between prime septuplets (p, p+2, p+6, p+8, p+12, p+18, p+20)

Source: https://oeis.org/A201051
Credit: @trnorga

A gap is the difference between the first primes of two consecutive prime septuplets of this type,
and it is maximal if it is larger than every preceding gap. The question: is there a constant `C`
such that every maximal gap that starts at a septuplet with first prime `p` is at most
`C (log p)^8`?

What changed: the original statement fixed the constant 0.02 and took the prime at the end of the
gap. A gap above that bound would have refuted it without answering the question. Here only the
existence of a constant is asked.

## Conventions

* `main` speaks of all gaps, not only of the maximal ones. This is the same claim: a gap that is not
  maximal is at most as large as an earlier maximal gap, whose first prime is smaller.
* `log` is the natural logarithm.
-/

namespace OMA.S_oeis_a201051_c2

/-- A prime septuplet of the type `(p, p+2, p+6, p+8, p+12, p+18, p+20)`. -/
def IsSeptuplet (p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime (p + 2) ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 8) ∧
    Nat.Prime (p + 12) ∧ Nat.Prime (p + 18) ∧ Nat.Prime (p + 20)

/-- `p` and `q` are the initial primes of two consecutive septuplets: each starts a septuplet and no
septuplet starts strictly between them. The gap is then `q - p`. -/
def ConsecutiveSeptuplets (p q : ℕ) : Prop :=
  IsSeptuplet p ∧ IsSeptuplet q ∧ p < q ∧ ∀ r : ℕ, IsSeptuplet r → p < r → q ≤ r

/-- For some constant `C`, every gap that starts at `p` is at most `C (log p)^8`. -/
theorem main : ∃ C : ℝ, ∀ p q : ℕ, ConsecutiveSeptuplets p q →
    (q : ℝ) - (p : ℝ) ≤ C * (Real.log (p : ℝ)) ^ 8 := by
  sorry

end OMA.S_oeis_a201051_c2
