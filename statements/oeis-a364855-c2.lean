-- corrects: oeis-a364855
import Mathlib

/-!
# OEIS A364855: the initial digits of 3^(3^n) follow Benford's law

Source: https://oeis.org/A364855

The question (conjecture of Marco Ripà): for each digit `d` from 1 to 9, does the proportion of the
`n < N` for which `3^(3^n)` begins with `d` tend to `log10 (1 + 1/d)`?

What changed: the original statement was "Benford's law or Zipf's law". The page asks for Benford's
law, so a proof of the other alternative would not have answered it. Zipf's law is left out.
-/

open Filter
open scoped BigOperators Topology

namespace OMA.S_oeis_a364855_c2

/-- The initial decimal digit of `3^(3^n)`, starting at `n = 0`. -/
def initialDigit (n : ℕ) : ℕ :=
  (Nat.digits 10 (3 ^ (3 ^ n))).getLast?.getD 0

/-- Limiting empirical frequency of the digit `d`. -/
def HasFrequency (d : ℕ) (r : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => initialDigit n = d)).card : ℝ) / N)
    atTop (𝓝 r)

/-- The digit frequencies follow Benford's law. -/
theorem main :
    ∀ d : Fin 9, HasFrequency (d.val + 1)
      (Real.log (((d.val : ℝ) + 2) / ((d.val : ℝ) + 1)) / Real.log 10) := by
  sorry

end OMA.S_oeis_a364855_c2
