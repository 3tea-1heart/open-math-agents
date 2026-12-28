-- corrects: mo-458806
import Mathlib

/-!
# Expected number of integers missed by random cosets of the prime ideals

Source: https://mathoverflow.net/questions/458806
Credit: @yhay81

The question (Daniel Asimov): for each prime `p` let `X_p` be uniformly distributed in
`{0, 1, ..., p - 1}`, all the `X_p` independent, and let `C_p = pℤ + X_p`. What is the expected
value of the number `S` of integers that lie in none of the `C_p`? This is the only question asked.

The answer stated here is `0`. It is the value given by Sam Hopkins in a comment under the
question: a fixed integer is missed with probability `∏ (p - 1) / p = 0`, and the expectations
are summed over all integers.

The former edition treated only the case where every `X_p` is `0`, which the question mentions in
parentheses, and had no random variables.

Conventions: the variables live on an arbitrary probability space. `S` takes values in `ℕ∞`, since
the set of missed integers may be infinite, and its expectation is the Lebesgue integral with
values in `[0, ∞]`.
-/

namespace OMA.S_mo_458806_c2

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The coset `pℤ + x` of the ideal `pℤ` in `ℤ`. -/
def coset (p x : ℕ) : Set ℤ := {n | ∃ m : ℤ, n = p * m + x}

/-- The number of integers in none of the cosets `pℤ + x p`, with `p` running over the primes. -/
noncomputable def missed (x : (p : Nat.Primes) → Fin p) : ℕ∞ :=
  (⋃ p : Nat.Primes, coset p (x p))ᶜ.encard

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (p : Nat.Primes) → Ω → Fin p),
    (∀ p, Measurable (X p)) →
    (∀ (p : Nat.Primes) (k : Fin p), μ {ω | X p ω = k} = 1 / (p : ℝ≥0∞)) →
    iIndepFun X μ →
    ∫⁻ ω, (missed (fun p => X p ω) : ℝ≥0∞) ∂μ = 0 := by
  sorry

end OMA.S_mo_458806_c2
