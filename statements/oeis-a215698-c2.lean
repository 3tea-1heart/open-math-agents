-- corrects: oeis-a215698
import Mathlib

/-!
# A215698: the number of primes 1 + b^256 with 1 < b < 10^n

Source: https://oeis.org/A215698
Credit: @stoyanov-x

Let `a(n)` be the number of primes of the form `1 + b^256` with `1 < b < 10^n`. The question: is
`a(n) ~ C * li(10^n)`, where `C ≈ 0.0290422` is the Bateman-Horn constant
`(1/256) * ∏_p (1 - ω(p)/p) / (1 - 1/p)`, with the primes `p` in increasing order and `ω(p)` the
number of residues `b` modulo `p` with `b^256 + 1 ≡ 0`?

What changed: the original statement took the rounded decimal `0.0290422` as the exact constant.
Here `C` is the limit of the partial products over the primes `p ≤ N`.

## Encoding

* `main` says that the partial products converge to some `C`, and that `a(n)` is asymptotic to
  `C * li(10^n)` for the same `C`. The first part is known; the limit is unique and positive, so
  `C` is that constant.
* The product depends on the order of the primes, so it is not written with `∏'`.
* `li x` is the integral of `1 / log t` from 2 to `x`. It differs from the integral from 0 by a
  constant, which does not affect the asymptotic.
-/

namespace OMA.S_oeis_a215698_c2

open Filter Topology

/-- The logarithmic integral, from 2 to `x`. -/
noncomputable def li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- The number of primes of the form `1 + b^256` with `1 < b < 10^n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 2 (10 ^ n - 1)).filter (fun b : ℕ => Nat.Prime (1 + b ^ 256))).card

/-- `ω(p)`: the number of residues `b` modulo `p` with `b^256 + 1 ≡ 0`. -/
def rootCount (p : ℕ) : ℕ := ((Finset.range p).filter (fun b : ℕ => p ∣ b ^ 256 + 1)).card

/-- `1/256` times the product of `(1 - ω(p)/p) / (1 - 1/p)` over the primes `p ≤ N`. -/
noncomputable def partialConst (N : ℕ) : ℝ :=
  1 / 256 * ∏ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime),
    (1 - (rootCount p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ))

/-- `a(n) ~ C * li(10^n)`, where `C` is the limit of the partial products. -/
theorem main :
    ∃ C : ℝ, Tendsto partialConst atTop (𝓝 C) ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
        (fun n : ℕ => C * li ((10 : ℝ) ^ n)) := by
  sorry

end OMA.S_oeis_a215698_c2
