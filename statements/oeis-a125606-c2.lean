-- corrects: oeis-a125606
import Mathlib

/-!
# A125606: the growth of the row sums of A125605

Source: https://oeis.org/A125606
Credit: @Bondyboy2001

A125605 is the triangle with boundary entries 1 whose other entries are
`(T(n-1,k-1) + T(n-1,k)) / gcd(T(n-1,k-1), T(n-1,k))`, and `a(n)` is the sum of its row `n`. The
question: does `a(n)^(1/n)` tend to `u = 2 * ζ(3) / ζ(2) = 1.4615...`?

What changed: the original statement joined this with two stronger conjectures of the source. A
disproof of one of those would have refuted it without answering the question. Here only the
question is stated.

Entries outside the triangle are defined to be 0; this does not affect the row sums. For `n = 0` the
exponent `1/n` is 0 in Lean, which does not affect the limit.

## Not covered

The two stronger conjectures: `a(n+1) / a(n)` tends to `u`, and `a(n) = c * u^n + o(u^n)`.
-/

namespace OMA.S_oeis_a125606_c2

/-- The Pascal-like triangle A125605. -/
def triangle : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k =>
    if k = 0 ∨ k = n + 1 then 1
    else if k ≤ n then
      (triangle n (k - 1) + triangle n k) / Nat.gcd (triangle n (k - 1)) (triangle n k)
    else 0

/-- A125606: the sum of row `n` of `triangle`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), triangle n k

/-- The constant `2 * ζ(3) / ζ(2)` as a real number. -/
noncomputable def u : ℝ :=
  2 * (riemannZeta 3).re / (riemannZeta 2).re

/-- `a(n)^(1/n)` tends to `u`. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds u) := by
  sorry

end OMA.S_oeis_a125606_c2
