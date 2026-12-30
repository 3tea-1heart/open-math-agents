-- corrects: mo-109229
import Mathlib

/-!
# MathOverflow 109229: asymptotics of the hypergeometric function 2F1(-n, -r; 1; 2)

Source: https://mathoverflow.net/questions/109229
Credit: @yhay81

The source asks for an asymptotic formula for `2F1(-n, -r; 1; 2)` when `n` is large. In a comment the asker
adds that `r` may also increase, for example `r = O(n)`.

The statement gives an equivalent (ratio tending to 1) in both regimes, for natural numbers `n` and `r`:
* for every fixed `r`, as `n → ∞`, it is `(2 n) ^ r / r!` (the formula in Gerald Edgar's comment);
* as `n` and `r` both tend to infinity, with no condition on their relative growth, it is
  `((r + s) / n) ^ n * ((n + s) / r) ^ r * (n + r + s) / (2 * √(2 π n r s))`, where `s = √(n ^ 2 + r ^ 2)`.

A comment by Noam D. Elkies outlines a route to such a formula when `r` and `n` are large and comparable.

The former edition states only the lattice point count, which the source gives as background, for
`n ≤ 3` and `r ≤ 5`; it does not treat the asymptotic question. That count is not restated here.

Conventions: `F n r` is Mathlib's `₂F₁` over the real numbers at the point 2, where the series terminates.
In `G` the junk values at `n = 0` or `r = 0` play no role, since both variables tend to infinity.
-/

namespace OMA.S_mo_109229_c2

open Filter Asymptotics

/-- The function of the source, `2F1(-n, -r; 1; 2)`. -/
noncomputable def F (n r : ℕ) : ℝ := ordinaryHypergeometric (-(n : ℝ)) (-(r : ℝ)) (1 : ℝ) (2 : ℝ)

/-- The asymptotic formula when both `n` and `r` are large. -/
noncomputable def G (n r : ℕ) : ℝ :=
  let s : ℝ := √((n : ℝ) ^ 2 + (r : ℝ) ^ 2)
  ((r + s) / n) ^ n * ((n + s) / r) ^ r * (n + r + s) / (2 * √(2 * Real.pi * n * r * s))

theorem main :
    (∀ r : ℕ, (fun n : ℕ => F n r) ~[atTop] (fun n : ℕ => (2 * (n : ℝ)) ^ r / (r.factorial : ℝ))) ∧
    (fun p : ℕ × ℕ => F p.1 p.2) ~[atTop] (fun p : ℕ × ℕ => G p.1 p.2) := by
  sorry

end OMA.S_mo_109229_c2
