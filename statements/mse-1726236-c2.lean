-- corrects: mse-1726236
import Mathlib

/-!
# The size of the negative values of the error term in Mertens' product formula

Source: https://math.stackexchange.com/questions/1726236
See also: Y. Lamzouri, A bias in Mertens' product formula, https://arxiv.org/abs/1410.3777,
Conjecture 1.5.
Formalization: AI-generated, corrected version.
Credit: @Genbox (original statement); corrected version by the Left to Solve team.

The question. Prove or disprove
`-∞ < liminf_{x → ∞} √x / (log log log x)² * (∏_{p ≤ x} (1 - 1/p)⁻¹ - e^γ log x) < 0`,
where `p` runs over the primes and `γ` is Euler's constant.

What changed. The original statement only gave the sign and the jumps of the product. This one is
the question itself. Lamzouri conjectures the exact value `-e^γ / (2π)` of the lower limit, which
would imply it.

Conventions. `x` is a real variable. The lower limit is taken in the extended real numbers, so that
it always exists and may be `-∞` or `+∞`. Only large `x` matter, so the values of the iterated
logarithm at small `x` play no role.
-/

namespace OMA.S_mse_1726236_c2

open Filter

/-- The product of `(1 - 1/p)⁻¹` over the primes `p ≤ x`. -/
noncomputable def mertensProduct (x : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹

/-- The error term in Mertens' formula, multiplied by `√x / (log log log x)²`. -/
noncomputable def scaledError (x : ℝ) : ℝ :=
  Real.sqrt x / (Real.log (Real.log (Real.log x))) ^ 2 *
    (mertensProduct x - Real.exp Real.eulerMascheroniConstant * Real.log x)

theorem main :
    (⊥ : EReal) < liminf (fun x : ℝ => (scaledError x : EReal)) atTop ∧
      liminf (fun x : ℝ => (scaledError x : EReal)) atTop < 0 := by
  sorry

end OMA.S_mse_1726236_c2
