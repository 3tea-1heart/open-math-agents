-- corrects: mo-363686
import Mathlib

/-!
# Face numbers of two pyramids over sums of two simplices with d + 2 facets and 2d + 1 vertices

Source: https://mathoverflow.net/questions/363686
Credit: @yhay81

For `i = 1, 2` let `P_i` be the `t_i`-fold pyramid over the sum of an `r_i`-simplex and an
`s_i`-simplex, where `d = r_i + s_i + t_i = r_i * s_i`, `r_i ≤ s_i`, `r₁ < r₂` and `s₂ < s₁`.
The source gives a formula for the number `f_k` of `k`-dimensional faces (`faces` below, with
integer subtraction) and asks for a proof of the inequality (1): `f_k(P₁) < f_k(P₂)` for each
`k` in `[2, d - 2]`.

The former edition states (1) literally. It fails at the endpoint `k = d - 2`, where both sides
are always equal, and this says nothing about the other values of `k`.

This edition settles (1) for every `k` in `[2, d - 2]`: the strict inequality holds
when `k < d - r₁`, and the two numbers are equal when `k ≥ d - r₁`. The hypotheses force `r₁ ≥ 2`,
so `k = d - 2` always belongs to the second case.

As in the source, the face numbers are taken from the formula; the formula itself is not proved
here. The source also asks whether (1) is known; that question about the literature is not treated.
-/

namespace OMA.S_mo_363686_c2

/-- The number of `k`-dimensional faces of the `t`-fold pyramid over the sum of an `r`-simplex and
an `s`-simplex in complementary subspaces, by the formula in the source. -/
def faces (r s t k : ℕ) : ℤ :=
  (Nat.choose (r + s + t + 2) (k + 2) : ℤ) - (Nat.choose (s + t + 1) (k + 2) : ℤ)
    - (Nat.choose (r + t + 1) (k + 2) : ℤ) + (Nat.choose (t + 1) (k + 2) : ℤ)

theorem main : ∀ d r₁ s₁ t₁ r₂ s₂ t₂ : ℕ,
    2 ≤ d → 0 < r₁ → r₁ < r₂ → 0 < s₂ → s₂ < s₁ → r₁ ≤ s₁ → r₂ ≤ s₂ →
    d = r₁ + s₁ + t₁ → d = r₂ + s₂ + t₂ → d = r₁ * s₁ → d = r₂ * s₂ →
    ∀ k : ℕ, 2 ≤ k → k ≤ d - 2 →
      (k < d - r₁ → faces r₁ s₁ t₁ k < faces r₂ s₂ t₂ k) ∧
      (d - r₁ ≤ k → faces r₁ s₁ t₁ k = faces r₂ s₂ t₂ k) := by
  sorry

end OMA.S_mo_363686_c2
