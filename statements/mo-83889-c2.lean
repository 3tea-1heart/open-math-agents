-- corrects: mo-83889
import Mathlib

/-!
# Integral involving Laguerre polynomial

Source: https://mathoverflow.net/questions/83889
Credit: @yhay81

The question asks for a closed form, for every `n = 0, 1, 2, ...` and all real `α`, `β`, of
`∫ L_n(x^2 + β^2) e^{-x^2/2 + i x α} dx` over the real line, where `L_n` is the Laguerre
polynomial. For `β = 0` it quotes the value
`√(2π) / (2^n n!) e^{-α^2/2} [H_n(α/√2)]^2` from Gradshteyn, with `H_n` the Hermite polynomial.

The former edition only treated a generating function written in a comment, not the integral.

The statement below is the closed form
`√(2π) e^{-α^2/2} He_n(α + β) He_n(α - β) / n!`, where `He_n` is Mathlib's
`Polynomial.hermite n`, the probabilists' Hermite polynomial. Since
`H_n(t/√2) = 2^{n/2} He_n(t)`, this is
`√(2π) / (2^n n!) e^{-α^2/2} H_n((α + β)/√2) H_n((α - β)/√2)` in the notation of the question,
and for `β = 0` it is the quoted value.
-/

namespace OMA.S_mo_83889_c2

/-- The Laguerre polynomial `L_n(y) = ∑_{k ≤ n} binom(n, k) (-1)^k y^k / k!`. -/
noncomputable def L (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1) ^ k * y ^ k / (k.factorial : ℝ)

/-- The closed form of the integral, for all `n` and all real `α`, `β`. -/
theorem main : ∀ (n : ℕ) (α β : ℝ),
    ∫ x : ℝ, (L n (x ^ 2 + β ^ 2) : ℂ) *
        Complex.exp (-(x : ℂ) ^ 2 / 2 + Complex.I * x * α) =
      ((Real.sqrt (2 * Real.pi) * Real.exp (-α ^ 2 / 2) / (n.factorial : ℝ) *
        Polynomial.aeval (α + β) (Polynomial.hermite n) *
        Polynomial.aeval (α - β) (Polynomial.hermite n) : ℝ) : ℂ) := by
  sorry

end OMA.S_mo_83889_c2
