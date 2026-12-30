-- corrects: mo-125500
import Mathlib

/-!
# Have you seen this one parameter family of distributions before?

Source: https://mathoverflow.net/questions/125500
Credit: @yhay81

For `λ > 0` the question defines the measure `ν_λ` on the real line, absolutely continuous with
respect to Lebesgue measure, with density

  `(4√2 / (λ√π)) e^(-λ²/2) sinh(2λx) x e^(-2x²)` for `x > 0` (and `0` for `x ≤ 0`),

and asks whether this one-parameter family is a well-known distribution.

Stated here is the answer, an exact identification for every `λ > 0`: `ν_λ` is the noncentral chi
distribution with `3` degrees of freedom and noncentrality parameter `λ`, scaled by the factor
`1/2`. In other words, `ν_λ` is the law of `√(X₀² + X₁² + X₂²) / 2`, where `X₀, X₁, X₂` are
independent Gaussian variables of variance `1` whose means `m₀, m₁, m₂` satisfy
`√(m₀² + m₁² + m₂²) = λ`.

Conventions. The noncentral chi distribution with `k` degrees of freedom is, as usual, the law of
the Euclidean length of a vector of `k` independent Gaussian variables of variance `1`; its
noncentrality parameter is the Euclidean length of the vector of means. The law depends on the
means only through that parameter, and the statement contains this fact for the case at hand,
because it is asserted for every mean vector `m` of length `λ`.

What was wrong with the former edition: it said only that the density is nonnegative, integrable
and has integral `1`, and left out the identification that the question asks for.

Not stated here: the further facts that the asker lists without asking about them (the limits
`λ → 0` and `λ → ∞`, and the description by a Brownian motion with drift).

The post has no answer; the identification and its proof (rotation invariance of the Gaussian
measure, then polar coordinates) are our own.
-/

namespace OMA.S_mo_125500_c2

open MeasureTheory ProbabilityTheory

/-- The noncentral chi distribution with `k` degrees of freedom: the law of `√(∑ i, X i ^ 2)`,
where the `X i` are independent Gaussian variables with mean `m i` and variance `1`. Its
noncentrality parameter is `√(∑ i, m i ^ 2)`. -/
noncomputable def noncentralChi (k : ℕ) (m : Fin k → ℝ) : Measure ℝ :=
  (Measure.pi fun i => gaussianReal (m i) 1).map fun x => √(∑ i, x i ^ 2)

/-- The measure `ν_λ` of the question, with `l` in the role of `λ`. -/
noncomputable def nu (l : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity fun x => ENNReal.ofReal
    (4 * √2 / (l * √Real.pi) * Real.exp (-(1 / 2) * l ^ 2) * Real.sinh (2 * l * x) * x *
      Real.exp (-2 * x ^ 2))

/-- For every `λ > 0`, the measure `ν_λ` is the image under `r ↦ r / 2` of the noncentral chi
distribution with `3` degrees of freedom and noncentrality parameter `λ`. -/
theorem main : ∀ l : ℝ, 0 < l → ∀ m : Fin 3 → ℝ, √(∑ i, m i ^ 2) = l →
    nu l = (noncentralChi 3 m).map fun r => r / 2 := by
  sorry

end OMA.S_mo_125500_c2
