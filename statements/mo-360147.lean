import Mathlib

/-!
# Spherical harmonics expansion: pointwise convergence almost everywhere

Source: https://mathoverflow.net/questions/360147
Credit: @jobiweiss
Formalization: AI-generated with Claude Code (model claude-opus-5-6).

The spherical harmonic expansion of every `f ∈ L²(S²)` converges to `f` in `L²`. The source asks
whether it also converges pointwise almost everywhere. `main` is the affirmative form, for the
partial sums over all degrees `ℓ ≤ N` and all orders `|m| ≤ ℓ`; an `f` whose expansion fails to
converge to `f` on a set of positive measure refutes it.

Conventions.
* As in the source, functions on the sphere are written in spherical coordinates `(θ, φ)`, with
  `0 < θ < π`, `0 < φ < 2π` and the measure `sin θ dθ dφ`. The poles and the meridian `φ = 0`,
  which are left out, have surface measure zero.
* `L²` is `MemLp f 2` for complex-valued `f`. Two functions equal almost everywhere have the same
  coefficients, so the statement does not depend on the representative.
* `Y_ℓ^m(θ, φ) = √((2ℓ+1)/(4π) · (ℓ-|m|)!/(ℓ+|m|)!) · (sin θ)^|m| · P_ℓ^(|m|)(cos θ) · e^(imφ)`,
  where `P_ℓ^(k)` is the `k`-th derivative of the Legendre polynomial
  `P_ℓ = (1/(2^ℓ ℓ!)) · dˡ/dxˡ (x²-1)^ℓ` (Rodrigues' formula). Other conventions change `Y_ℓ^m`
  by a sign depending on `ℓ` and `m`, which cancels in `f_ℓ^m Y_ℓ^m`.
-/

namespace OMA.S_mo_360147

open MeasureTheory Filter Topology

/-- The surface measure `sin θ dθ dφ` of the unit sphere in the coordinates `p = (θ, φ)`. -/
noncomputable def sphereMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi))).withDensity
    fun p => ENNReal.ofReal (Real.sin p.1)

/-- The `k`-th derivative of the Legendre polynomial `P_ℓ`, by Rodrigues' formula. -/
noncomputable def legendreDeriv (l k : ℕ) : Polynomial ℝ :=
  Polynomial.C (1 / (2 ^ l * (l.factorial : ℝ))) *
    Polynomial.derivative^[l + k] ((Polynomial.X ^ 2 - 1) ^ l)

/-- The Laplace spherical harmonic `Y_ℓ^m`, meant for `|m| ≤ ℓ`. -/
noncomputable def Y (l : ℕ) (m : ℤ) (p : ℝ × ℝ) : ℂ :=
  ((Real.sqrt ((2 * l + 1) / (4 * Real.pi) *
        ((l - m.natAbs).factorial / (l + m.natAbs).factorial)) *
      Real.sin p.1 ^ m.natAbs * (legendreDeriv l m.natAbs).eval (Real.cos p.1) : ℝ) : ℂ) *
    Complex.exp (Complex.I * m * p.2)

/-- The coefficient `f_ℓ^m = ∫ f · conj(Y_ℓ^m) sin θ dθ dφ`. -/
noncomputable def coeff (f : ℝ × ℝ → ℂ) (l : ℕ) (m : ℤ) : ℂ :=
  ∫ p, f p * (starRingEnd ℂ) (Y l m p) ∂sphereMeasure

/-- The partial sum over all degrees `ℓ ≤ N` and all orders `-ℓ ≤ m ≤ ℓ`. -/
noncomputable def partialSum (f : ℝ × ℝ → ℂ) (N : ℕ) (p : ℝ × ℝ) : ℂ :=
  ∑ l ∈ Finset.range (N + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) l, coeff f l m * Y l m p

/-- For every `f ∈ L²(S²)` the spherical harmonic expansion converges to `f` almost everywhere. -/
theorem main : ∀ f : ℝ × ℝ → ℂ, MemLp f 2 sphereMeasure →
    ∀ᵐ p ∂sphereMeasure, Tendsto (fun N => partialSum f N p) atTop (𝓝 (f p)) := by
  sorry

end OMA.S_mo_360147
