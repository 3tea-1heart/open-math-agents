-- corrects: mo-371476
import Mathlib

/-!
# The periodic Hilbert transform on the Besov space `B^0_{∞,∞}`

Source: https://mathoverflow.net/questions/371476
Credit: @yhay81

The source asks whether the Hilbert transform of periodic functions,
`H f (x) = (1/2π) P.V. ∫_{-π}^{π} cot((x - y)/2) f(y) dy`, maps the Besov space `B^0_{∞,∞}`
continuously to itself, and, if not, for counterexamples. The statement below says that it does.

The former edition bounded the positive and the negative frequencies of each dyadic annulus
separately. In that norm the boundedness of `H` is immediate, and the comparison with the usual norm
was not part of the statement. Here each dyadic block contains both signs, as in the usual definition.

Conventions.
* A periodic distribution is represented by its sequence of Fourier coefficients `a : ℤ → ℂ`.
* The norm of `B^0_{∞,∞}` is `sup_j ‖Δ_j a‖_∞`, for the smooth dyadic resolution built from a cutoff
  function `χ`; the theorem is stated for every such `χ`. The space consists of the `a` of finite
  norm. (Finiteness forces `a` to be bounded, so `a` does belong to a periodic distribution.)
* On distributions `H` is the Fourier multiplier `-i sgn(n)`. The first part of the theorem ties this
  to the integral in the source: for every periodic `C^1` function the principal value exists at every
  point, is continuous and periodic, and has the Fourier coefficients given by the multiplier. The
  integrand is `2π`-periodic in `y`, so the period of integration is centred at `x`.

Proof idea: on each block, the projection to the positive frequencies agrees with convolution by a
modulated combination of Fejér kernels, whose `L^1` norms are bounded independently of the block.
-/

open Filter Topology
open scoped NNReal ContDiff

namespace OMA.S_mo_371476_c2

/-- The `n`-th Fourier coefficient of a `2π`-periodic function. -/
noncomputable def coeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) * ∫ x in (-Real.pi)..Real.pi, f x * Complex.exp (-(Complex.I * n * x))

/-- The truncated integral `(1/2π) ∫_{ε < |x - y| < π} cot((x - y)/2) f(y) dy`. -/
noncomputable def truncated (f : ℝ → ℂ) (ε x : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) *
    ∫ y in {y : ℝ | ε < |x - y| ∧ |x - y| < Real.pi}, (Real.cot ((x - y) / 2) : ℂ) * f y

/-- `g` is the Hilbert transform of `f`, as a principal value at every point. -/
def IsHilbertTransform (f g : ℝ → ℂ) : Prop :=
  ∀ x, Tendsto (fun ε => truncated f ε x) (𝓝[>] 0) (𝓝 (g x))

/-- The Hilbert transform on Fourier coefficients: the multiplier `-i sgn(n)`. -/
noncomputable def hilbert (a : ℤ → ℂ) (n : ℤ) : ℂ := -Complex.I * (n.sign : ℂ) * a n

/-- Smooth cutoff functions: `1` on `[-1, 1]` and `0` outside `(-2, 2)`. -/
def IsCutoff (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ ξ, |ξ| ≤ 1 → χ ξ = 1) ∧ (∀ ξ, 2 ≤ |ξ| → χ ξ = 0)

/-- The dyadic resolution of unity: `φ_0 = χ` and `φ_j(ξ) = χ(ξ/2^j) - χ(ξ/2^(j-1))` for `j ≥ 1`. -/
noncomputable def dyadic (χ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, ξ => χ ξ
  | j + 1, ξ => χ (ξ / 2 ^ (j + 1)) - χ (ξ / 2 ^ j)

/-- The block `Δ_j a (x) = ∑_n φ_j(n) a_n e^{inx}`, a sum with finitely many nonzero terms. -/
noncomputable def block (χ : ℝ → ℝ) (a : ℤ → ℂ) (j : ℕ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, (dyadic χ j n : ℂ) * a n * Complex.exp (Complex.I * n * x)

/-- The norm of `B^0_{∞,∞}`: `sup_j sup_x |Δ_j a (x)|`, with values in `[0, ∞]`. -/
noncomputable def besovNorm (χ : ℝ → ℝ) (a : ℤ → ℂ) : ENNReal :=
  ⨆ (j : ℕ) (x : ℝ), ‖block χ a j x‖ₑ

/-- Membership in `B^0_{∞,∞}`. -/
def MemBesov (χ : ℝ → ℝ) (a : ℤ → ℂ) : Prop := besovNorm χ a < ⊤

theorem main :
    (∀ f : ℝ → ℂ, ContDiff ℝ 1 f → Function.Periodic f (2 * Real.pi) →
      ∃ g : ℝ → ℂ, Continuous g ∧ Function.Periodic g (2 * Real.pi) ∧ IsHilbertTransform f g ∧
        ∀ n, coeff g n = hilbert (coeff f) n) ∧
    (∀ χ : ℝ → ℝ, IsCutoff χ → ∃ C : ℝ≥0, ∀ a : ℤ → ℂ, MemBesov χ a →
      MemBesov χ (hilbert a) ∧ besovNorm χ (hilbert a) ≤ C * besovNorm χ a) := by
  sorry

end OMA.S_mo_371476_c2
