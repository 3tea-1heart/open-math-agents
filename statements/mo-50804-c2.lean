-- corrects: mo-50804
import Mathlib

/-!
# Deciding whether a given power series is modular or not

Source: https://mathoverflow.net/questions/50804
Credit: @yhay81

The source defines two power series `p = 4q + 12q² - ...` and `μ(q) = 4096q - 294912q² + ...` by
`μ(q) = p(4+p)⁵/(1+4p)⁵` and `μ(q⁵) = p⁵(4+p)/(1+4p)`. It asks whether `μ(q)` can be identified with
a known modular function, or whether one can show that `μ(q)` is not modular at all.
The former edition stated only an algebraic identity for the degree 3 parametrization that the
source recalls as background, not this question.

The answer stated here is that `μ` is not modular:
* the relations, together with `p = 4q + O(q²)`, have exactly one solution `(p, μ)` in power series
  over `ℚ`;
* no function `F` that is meromorphic on the upper half plane and transforms with some integral
  weight `k` under some subgroup of finite index in `SL₂(ℤ)` has the expansion `F(τ) = μ(q)`,
  `q = exp(2πiτ/h)`, for `Im τ` large, whatever the width `h > 0`.

Weight `0` is the case of modular functions. Nothing is required of `F` at the cusps, which makes the
negative result stronger. At a pole `F` may be given the value `0`.

Idea of the proof: if such an `F` exists, the two relations and the map `τ ↦ 5τ` show that `p` is
holomorphic on the whole disc `|q| < 1` and omits the value `-1/4`. Estimates of Schwarz lemma type
at a point of smallest `|q|` with `|p(q)| = 1` then contradict `p'(0) = 4`.

Not treated: the source's general expectation that modularity can occur in other similar
parametrizations.
-/

open UpperHalfPlane

namespace OMA.S_mo_50804_c2

/-- The relations of the source, with denominators cleared (`1 + 4p` is an invertible power series):
`p = 4q + O(q²)`, `μ(q) = p(4+p)⁵/(1+4p)⁵` and `μ(q⁵) = p⁵(4+p)/(1+4p)`. -/
def Defines (p μ : PowerSeries ℚ) : Prop :=
  PowerSeries.coeff 0 p = 0 ∧ PowerSeries.coeff 1 p = 4 ∧
  μ * (1 + 4 * p) ^ 5 = p * (4 + p) ^ 5 ∧
  PowerSeries.expand 5 (by norm_num) μ * (1 + 4 * p) = p ^ 5 * (4 + p)

/-- `F` is meromorphic on the upper half plane and transforms with some integral weight `k` under
some subgroup `Γ` of finite index in `SL₂(ℤ)`. No condition is imposed at the cusps. -/
def IsWeaklyModular (F : ℍ → ℂ) : Prop :=
  MeromorphicOn (fun z : ℂ => F (UpperHalfPlane.ofComplex z)) {z | 0 < z.im} ∧
  ∃ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (k : ℤ), Γ.FiniteIndex ∧
    ∀ γ ∈ Γ, ∀ τ : ℍ, F (γ • τ) = ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) ^ k * F τ

theorem main :
    (∃! x : PowerSeries ℚ × PowerSeries ℚ, Defines x.1 x.2) ∧
    ∀ p μ : PowerSeries ℚ, Defines p μ →
      ¬ ∃ (F : ℍ → ℂ) (h T : ℝ), 0 < h ∧ IsWeaklyModular F ∧ ∀ τ : ℍ, T < τ.im →
        HasSum (fun n : ℕ => ((PowerSeries.coeff n μ : ℚ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * τ / h) ^ n) (F τ) := by
  sorry

end OMA.S_mo_50804_c2
