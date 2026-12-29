-- corrects: mo-405249
import Mathlib

/-!
# The characteristic formula for the transport equation on an interval

Source: https://mathoverflow.net/questions/405249
Credit: @yhay81

The question considers `u_t + c(x) u_x = 0` on `(0,T) × (0,1)` with `u(0,x) = g(x)`, `u(t,0) = f(t)`,
where `c : (0,1) → (ε,∞)` and the ODE `x' = c(x)`, `x(0) = x₀` has a unique solution in `W^{1,∞}`.
With `β(x) = ∫₀ˣ dy / c(y)` it guesses the solution
`u(t,x) = g(β⁻¹(β(x) - t))` for `t ≤ β(x)` and `u(t,x) = f(t - β(x))` for `t > β(x)`,
and asks for a rigorous proof. The statement below is that the guess is right: it is a solution, and
the only one.

The former edition treated only a constant speed and `g(x) = x²`, without the boundary condition,
the function `β` or the assumption on the ODE.

Conventions.
* No continuity or measurability of `c` is assumed, only the ODE assumption. A `W^{1,∞}` function of
  time is a Lipschitz function, and the ODE holds for almost every time. As `c` lives on `(0,1)` and
  `c > ε`, a characteristic may leave the interval before time `T`; it is followed up to time `T` or
  up to its arrival at `x = 1`. The starting points are `0 ≤ x₀ < 1`.
* The question does not fix the regularity of `f`, `g` and `u`. Here `f`, `g` are locally Lipschitz
  (for example `C¹`), and a solution is continuous up to `t = 0` and `x = 0`, locally Lipschitz
  inside, and satisfies the equation almost everywhere.
* If `f(0) ≠ g(0)` the formula jumps across the curve `t = β(x)`. So in part (2), where `f` and `g`
  are arbitrary locally Lipschitz functions on `(0,T)` and `(0,1)`, continuity and the Lipschitz
  condition are required only off this curve. In part (3) the data are locally Lipschitz on `[0,T)`
  and `[0,1)` with `f(0) = g(0)`, and no curve is removed.
* Part (4) says that for continuous `c` and differentiable `f`, `g` the equation holds at every
  point off the curve, which is the direct check suggested in the comment of Piyush Grover.
-/

namespace OMA.S_mo_405249_c2

open MeasureTheory Set

/-- `x` solves `x' = c(x)`, `x(0) = x₀` in `W^{1,∞}(0,τ)` with values in `(0,1)`, where `τ` is the
final time `T` or the time of arrival at the end point `1`. -/
def IsCharacteristic (c : ℝ → ℝ) (T x₀ τ : ℝ) (x : ℝ → ℝ) : Prop :=
  0 < τ ∧ τ ≤ T ∧ (∃ K, LipschitzOnWith K x (Icc 0 τ)) ∧ x 0 = x₀ ∧
    (∀ t ∈ Ioo 0 τ, x t ∈ Ioo (0 : ℝ) 1) ∧
    (∀ᵐ t, t ∈ Ioo 0 τ → HasDerivAt x (c (x t)) t) ∧ (τ = T ∨ x τ = 1)

/-- The ODE `x' = c(x)`, `x(0) = x₀` has exactly one such solution. -/
def HasUniqueCharacteristic (c : ℝ → ℝ) (T x₀ : ℝ) : Prop :=
  ∃ τ x, IsCharacteristic c T x₀ τ x ∧
    ∀ τ' x', IsCharacteristic c T x₀ τ' x' → τ' = τ ∧ EqOn x' x (Icc 0 τ)

/-- `β(x) = ∫₀ˣ dy / c(y)`. -/
noncomputable def beta (c : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, 1 / c y

/-- The formula guessed in the question, at the point `p = (t,x)`. -/
noncomputable def formula (c f g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ beta c p.2 then g (Function.invFunOn (beta c) (Ico 0 1) (beta c p.2 - p.1))
  else f (p.1 - beta c p.2)

/-- The equation `u_t + c(x) u_x = 0` at the point `p = (t,x)`. -/
def EquationAt (c : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ ut ux : ℝ, HasDerivAt (fun t => u (t, p.2)) ut p.1 ∧ HasDerivAt (fun x => u (p.1, x)) ux p.2 ∧
    ut + c p.2 * ux = 0

/-- `u` solves the initial-boundary value problem, with possible jumps on the set `Γ`. -/
structure IsSolution (T : ℝ) (c f g : ℝ → ℝ) (Γ : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn u ((Ico 0 T ×ˢ Ico 0 1) \ Γ)
  locallyLipschitzOn : LocallyLipschitzOn ((Ioo 0 T ×ˢ Ioo 0 1) \ Γ) u
  equation : ∀ᵐ p : ℝ × ℝ, p ∈ Ioo 0 T ×ˢ Ioo 0 1 → EquationAt c u p
  initial : ∀ x ∈ Ico (0 : ℝ) 1, (0, x) ∉ Γ → u (0, x) = g x
  boundary : ∀ t ∈ Ico 0 T, (t, 0) ∉ Γ → u (t, 0) = f t

theorem main : ∀ (ε T : ℝ) (c : ℝ → ℝ), 0 < ε → 0 < T → (∀ x ∈ Ioo (0 : ℝ) 1, ε < c x) →
    (∀ x₀ ∈ Ico (0 : ℝ) 1, HasUniqueCharacteristic c T x₀) →
    -- (1) the function `β` is a genuine integral and has an inverse
    (IntervalIntegrable (fun y => 1 / c y) volume 0 1 ∧
      ContinuousOn (beta c) (Icc 0 1) ∧ StrictMonoOn (beta c) (Icc 0 1)) ∧
    -- (2) for general data the formula gives the unique solution off the curve `t = β(x)`
    (∀ f g : ℝ → ℝ, LocallyLipschitzOn (Ioo 0 T) f → LocallyLipschitzOn (Ioo 0 1) g →
      ∀ u : ℝ × ℝ → ℝ, IsSolution T c f g {p | p.1 = beta c p.2} u ↔
        ∀ p ∈ Ico 0 T ×ˢ Ico (0 : ℝ) 1, p.1 ≠ beta c p.2 → u p = formula c f g p) ∧
    -- (3) for compatible data the formula gives the unique solution on the whole domain
    (∀ f g : ℝ → ℝ, LocallyLipschitzOn (Ico 0 T) f → LocallyLipschitzOn (Ico 0 1) g → f 0 = g 0 →
      ∀ u : ℝ × ℝ → ℝ, IsSolution T c f g ∅ u ↔
        ∀ p ∈ Ico 0 T ×ˢ Ico (0 : ℝ) 1, u p = formula c f g p) ∧
    -- (4) for continuous speed and differentiable data the equation holds at every point off the curve
    (∀ f g : ℝ → ℝ, ContinuousOn c (Ioo 0 1) →
      DifferentiableOn ℝ f (Ioo 0 T) → DifferentiableOn ℝ g (Ioo 0 1) →
      ∀ p ∈ Ioo 0 T ×ˢ Ioo (0 : ℝ) 1, p.1 ≠ beta c p.2 → EquationAt c (formula c f g) p) := by
  sorry

end OMA.S_mo_405249_c2
