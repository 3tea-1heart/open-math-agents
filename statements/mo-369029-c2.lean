-- corrects: mo-369029
import Mathlib

/-!
# Is the derivative of a Sobolev function bounded pointwise by the norm of the derivative?

Source: https://mathoverflow.net/questions/369029
Credit: @yhay81

The source takes `f ∈ H^s(Ω)`, `Ω ⊆ ℝ^d`, `s > d/2`, and asks two questions.

1. Main question: does `|∇f(x)| ≤ M' ‖∇f‖_{L²(Ω)}` hold for some constant `M'`?
2. Update, for `d = 1` and `s ≥ 2`: is the reasoning correct that leads to the bound
   `|f'(x)|² ≤ M² (‖f'‖²_{L²} + ‖f''‖²_{L²})`? What is stated here is the bound itself.

The former edition stated only `d = 1`, `Ω = (-1, 1)`, `x = 0` of the first question.

The theorem answers both.
* First conjunct (no to 1): for every `d ≥ 1`, every open `Ω ⊆ ℝ^d`, every `x ∈ Ω` and every real
  `M`, the bound fails for some smooth `f` with compact support contained in `Ω`. Such an `f` lies
  in `H^s(Ω)` for every `s`. The case `d = 0`, where the gradient is trivial, is excluded.
* Second conjunct (yes to 2, constant depending on the point): for every open `Ω ⊆ ℝ` and every
  `x ∈ Ω` there is an `M` that works for all `f ∈ H²(Ω)`.
* Third conjunct (yes to 2, constant independent of the point): if `Ω` is a nonempty open
  interval, bounded or not, one `M` works for all `f ∈ H²(Ω)` and all `x ∈ Ω`.

For `s ≥ 2` the space `H^s(Ω)` is contained in `H²(Ω)`, so the last two conjuncts cover all `s ≥ 2`.

Conventions. The set `Ω` is taken open, as is usual for `H^s(Ω)`. Mathlib's `MemSobolev` concerns
tempered distributions on the whole space, so `IsH2` describes `H²(Ω)` for open `Ω ⊆ ℝ` by the
continuously differentiable representative: `f` has derivative `f'` at every point of `Ω`, the
increment of `f'` over every compact interval inside `Ω` is the integral of `f''` (so `f'` is
locally absolutely continuous with weak derivative `f''`), and `f`, `f'`, `f''` are in `L²(Ω)`. Functions are real-valued, and `L²` norms are taken over `Ω`.

The update in the source credits Nate Eldredge with a counterexample to the main question.
-/

namespace OMA.S_mo_369029_c2

open MeasureTheory

/-- `f ∈ H²(Ω)` for an open set `Ω ⊆ ℝ`, where `f` is the continuously differentiable
representative, `f'` its derivative and `f''` its second weak derivative. -/
structure IsH2 (Ω : Set ℝ) (f f' f'' : ℝ → ℝ) : Prop where
  memLp : MemLp f 2 (volume.restrict Ω)
  memLp' : MemLp f' 2 (volume.restrict Ω)
  memLp'' : MemLp f'' 2 (volume.restrict Ω)
  hasDerivAt : ∀ x ∈ Ω, HasDerivAt f (f' x) x
  integral_eq : ∀ x ∈ Ω, ∀ y ∈ Ω, Set.uIcc x y ⊆ Ω → f' y - f' x = ∫ t in x..y, f'' t

theorem main :
    (∀ d : ℕ, 0 < d → ∀ Ω : Set (EuclideanSpace ℝ (Fin d)), IsOpen Ω → ∀ x ∈ Ω, ∀ M : ℝ,
      ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
          M * Real.sqrt (∫ y in Ω, ‖gradient f y‖ ^ 2) < ‖gradient f x‖) ∧
    (∀ Ω : Set ℝ, IsOpen Ω → ∀ x ∈ Ω, ∃ M : ℝ, 0 < M ∧
      ∀ f f' f'' : ℝ → ℝ, IsH2 Ω f f' f'' →
        |f' x| ^ 2 ≤ M ^ 2 * ((∫ y in Ω, |f' y| ^ 2) + ∫ y in Ω, |f'' y| ^ 2)) ∧
    (∀ Ω : Set ℝ, IsOpen Ω → Ω.OrdConnected → Ω.Nonempty → ∃ M : ℝ, 0 < M ∧
      ∀ f f' f'' : ℝ → ℝ, IsH2 Ω f f' f'' → ∀ x ∈ Ω,
        |f' x| ^ 2 ≤ M ^ 2 * ((∫ y in Ω, |f' y| ^ 2) + ∫ y in Ω, |f'' y| ^ 2)) := by
  sorry

end OMA.S_mo_369029_c2
