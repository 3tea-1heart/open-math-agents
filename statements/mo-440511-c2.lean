-- corrects: mo-440511
import Mathlib

/-!
# Strong and weak type bounds for the perturbation operator of a function

Source: https://mathoverflow.net/questions/440511
Credit: @yhay81

For a measurable `f : ℝ → ℝ` the source defines `T_f(g)(x) = f(x + g(x)) - f(x)` on measurable functions `g`
and asks:
1. Is `f` absolutely continuous if and only if `T_f` is of strong type `(1, 1)`?
2. Is `f` of bounded variation if and only if `T_f` is of weak type `(∞, 1)`?
3. (Bonus) What property of `f` corresponds to weak type `(1, 1)`, or to strong type `(p, p)` for `1 < p < ∞`?

The theorem answers all of them, in this order: no; no; and in every case of the bonus question the property is
that `f` is Lipschitz continuous. The last part also includes `p = 1`, which shows what strong type `(1, 1)` means.

The former edition only states that `f` is `K`-Lipschitz if and only if `|f (x + h) - f x| ≤ K |h|` for all `x`
and `h`; it mentions neither absolute continuity, nor bounded variation, nor an operator bound.

Conventions. Measurable means Borel measurable, so that `T_f g` is measurable whenever `g` is. Strong type `(p, q)`:
there is a finite `C` with `‖T_f g‖_q ≤ C ‖g‖_p` for all measurable `g`. Weak type `(p, q)`, used here for `q = 1`:
there is a finite `C` with `t · |{x : |T_f g (x)| > t}|^(1/q) ≤ C ‖g‖_p` for all measurable `g` and all `t ≥ 0`.
Absolute continuity is the usual `ε`-`δ` condition for finite families of non-overlapping intervals of the real line;
it implies absolute continuity on every bounded interval.
Bounded variation means finite total variation on the real line.
-/

namespace OMA.S_mo_440511_c2

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The perturbation operator `T_f`. -/
def T (f g : ℝ → ℝ) : ℝ → ℝ := fun x => f (x + g x) - f x

/-- `T_f` is of strong type `(p, q)`. -/
def StrongType (f : ℝ → ℝ) (p q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ g : ℝ → ℝ, Measurable g →
    eLpNorm (T f g) q volume ≤ C * eLpNorm g p volume

/-- `T_f` is of weak type `(p, q)`, for finite `q`. -/
def WeakType (f : ℝ → ℝ) (p q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ g : ℝ → ℝ, Measurable g → ∀ t : ℝ≥0,
    t * volume {x : ℝ | (t : ℝ) < |T f g x|} ^ (1 / q.toReal) ≤ C * eLpNorm g p volume

/-- Absolute continuity on the real line. -/
def AbsCont (f : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (n : ℕ) (a b : Fin n → ℝ), (∀ i, a i ≤ b i) →
    Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) →
    ∑ i, (b i - a i) < δ → ∑ i, |f (b i) - f (a i)| < ε

theorem main :
    (¬ ∀ f : ℝ → ℝ, Measurable f → (AbsCont f ↔ StrongType f 1 1)) ∧
    (¬ ∀ f : ℝ → ℝ, Measurable f → (BoundedVariationOn f univ ↔ WeakType f ∞ 1)) ∧
    (∀ f : ℝ → ℝ, Measurable f → (WeakType f 1 1 ↔ ∃ K : ℝ≥0, LipschitzWith K f)) ∧
    (∀ f : ℝ → ℝ, Measurable f → ∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ →
      (StrongType f p p ↔ ∃ K : ℝ≥0, LipschitzWith K f)) := by
  sorry

end OMA.S_mo_440511_c2
