-- corrects: mo-1658
import Mathlib

/-!
# Are signomial series in one variable closed under composition?

Source: https://mathoverflow.net/questions/1658
Credit: @yhay81

The source considers functions of the form `∑_{j ≥ 1} a_j x ^ (p_j)`, where the `p_j` can be any
non-negative real numbers, and asks: are they closed under composition?

Conventions. The coefficients are real and `x` is positive, so that all real powers make sense. The
exponents come in no prescribed order, so the sum is read as an unconditional (equivalently,
absolutely convergent) one, `HasSum`. Finite sums are included, since `a_j = 0` is allowed.
The composition `f (g x)` is only considered when `g` is positive on the positive axis; this leaves
out examples such as `g = -1`, mentioned in the answer of Reid Barton.

The statement `main` is the positive answer in a weak form: `f` and `g` are given by such series on
the whole positive axis, and `f (g x)` is only required to be given by such a series on some interval
`(0, r)`. Closure on the whole positive axis would imply it, so a refutation of `main` answers the
question negatively for both choices of the domain.

The former edition put `0 < g x` in the conclusion instead of the hypotheses, so that it already
failed for `g = -1`.

Not treated: the request for references and the question how general this class of functions is.
Also not treated is the smaller class suggested in that answer (positive leading term, exponents
tending to infinity, near `x = 0`).
-/

namespace OMA.S_mo_1658_c2

/-- On the set `I`, the function `f` is the sum of a series `∑ a_j x ^ (p_j)` with real coefficients
and non-negative real exponents. -/
def IsSignomialOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a p : ℕ → ℝ, (∀ j, 0 ≤ p j) ∧ ∀ x ∈ I, HasSum (fun j => a j * x ^ p j) (f x)

theorem main : ∀ f g : ℝ → ℝ,
    IsSignomialOn (Set.Ioi 0) f → IsSignomialOn (Set.Ioi 0) g → (∀ x : ℝ, 0 < x → 0 < g x) →
      ∃ r : ℝ, 0 < r ∧ IsSignomialOn (Set.Ioo 0 r) (fun x => f (g x)) := by
  sorry

end OMA.S_mo_1658_c2
