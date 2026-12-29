-- corrects: arxiv-2405.10888
import Mathlib

/-!
# Gaussian value distribution of the Hurwitz zeta function on the critical line

**Correction (second reading).** The previous version stated Conjecture 1 of the paper, on the
`2k`-th moments. The question is the limit law: for irrational `α ∈ (0, 1)` with irrationality
exponent less than `3` and `t` uniform in `[T, 2T]`, `ζ(1/2 + it, α) / √(log T)` converges in
distribution to a centred complex Gaussian as `T → ∞`. This version states it. What changed:
`main`, the condition on `α`, and the definition `normalizedZeta`, which replaces `moment`.

Source: Winston Heap and Anurag Sahay, *The fourth moment of the Hurwitz zeta function*,
https://arxiv.org/abs/2405.10888v1, abstract and Conjecture 2.

Notes.
* Range of `α`. The question, following the abstract, takes every irrational `α ∈ (0, 1)` with
  irrationality exponent `< 3`. The printed Conjecture 2 says "almost all `0 < α < 1`", which is
  weaker, since almost every `α` has exponent `2`.
* The Gaussian. The limit is the circular complex Gaussian `Z` with `E|Z|² = 1`, of density
  `π⁻¹ exp(-|z|²)`. This constant is forced: the paper takes `ζ(1/2 + it, α)` to have mean `0` and
  variance `log T`, as in the case `k = 1` of its Conjecture 1, `∫_T^{2T} |ζ(1/2 + it, α)|² dt ∼
  T log T`, and its fourth moment bound (Theorem 1) carries second moments to the limit. The density
  printed in Conjecture 2, `(2π)⁻¹ exp(-(x² + y²)/2)`, has `E|Z|² = 2` and does not agree with this.
* Convergence in distribution is tested on bounded continuous functions. The printed form, for
  each Borel set `S`, asks for more than convergence in distribution.
* The irrationality exponent is the supremum of the `μ` for which `0 < |α - p/q| < q^(-μ)` has
  infinitely many rational solutions. It is `< 3` exactly when for some `μ < 3` there are only
  finitely many, that is, none once `q` is large.
* `HurwitzZeta.hurwitzZeta α s` continues `∑_{n ≥ 0} (n + α)^(-s)` for `0 ≤ α ≤ 1`.
-/

namespace OMA.S_arxiv_2405_10888_c2

open Filter MeasureTheory
open scoped Topology

/-- For an irrational argument, the irrationality exponent is less than three. -/
private def hasIrrationalityExponentLtThree (α : ℝ) : Prop :=
  ∃ μ : ℝ, μ < 3 ∧ ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
    1 / (q : ℝ) ^ μ ≤ |α - (p : ℝ) / q|

/-- `ζ(1/2 + it, α) / √(log T)`. -/
private noncomputable def normalizedZeta (α T t : ℝ) : ℂ :=
  HurwitzZeta.hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) /
    (Real.sqrt (Real.log T) : ℂ)

/-- Heap and Sahay, arXiv:2405.10888, the Gaussian limit law (abstract and Conjecture 2).
For irrational `α ∈ (0, 1)` of irrationality exponent less than three, the law of
`ζ(1/2 + it, α) / √(log T)` for `t` uniform in `[T, 2T]` converges weakly, as `T → ∞`, to the
centred circular complex Gaussian of density `π⁻¹ exp(-|z|²)`. -/
theorem main :
    ∀ α : ℝ, 0 < α → α < 1 → Irrational α → hasIrrationalityExponentLtThree α →
      ∀ f : BoundedContinuousFunction ℂ ℝ,
        Tendsto (fun T : ℝ => (1 / T) * ∫ t in T..(2 * T), f (normalizedZeta α T t))
          atTop (𝓝 ((1 / Real.pi) * ∫ z : ℂ, f z * Real.exp (-‖z‖ ^ 2))) := by
  sorry

end OMA.S_arxiv_2405_10888_c2
