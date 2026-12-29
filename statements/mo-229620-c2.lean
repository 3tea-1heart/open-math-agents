-- corrects: mo-229620
import Mathlib

/-!
# Which irrational rotations give radius of convergence one

Source: https://mathoverflow.net/questions/229620
Credit: @yhay81

For `q = e^{2πiω}` on the unit circle, not a root of unity, the question studies the radius of
convergence `R(q)` of `1 + ∑_{n ≥ 1} z^n / ((1 - q)(1 - q^2) ⋯ (1 - q^n))`, which it gives as
`R(q) = liminf ‖nω‖^{1/n}`, where `‖x‖` is the distance from `x` to the nearest integer. It
calls `𝓡` the set of `ω` with `R(q) = 1`. Q1 concerns the assertion that `R(q) = 1` for almost
every `q` on the unit circle. Q2 asks which irrational `ω` belong to `𝓡`, and the text before it
asks for a way to decide this for a given irrational `ω`.

The former edition stated only that the radius is `1` when `|q| < 1`, which the question calls
easy to see and sets aside.

This edition states two things.
* `R(q) = 1` for Lebesgue almost every real `ω`, which is the same as for almost every `q` on
  the unit circle: the assertion in Q1.
* An answer to Q2 for every irrational `ω`: `ω` is in `𝓡` if and only if
  `log(q_{k+1}) / q_k → 0`, where `q_0, q_1, q_2, …` are the denominators of the convergents of
  the continued fraction of `ω`.

The first part follows Fedor Petrov's comment under the question: almost every real number has
irrationality measure `2`, which is stronger. The proof of the second part uses Legendre's
theorem and the standard bounds for `|ω - p_k / q_k|`.

Conventions: `R` below is the last displayed formula of the question for `R(q)`, as a function
of `ω`; that this number is the radius of convergence is taken from the question and is not
proved here. Not treated: the bibliographic reference that Q1 asks for, and whether the
particular numbers `π`, `e`, `τ` named in the question belong to `𝓡`.
-/

namespace OMA.S_mo_229620_c2

open MeasureTheory Filter Topology

/-- `R = liminf ‖nω‖^{1/n}`, where `‖x‖ = |x - round x|` is the distance from `x` to the
nearest integer. -/
noncomputable def R (ω : ℝ) : ℝ :=
  liminf (fun n : ℕ => |n * ω - round (n * ω)| ^ (1 / (n : ℝ))) atTop

/-- `R = 1` for almost every `ω`; and an irrational `ω` satisfies `R = 1` if and only if
`log(q_{k+1}) / q_k → 0`, with `q_k` the continued fraction denominators of `ω`. -/
theorem main : (∀ᵐ ω : ℝ, R ω = 1) ∧
    ∀ ω : ℝ, Irrational ω → (R ω = 1 ↔ Tendsto (fun k : ℕ =>
      Real.log ((GenContFract.of ω).dens (k + 1)) / (GenContFract.of ω).dens k) atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_229620_c2
