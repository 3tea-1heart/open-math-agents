-- corrects: mo-296403
import Mathlib

/-!
# L¹ approximation of an interval by 2R+1 exponentials: the exact order

Source: https://mathoverflow.net/questions/296403
Credit: @yhay81

The source fixes a subinterval I of [0,1] and asks how well 1_I can be approximated in the L¹-norm on
ℝ/ℤ by a trigonometric polynomial ∑_{|r| ≤ R} c_r e(rx), where e(t) = exp(2πit), and whether
substantially better approximations are possible with any 2R+1 different exponentials e(rx). It then
asks the same for the sawtooth function x ↦ {x}. In a comment the asker, H A Helfgott, says that
Selberg's approximant comes within distance 1/R, and asks whether one can do much better, for
instance 1/R².

The statement gives the order of magnitude, with absolute constants c, C > 0. Write L for the length
of I. For every R ≥ 0:
* some trigonometric polynomial of degree at most R is within C · min(L, 1 - L, 1/(R+1)) of 1_I;
* no linear combination of at most 2R+1 exponentials e(rx), r any integers, is closer to 1_I than
  c · min(L, 1 - L, 1/(R+1));
* the same two bounds hold for {x}, with 1/(R+1) in place of the minimum.
So for a fixed interval with 0 < L < 1 the order is exactly 1/R, and a free choice of the 2R+1
frequencies improves it by at most a constant factor.

Conventions: I = [a,b] with 0 ≤ a ≤ b ≤ 1 (the endpoints do not affect the integral), and the L¹-norm
on ℝ/ℤ is the integral over [0,1]. The best constants are not determined, and the closing remark of
the source about functions related to the Beurling-Selberg majorant is not treated separately.

The proof bounds the error from below by a Fourier coefficient at a frequency that is not used, and from
above by convolution with a Jackson-type kernel. The source page has no answer.

The former edition treated only approximation by a constant (degree zero).
-/

namespace OMA.S_mo_296403_c2

/-- The additive character `e(t) = exp(2πit)`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- The `L¹(ℝ/ℤ)` distance between `f` and the exponential sum `∑_{r ∈ S} coef r * e(r x)`. -/
noncomputable def dist1 (f : ℝ → ℂ) (S : Finset ℤ) (coef : ℤ → ℂ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ‖f x - ∑ r ∈ S, coef r * e (r * x)‖

/-- The indicator function of the interval `[a, b]`. -/
noncomputable def ind (a b : ℝ) : ℝ → ℂ := (Set.Icc a b).indicator (fun _ => 1)

/-- The sawtooth function `x ↦ {x}`. -/
noncomputable def saw (x : ℝ) : ℂ := (Int.fract x : ℝ)

theorem main : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℕ,
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (∃ coef : ℤ → ℂ, dist1 (ind a b) (Finset.Icc (-R : ℤ) R) coef
          ≤ C * min (min (b - a) (1 - (b - a))) (1 / (R + 1))) ∧
      (∀ S : Finset ℤ, S.card ≤ 2 * R + 1 → ∀ coef : ℤ → ℂ,
          c * min (min (b - a) (1 - (b - a))) (1 / (R + 1)) ≤ dist1 (ind a b) S coef)) ∧
    (∃ coef : ℤ → ℂ, dist1 saw (Finset.Icc (-R : ℤ) R) coef ≤ C * (1 / (R + 1))) ∧
    (∀ S : Finset ℤ, S.card ≤ 2 * R + 1 → ∀ coef : ℤ → ℂ,
        c * (1 / (R + 1)) ≤ dist1 saw S coef) := by
  sorry

end OMA.S_mo_296403_c2
