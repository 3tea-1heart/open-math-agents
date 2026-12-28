-- corrects: mo-102487
import Mathlib

/-!
# When is the reproducing kernel of a frame a convolution kernel?

Source: https://mathoverflow.net/questions/102487
Credit: @yhay81

The question: a Hilbert space `H` of functions is spanned by a frame `f_n` with dual frame `g_n`, and
`K(y,y') = ∑_n f_n(y) g_n(y')` satisfies `f(y) = ∫ f(y') K(y,y') dy'`. The asker assumes that in general
`K` is not a convolution kernel `K'(y-y')`, and asks whether this is true and under what conditions
`K` is a convolution kernel.

The former edition treated finite sums of products of square-summable functions on an infinite discrete
group; the frame condition, the space `H` and the reproducing property do not occur in its statement.

Setting. `G` is a locally compact abelian group with a Haar measure (for example the real line), and `H` is
a complete space of square-integrable functions on `G` with the `L²` inner product and continuous
point evaluations (Mathlib's `RKHS`), so that a reproducing kernel exists. Functions are complex valued,
so `g_n(y')` carries a complex conjugation. The dual frame may be any frame `g` with
`h = ∑_n ⟪g_n, h⟫ f_n` for all `h` in `H`; this includes the canonical dual frame.

What is stated:
1. The series for `K` converges at every point, `K` has the reproducing property, and `K` is a convolution
   kernel if and only if `H` is invariant under translations. The condition involves only `H`, not the
   choice of the frame or its dual; in particular it does not involve tightness, about which the asker
   wonders in a comment.
2. `K` is not always a convolution kernel: on the real line the indicator functions of the intervals
   `[n, n+1)`, `n ∈ ℤ`, are an orthonormal frame of such a space `H`, and their kernel is not one.
3. In the last comment the asker takes a frame of the whole space `L²`, truncates the sum, and asks whether
   the result is a convolution kernel for general frames, as for the Fourier basis. On the circle,
   every finite partial sum for the Fourier basis is a convolution kernel, but there is an orthonormal
   frame of `L²` made of continuous functions for which no nonempty finite partial sum is one.

Not treated: a description of all truncated sums that are convolution kernels, and the untruncated
sum for a frame of all of `L²(ℝ)`, which is not a reproducing kernel Hilbert space, as Noah Stein
points out in a comment.
-/

namespace OMA.S_mo_102487_c2

open MeasureTheory ComplexConjugate
open scoped InnerProductSpace

/-- `f` is a frame of the Hilbert space `H`: `A ‖h‖² ≤ ∑ |⟪f n, h⟫|² ≤ B ‖h‖²` with `A > 0`. -/
def IsFrame {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f : ι → H) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ ∀ h : H, Summable (fun n => ‖⟪f n, h⟫_ℂ‖ ^ 2) ∧
    A * ‖h‖ ^ 2 ≤ ∑' n, ‖⟪f n, h⟫_ℂ‖ ^ 2 ∧ ∑' n, ‖⟪f n, h⟫_ℂ‖ ^ 2 ≤ B * ‖h‖ ^ 2

/-- `f` and `g` are frames and `g` is dual to `f`: `h = ∑ ⟪g n, h⟫ f n` for all `h`. -/
def IsDualFramePair {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f g : ι → H) : Prop :=
  IsFrame f ∧ IsFrame g ∧ ∀ h : H, HasSum (fun n => ⟪g n, h⟫_ℂ • f n) h

/-- The functions in `H` are square integrable and the inner product of `H` is that of `L²(μ)`. -/
def HasL2Inner {G : Type*} [MeasurableSpace G] (μ : Measure G) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [RKHS ℂ H G ℂ] : Prop :=
  (∀ h : H, MemLp (fun y => h y) 2 μ) ∧
    ∀ h₁ h₂ : H, ⟪h₁, h₂⟫_ℂ = ∫ y, conj (h₁ y) * h₂ y ∂μ

/-- `K(x, y) = k(x - y)` for some function `k`. -/
def IsConvolutionKernel {G : Type*} [AddCommGroup G] (K : G → G → ℂ) : Prop :=
  ∃ k : G → ℂ, ∀ x y, K x y = k (x - y)

/-- All translates of functions in `H` belong to `H`. -/
def TranslationInvariant (G H : Type*) [AddCommGroup G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [RKHS ℂ H G ℂ] : Prop :=
  ∀ (a : G) (h : H), ∃ h' : H, ∀ x, h' x = h (x + a)

theorem main :
    (∀ {G H ι : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsAddHaarMeasure]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H G ℂ]
      (f g : ι → H), HasL2Inner μ H → IsDualFramePair f g →
        (∀ x y, Summable fun n => f n x * conj (g n y)) ∧
        (∀ (h : H) (x : G), h x = ∫ y, h y * (∑' n, f n x * conj (g n y)) ∂μ) ∧
        (IsConvolutionKernel (fun x y : G => ∑' n, f n x * conj (g n y)) ↔
          TranslationInvariant G H)) ∧
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : RKHS ℂ H ℝ ℂ) (f : ℤ → H), HasL2Inner volume H ∧
        (∀ n x, f n x = Set.indicator (Set.Ico (n : ℝ) (n + 1)) 1 x) ∧
        Orthonormal ℂ f ∧ IsDualFramePair f f ∧
        ¬ IsConvolutionKernel (fun x y : ℝ => ∑' n, f n x * conj (f n y))) ∧
    (∀ (T : ℝ) [Fact (0 < T)],
      (∀ F : Finset ℤ, IsConvolutionKernel
        (fun x y : AddCircle T => ∑ n ∈ F, fourier n x * conj (fourier n y))) ∧
      ∃ φ : ℤ → C(AddCircle T, ℂ),
        Orthonormal ℂ (fun n => ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (φ n)) ∧
        IsDualFramePair (fun n => ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (φ n))
          (fun n => ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (φ n)) ∧
        ∀ F : Finset ℤ, F.Nonempty → ¬ IsConvolutionKernel
          (fun x y : AddCircle T => ∑ n ∈ F, φ n x * conj (φ n y))) := by
  sorry

end OMA.S_mo_102487_c2
