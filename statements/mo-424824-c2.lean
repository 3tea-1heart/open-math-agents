-- corrects: mo-424824
import Mathlib

/-!
# Linear square roots of a convolution operator on the group algebra of Z/n

Source: https://mathoverflow.net/questions/424824
Credit: @yhay81

The source fixes `x` in `ℓ¹(ℤ_n)`, puts `M_x(a) = a * x` (convolution), and asks for a characterization
(formula) for the linear maps `T` with `T² = M_x`. This is its only question.

The former edition described `T` through its graph, as an invariant subspace of the doubled space. That
rewrites the equation `T² = M_x` and does not solve it. This edition gives a formula in Fourier coordinates.

Conventions. `ℓ¹(ℤ_n)` is the space of functions `ZMod n → ℂ` with `n ≥ 1`; its norm plays no role, because
all linear maps are considered. `ZMod.dft` is the discrete Fourier transform `F`, and `d = F x`.

The statement has two parts, for every `n ≥ 1` and every `x`.
1. `T² = M_x` holds exactly for the maps `T = F⁻¹ ∘ (S J S⁻¹) ∘ F`, where `S` is any invertible matrix with
   `S j k = 0` whenever `d j ≠ d k`, and `J` is a matrix of the following shape. The `k`-th column of `J` is
   `r k` times the `k`-th unit vector, where `(r k)² = d k`, except for `k` in a set `A` of zeros of `d`; for
   `k` in `A` it is the unit vector with index `f k`, where `f` is injective on `A` and `f k` is a zero of
   `d` outside `A`. Different choices of `S` and `J` can give the same `T`.
2. Every such `T` is itself a convolution operator if and only if the values `d k` are pairwise distinct.

A comment by Gro-Tsen under the question proposes the convolution by the inverse Fourier transform of any
square root of the Fourier transform of `x`. These are the maps of part 1 with `S = 1` and `A` empty; part 2
says for which `x` there are no others.
-/

namespace OMA.S_mo_424824_c2

/-- The operator `M_x : a ↦ a * x`, with `(a * x) k = ∑ j, a j * x (k - j)`. -/
noncomputable def convOp {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ) where
  toFun a k := ∑ j, a j * x (k - j)
  map_add' a b := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by ext k; simp [mul_assoc, Finset.mul_sum]

/-- The matrix whose `k`-th column is the unit vector with index `f k` for `k ∈ A`, and `r k` times the
unit vector with index `k` for `k ∉ A`. -/
def rootForm {n : ℕ} (r : ZMod n → ℂ) (A : Finset (ZMod n)) (f : ZMod n → ZMod n) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  fun j k => if k ∈ A then (if j = f k then 1 else 0) else (if j = k then r k else 0)

theorem main : ∀ (n : ℕ) [NeZero n] (x : ZMod n → ℂ),
    (∀ T : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ),
      T ∘ₗ T = convOp x ↔
        ∃ (S : Matrix (ZMod n) (ZMod n) ℂ) (r : ZMod n → ℂ) (A : Finset (ZMod n))
          (f : ZMod n → ZMod n),
          IsUnit S ∧ (∀ j k, ZMod.dft x j ≠ ZMod.dft x k → S j k = 0) ∧
          (∀ k, r k ^ 2 = ZMod.dft x k) ∧
          (∀ k ∈ A, ZMod.dft x k = 0 ∧ ZMod.dft x (f k) = 0 ∧ f k ∉ A) ∧
          Set.InjOn f A ∧
          T = ZMod.dft.symm.toLinearMap ∘ₗ (S * rootForm r A f * S⁻¹).mulVecLin ∘ₗ
            ZMod.dft.toLinearMap) ∧
    ((∀ T : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ), T ∘ₗ T = convOp x → ∃ y, T = convOp y) ↔
      Function.Injective (ZMod.dft x)) := by
  sorry

end OMA.S_mo_424824_c2
