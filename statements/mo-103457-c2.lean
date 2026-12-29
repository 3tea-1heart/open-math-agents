-- corrects: mo-103457
import Mathlib

/-!
# Hessians of Fourier transforms of positive radial functions

Source: https://mathoverflow.net/questions/103457 (asked by Liviu Nicolaescu)
Credit: @yhay81

For a Schwartz function `w : ℝ → [0, ∞)` and a positive integer `m` the source puts
`F_m(x) = w(|x|²)` on `ℝ^m` and lets `H_m(w, ξ)` be the Hessian of the Fourier transform of `F_m`
at `ξ`. Problem 1 asks to describe the set `W_m` of those `w` for which `H_m(w, ξ) - H_m(w, 0)` is
positive definite for every `ξ ≠ 0`. Problem 2 asks to describe `W = ⋂_{m > 0} W_m`. The source
then gives as plausible the Conjecture: (a) `w ∈ W` if and only if `w` is completely monotone;
(b) `W_m ≠ W` for every `m`.

The theorem below treats both problems and both parts of the conjecture:
1. for every `m > 0`, `W_m` consists of all weights that do not vanish identically on `(0, ∞)`
   (if `w` vanishes there, then `F_m = 0` and all the Hessians are `0`);
2. `W` is the same set;
3. some `w ∈ W` is not completely monotone, so (a) is false;
4. `W_m = W` for every `m > 0`, so (b) is false for every `m`.

The former edition stated (a) for all weights including `w = 0`. The zero function is completely
monotone but not in `W`, and the refutation of that statement used only this degenerate case.
Here the weight in item 3 lies in `W`, hence is not zero.

Conventions: the Fourier transform is Mathlib's, with kernel `exp(-2πi⟨x, ξ⟩)`; another
normalisation rescales `ξ` and multiplies the transform by a positive constant, which does not
change `W_m`. As `F_m` is real and even, its transform is real valued; the real part in
`fourierRadial` only turns it into a function with values in `ℝ`.
-/

namespace OMA.S_mo_103457_c2

open scoped FourierTransform SchwartzMap

/-- The Fourier transform of `F_m(x) = w(|x|²)` on `ℝ^m`. -/
noncomputable def fourierRadial (m : ℕ) (w : 𝓢(ℝ, ℝ)) (ξ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (𝓕 (fun x : EuclideanSpace ℝ (Fin m) => ((w (‖x‖ ^ 2) : ℝ) : ℂ)) ξ).re

/-- `H_m(w, ξ)`: the matrix of second partial derivatives of `fourierRadial m w` at `ξ`. -/
noncomputable def hessian (m : ℕ) (w : 𝓢(ℝ, ℝ)) (ξ : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => iteratedFDeriv ℝ 2 (fourierRadial m w) ξ
    ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

/-- The set `W_m`: the nonnegative Schwartz functions `w` with `H_m(w, ξ) > H_m(w, 0)` for all
`ξ ≠ 0`, where `A > B` means that `A - B` is positive definite. -/
def weightSet (m : ℕ) : Set 𝓢(ℝ, ℝ) :=
  {w | (∀ t, 0 ≤ w t) ∧
    ∀ ξ : EuclideanSpace ℝ (Fin m), ξ ≠ 0 → (hessian m w ξ - hessian m w 0).PosDef}

/-- The set `W`, the intersection of the sets `W_m` over all positive integers `m`. -/
def weightSetAll : Set 𝓢(ℝ, ℝ) := ⋂ (m : ℕ) (_ : 0 < m), weightSet m

/-- `w` is completely monotone: `(-1)^k w^{(k)}(t) ≥ 0` for all `t > 0` and all `k ≥ 0`. -/
def CompletelyMonotone (w : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ t : ℝ, 0 < t → 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k w t

theorem main :
    (∀ m : ℕ, 0 < m → weightSet m = {w | (∀ t, 0 ≤ w t) ∧ ∃ t, 0 < t ∧ w t ≠ 0}) ∧
    weightSetAll = {w | (∀ t, 0 ≤ w t) ∧ ∃ t, 0 < t ∧ w t ≠ 0} ∧
    (∃ w ∈ weightSetAll, ¬ CompletelyMonotone w) ∧
    (∀ m : ℕ, 0 < m → weightSet m = weightSetAll) := by
  sorry

end OMA.S_mo_103457_c2
