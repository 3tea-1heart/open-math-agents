-- corrects: mo-111229
import Mathlib

/-!
# Boundary of the exceptional sets in Egorov's theorem for weakly convergent sequences in H^1

Source: https://mathoverflow.net/questions/111229
Credit: @yhay81

The source takes an open set `E` in `ℝ^n` with boundary of measure zero, and functions `f_k → f`
weakly in `H^1(E)` and almost everywhere on `E`. Egorov's theorem gives, for every `ε > 0`, a closed
set `A_ε ⊆ E` with `m(E \ A_ε) ≤ ε` on which the convergence is uniform. The question is whether
`m(∂(E \ A_ε)) = O(g(ε))` as `ε → 0` for some `g` with `g(ε) → 0` as `ε → 0`.

`BoundaryControl n` says that this holds in dimension `n`, for a suitable choice of the sets `A_ε`,
for all such `E`, `f_k` and `f`. The theorem says that, for `n ≥ 1`, it holds exactly when `n = 1`.

The former edition stated only that an almost everywhere convergent sequence of real functions is
bounded at almost every point; it had no `H^1`, no sets `A_ε` and no boundary.

Conventions.
* `E` has finite measure, as Egorov's theorem needs.
* Elements of `H^1(E)` are classes of functions modulo null sets. So `uniformly on A` means uniformly
  on `A` minus a null set. With uniform convergence at every point of `A` the property would be
  harder to satisfy, so the negative answer for `n ≥ 2` covers that reading too.
* The gradient is the weak gradient, tested with smooth functions with compact support in `E`.
  Weak convergence in `H^1(E)` is weak convergence in `L^2(E)` of the functions and of the gradients.
* The remark in the source that `(f_k)` is not pointwise a.e. bounded is not used as a hypothesis.
* The remarks in the source on Jordan measurability of `E \ A_ε` and on how one could use the bound
  on the gradients are not treated.

For `n ≥ 2` the counterexample is the one that fedja describes in the comments: `f_k = f + g / k`,
where `g` is in `H^1` and has a dense set of singularities.
-/

open MeasureTheory Filter Topology Asymptotics
open scoped ContDiff RealInnerProductSpace

namespace OMA.S_mo_111229_c2

/-- `G` is the weak gradient of `u` on the open set `E`. -/
def IsWeakGradient {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ E →
    ∀ i : Fin n, ∫ x in E, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x in E, G x i * φ x

/-- `u` belongs to `H^1(E)` and has weak gradient `G`. -/
def MemH1 {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  MemLp u 2 (volume.restrict E) ∧ MemLp G 2 (volume.restrict E) ∧ IsWeakGradient E u G

/-- Weak convergence in `H^1(E)` of `u k`, with gradients `G k`, to `v`, with gradient `H`. -/
def WeaklyConvergesH1 {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (G : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ w : EuclideanSpace ℝ (Fin n) → ℝ, MemLp w 2 (volume.restrict E) →
    Tendsto (fun k => ∫ x in E, u k x * w x) atTop (𝓝 (∫ x in E, v x * w x))) ∧
  (∀ W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), MemLp W 2 (volume.restrict E) →
    Tendsto (fun k => ∫ x in E, ⟪G k x, W x⟫) atTop (𝓝 (∫ x in E, ⟪H x, W x⟫)))

/-- `u k → v` uniformly on `A`, up to a null set. -/
def UniformlyOnModNull {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ N : Set (EuclideanSpace ℝ (Fin n)), volume N = 0 ∧ TendstoUniformlyOn u v atTop (A \ N)

/-- In dimension `n`, the sets `A ε` of Egorov's theorem for a sequence that converges weakly in
`H^1(E)` and a.e. can be chosen with `m(∂(E \ A ε)) = O(g ε)`, where `g ε → 0` as `ε → 0`. -/
def BoundaryControl (n : ℕ) : Prop :=
  ∀ E : Set (EuclideanSpace ℝ (Fin n)), IsOpen E → volume E < ⊤ → volume (frontier E) = 0 →
  ∀ (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (Df : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (Df₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    (∀ k, MemH1 E (f k) (Df k)) → MemH1 E f₀ Df₀ →
    WeaklyConvergesH1 E f Df f₀ Df₀ →
    (∀ᵐ x ∂volume.restrict E, Tendsto (fun k => f k x) atTop (𝓝 (f₀ x))) →
    ∃ (A : ℝ → Set (EuclideanSpace ℝ (Fin n))) (g : ℝ → ℝ),
      (∀ ε > 0, IsClosed (A ε) ∧ A ε ⊆ E ∧ volume (E \ A ε) ≤ ENNReal.ofReal ε ∧
        UniformlyOnModNull (A ε) f f₀) ∧
      Tendsto g (𝓝[>] 0) (𝓝 0) ∧
      (fun ε => (volume (frontier (E \ A ε))).toReal) =O[𝓝[>] 0] g

/-- The property holds in dimension one and fails in every higher dimension. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (BoundaryControl n ↔ n = 1) := by
  sorry

end OMA.S_mo_111229_c2
