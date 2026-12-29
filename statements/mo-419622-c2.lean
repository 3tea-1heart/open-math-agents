-- corrects: mo-419622
import Mathlib

/-!
# Bounded gradients and weak convergence of gradients

Source: https://mathoverflow.net/questions/419622
Credit: @yhay81

Question. If `Φ_ε` is bounded in `L^∞(ℝ^{2d})` and `∇Φ_ε` is bounded in `L^∞(ℝ^{2d})`, is it true
that `∇Φ_ε → ∇Φ`, where `Φ` is the limit of `Φ_ε` as `ε → 0` (in the weak sense)?

The former edition asked for convergence of the gradients at every point. Here convergence is
taken in the weak sense, as the question says.

Conventions.
* The gradient is the weak (distributional) gradient, defined by integration by parts against
  smooth compactly supported functions.
* Weak convergence in `L^∞` is weak-* convergence, that is, convergence of the integrals against
  every `L^1` function. It is used both for `Φ_ε → Φ` (hypothesis) and for `∇Φ_ε → ∇Φ`
  (conclusion). The limit `Φ` is taken in `L^∞`.
* The family is indexed by `ε ∈ (0, 1]`, and the limit is taken for `ε → 0` from the right.

`main` states that the answer is yes: the limit `Φ` has a weak gradient in `L^∞`, and `∇Φ_ε`
converges to it in the weak sense.

The answer of Iosif Pinelis on the page is `No`, with the example
`Φ_ε(x) = ε exp(-|x|^2) cos(|x|/ε)` and `Φ = 0`. The gradients of this example do not converge
pointwise. This edition does not treat pointwise or norm convergence.
-/

namespace OMA.S_mo_419622_c2

open Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

/-- The space `ℝ^{2d}` with its Euclidean norm. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin (2 * d))

/-- `G` is a weak gradient of `u`: `∫ u ∂_v φ = - ∫ ⟨G, v⟩ φ` for every smooth compactly
supported `φ` and every direction `v`. -/
def IsWeakGradient {d : ℕ} (u : E d → ℝ) (G : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : E d,
    ∫ x, u x * fderiv ℝ φ x v = - ∫ x, inner ℝ (G x) v * φ x

/-- The family `u ε`, `0 < ε ≤ 1`, is bounded in `L^∞`. -/
def BoundedInLinfty {d : ℕ} {F : Type} [NormedAddCommGroup F] (u : ℝ → E d → F) : Prop :=
  ∃ C : ℝ≥0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
    MemLp (u ε) ∞ volume ∧ eLpNorm (u ε) ∞ volume ≤ C

/-- Weak-* convergence `u ε → u₀` in `L^∞` as `ε → 0+`: the integrals against every `L^1`
function converge. -/
def TendstoWeakly {d : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u : ℝ → E d → F) (u₀ : E d → F) : Prop :=
  ∀ g : E d → F, Integrable g volume →
    Tendsto (fun ε => ∫ x, inner ℝ (u ε x) (g x)) (𝓝[>] 0) (𝓝 (∫ x, inner ℝ (u₀ x) (g x)))

/-- If `Φ ε` and its weak gradients `DΦ ε` are bounded in `L^∞` and `Φ ε → Φ₀` weakly, then `Φ₀`
has a weak gradient in `L^∞`, and `DΦ ε` converges weakly to the weak gradient of `Φ₀`. -/
theorem main : ∀ (d : ℕ) (Φ : ℝ → E d → ℝ) (DΦ : ℝ → E d → E d) (Φ₀ : E d → ℝ),
    (∀ ε ∈ Set.Ioc (0 : ℝ) 1, IsWeakGradient (Φ ε) (DΦ ε)) →
    BoundedInLinfty Φ → BoundedInLinfty DΦ →
    MemLp Φ₀ ∞ volume → TendstoWeakly Φ Φ₀ →
    (∃ DΦ₀ : E d → E d, MemLp DΦ₀ ∞ volume ∧ IsWeakGradient Φ₀ DΦ₀) ∧
    ∀ DΦ₀ : E d → E d, MemLp DΦ₀ ∞ volume → IsWeakGradient Φ₀ DΦ₀ →
      TendstoWeakly DΦ DΦ₀ := by
  sorry

end OMA.S_mo_419622_c2
