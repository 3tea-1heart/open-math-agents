-- corrects: mo-239166
import Mathlib

/-!
# A limit of weighted Riemann sums with divisor-sum weights, and its analytic continuation

Source: https://mathoverflow.net/questions/239166
Credit: @yhay81

The question. Let `c_r = ∑_{d ∣ r} a_d` and let `f` be continuous with convergent integral. The asker
believes that
`lim_{k → ∞} lim_{nh → k} ∑_{r=1}^n c_r f(hr) h = (∫_0^∞ f(x) dx) * ∑_{r ≥ 1} a_r / r`,
asks how to prove it rigorously, and asks whether the left side can be analytically continued, since
the right side resembles a Dirichlet series.

The former edition states only that the coefficient of `x^6` in the asker's rearrangement is
`∑_{d ∣ 6} a_d`. It contains neither the limit formula nor the continuation.

This edition has three parts.
1. The formula holds for every such `f` whenever `∑ a_r / r` converges absolutely.
2. The source states no hypothesis on `a`. Plain convergence of `∑ a_r / r` is not enough: for some
   `a` with `∑ a_r / r` convergent, the inner limit exists for no continuous `f` and no `k > 0` with
   `f k ≠ 0` (so for `f x = exp (-x)` it exists for no `k > 0`).
3. The source does not name the variable of the continuation. Here `a_r` is replaced by
   `a_r r^(1-s)`, which turns the series on the right into `∑ a_r / r^s` and gives back the formula
   at `s = 1`. If this series converges absolutely for `Re s > σ`, then the left side equals
   `(∫_0^∞ f) * ∑ a_r / r^s` there, and, when `∫_0^∞ f ≠ 0`, it continues analytically to an open set
   `U` containing this half-plane if and only if the Dirichlet series does.

Conventions. The inner limit is over pairs `(n, h)` with `n → ∞` and `nh → k`, where `k > 0`; so `h` is
positive from some point on and tends to `0`. The integral is the limit of `∫_0^k f` as `k → ∞`, so
absolute convergence is allowed but not required. `a` and `f` may be complex-valued, `f` is only
required to be continuous on `[0, ∞)`, and `a 0` plays no role. In a comment Fedor Petrov suggests a
stronger condition on `f` to bound partial Riemann sums; it is not needed here because `k` is fixed
in the inner limit.

The variant in the source where the integrals are raised to a power `s` is not treated.
-/

namespace OMA.S_mo_239166_c2

open Filter Topology

/-- `c_r = ∑_{d ∣ r} a_d`. -/
def divisorSum (a : ℕ → ℂ) (r : ℕ) : ℂ := ∑ d ∈ r.divisors, a d

/-- `lim_{nh → k} ∑_{r=1}^n c_r f(hr) h = I`, the limit over pairs `(n, h)` with `n → ∞`, `nh → k`. -/
def InnerLimit (c : ℕ → ℂ) (f : ℝ → ℂ) (k : ℝ) (I : ℂ) : Prop :=
  Tendsto (fun p : ℕ × ℝ => ∑ r ∈ Finset.Icc 1 p.1, c r * f (p.2 * r) * p.2)
    (comap (fun p : ℕ × ℝ => p.1) atTop ⊓ comap (fun p : ℕ × ℝ => (p.1 : ℝ) * p.2) (𝓝 k)) (𝓝 I)

/-- `lim_{k → ∞} lim_{nh → k} ∑_{r=1}^n c_r f(hr) h = L`, all inner limits with `k > 0` existing. -/
def IteratedLimit (c : ℕ → ℂ) (f : ℝ → ℂ) (L : ℂ) : Prop :=
  ∃ I : ℝ → ℂ, (∀ k > 0, InnerLimit c f k (I k)) ∧ Tendsto I atTop (𝓝 L)

/-- `f` is continuous on `[0, ∞)` and `∫_0^∞ f = C` as an improper integral. -/
def HasImproperIntegral (f : ℝ → ℂ) (C : ℂ) : Prop :=
  ContinuousOn f (Set.Ici 0) ∧ Tendsto (fun k : ℝ => ∫ x in (0 : ℝ)..k, f x) atTop (𝓝 C)

theorem main :
    (∀ (a : ℕ → ℂ) (f : ℝ → ℂ) (C : ℂ), HasImproperIntegral f C →
      Summable (fun r : ℕ => ‖a r / r‖) →
      IteratedLimit (divisorSum a) f (C * ∑' r : ℕ, a r / r)) ∧
    (∃ a : ℕ → ℂ,
      (∃ A : ℂ, Tendsto (fun n : ℕ => ∑ r ∈ Finset.Icc 1 n, a r / r) atTop (𝓝 A)) ∧
      ∀ f : ℝ → ℂ, ContinuousOn f (Set.Ici 0) → ∀ k > 0, f k ≠ 0 →
        ¬ ∃ I : ℂ, InnerLimit (divisorSum a) f k I) ∧
    (∀ (a : ℕ → ℂ) (f : ℝ → ℂ) (C : ℂ) (σ : ℝ), HasImproperIntegral f C →
      (∀ s : ℂ, σ < s.re → LSeriesSummable a s) →
      (∀ s : ℂ, σ < s.re →
        IteratedLimit (divisorSum fun r => a r * (r : ℂ) ^ (1 - s)) f (C * LSeries a s)) ∧
      (C ≠ 0 → ∀ U : Set ℂ, IsOpen U → {s : ℂ | σ < s.re} ⊆ U →
        ((∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F U ∧ ∀ s : ℂ, σ < s.re →
            IteratedLimit (divisorSum fun r => a r * (r : ℂ) ^ (1 - s)) f (F s)) ↔
          ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧ ∀ s : ℂ, σ < s.re → G s = LSeries a s))) := by
  sorry

end OMA.S_mo_239166_c2
