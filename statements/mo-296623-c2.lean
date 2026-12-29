-- corrects: mo-296623
import Mathlib

/-!
# What is the extreme value distribution for the Kolmogorov-Smirnov D statistic?

Source: https://mathoverflow.net/questions/296623
Credit: @yhay81

The asker runs `n` Kolmogorov-Smirnov tests, takes the maximum of the `n` D statistics, and asks for its
extreme value distribution. The asker suspects the Weibull form without being sure, and the update at the end
asks to derive a limiting cdf, that is, to identify `α` in the Weibull family
`F(x) = exp(-(-(x - μ)/σ)^α)`.

Reading: the limit is taken in the number `n` of independent tests, the sample size of each test is fixed,
and in every test the null hypothesis holds with a continuous distribution. The source speaks of comparing
experimental results with an expected distribution (one-sample test) and also of comparing `n` pairs of samples
(two-sample test); the theorem treats both.

* One-sample test with sample size `m ≥ 1`: the maximum `M n` satisfies
  `P(M n ≤ 1 + (2n)^(-1/m) x) → exp(-(-x)^m)` for `x < 0` and `→ 1` for `x ≥ 0`. So the limit has the Weibull
  form with `α = m`, the sample size, and no other `α` is possible under any normalization by location and
  scale. (For small `t ≥ 0`, a single D statistic satisfies `P(D > 1 - t) = 2 t^m`.)
* Two-sample test with sample sizes `a, b ≥ 1`: no normalization by location and scale gives a limit of the
  Weibull form, for any `α > 0`. (The largest value `D = 1` has positive probability.)

The location `μ` and scale `σ` of the source are absorbed in the normalizing sequences, so the limit is written
with `μ = 0` and `σ = 1`; the cdf is `1` to the right of `μ`.

The former edition stated the finite formula `F(x)^n`, which the asker had already posted as an answer, and
the limit without normalization for the two-sample test, which is a point mass at `1`. It did not contain the
limiting law of Weibull form that the update asks for.

Not treated: the distribution of the maximum for finite `n`, and regimes in which the sample size grows
together with `n`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace OMA.S_mo_296623_c2

/-- Empirical distribution function of the sample `x 0, ..., x (k-1)`. -/
noncomputable def ecdf {k : ℕ} (x : Fin k → ℝ) (t : ℝ) : ℝ :=
  ((Finset.univ.filter fun i => x i ≤ t).card : ℝ) / k

/-- One-sample D statistic: `sup_t |F_m(t) - F(t)|`, where `F` is the cdf of the expected distribution `ν`. -/
noncomputable def ksOne (ν : Measure ℝ) {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  ⨆ t : ℝ, |ecdf x t - cdf ν t|

/-- Two-sample D statistic: `sup_t |F_a(t) - G_b(t)|`. -/
noncomputable def ksTwo {a b : ℕ} (x : Fin a → ℝ) (y : Fin b → ℝ) : ℝ :=
  ⨆ t : ℝ, |ecdf x t - ecdf y t|

/-- Maximum of the first `n` terms of a sequence of D statistics. -/
noncomputable def maxStat {Ω : Type} (D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ⨆ j : Fin n, D j ω

/-- The Weibull form of the extreme value cdf with exponent `α`, location `0` and scale `1`. -/
noncomputable def weibullCDF (α x : ℝ) : ℝ :=
  if x < 0 then Real.exp (-((-x) ^ α)) else 1

/-- With location `u n` and scale `s n`, the cdf of `M n` converges to the Weibull form with exponent `α`. -/
def HasWeibullLimit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (M : ℕ → Ω → ℝ)
    (u s : ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ x : ℝ, Tendsto (fun n : ℕ => P.real {ω | M n ω ≤ u n + s n * x}) atTop (𝓝 (weibullCDF α x))

theorem main :
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ν : Measure ℝ) (_ : IsProbabilityMeasure ν), Continuous (cdf ν) →
    /- One-sample tests. Test `j` compares the sample `X j 0, ..., X j (m-1)` with `ν`. -/
    (∀ (m : ℕ), 0 < m → ∀ X : ℕ → Fin m → Ω → ℝ,
      (∀ j i, Measurable (X j i)) → (∀ j i, P.map (X j i) = ν) →
      iIndepFun (fun p : ℕ × Fin m => X p.1 p.2) P →
        HasWeibullLimit P (maxStat fun j ω => ksOne ν fun i => X j i ω)
          (fun _ => 1) (fun n => (2 * (n : ℝ)) ^ (-(1 / (m : ℝ)))) m ∧
        ∀ (α : ℝ) (u s : ℕ → ℝ), 0 < α → (∀ n, 0 < s n) →
          HasWeibullLimit P (maxStat fun j ω => ksOne ν fun i => X j i ω) u s α → α = m) ∧
    /- Two-sample tests. Test `j` compares `Z j (inl 0), ..., Z j (inl (a-1))`
    with `Z j (inr 0), ..., Z j (inr (b-1))`. -/
    (∀ (a b : ℕ), 0 < a → 0 < b → ∀ Z : ℕ → Fin a ⊕ Fin b → Ω → ℝ,
      (∀ j i, Measurable (Z j i)) → (∀ j i, P.map (Z j i) = ν) →
      iIndepFun (fun p : ℕ × (Fin a ⊕ Fin b) => Z p.1 p.2) P →
        ∀ (α : ℝ) (u s : ℕ → ℝ), 0 < α → (∀ n, 0 < s n) →
          ¬ HasWeibullLimit P
            (maxStat fun j ω => ksTwo (fun i => Z j (Sum.inl i) ω) (fun i => Z j (Sum.inr i) ω))
            u s α) := by
  sorry

end OMA.S_mo_296623_c2
