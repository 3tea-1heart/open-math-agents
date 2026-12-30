-- corrects: arxiv-2004.11704
import Mathlib

/-!
# Infinite derivative loss for wave equations with a propagation speed singular at time zero

Source: https://arxiv.org/abs/2004.11704 (Marina Ghisi and Massimo Gobbino, "Finite vs infinite
derivative loss for abstract wave equations with singular time-dependent propagation speed").
Credit: @yhay81

The equation is `u'' + c(t) A u = 0` with a speed `c` that is smooth for `t > 0` and may be singular
at `t = 0`. The abstract says that, as soon as the authors' conditions on the blow-up rates of `c'`
and `c''` fail, solutions can exhibit an infinite derivative loss, and that the existence of such
pathologies was an open problem even in the two extreme cases. The introduction asks:
* (Q1) with assumptions on `c'` only, is `|c'| ≤ K |log t| / t`, or any condition stronger than this
  one but weaker than `|c'| ≤ K / t`, enough for a finite derivative loss?
* (Q2) if not, is a bound on `c''` weaker than `|c''| ≤ K |log t|² / t²`, in addition to
  `|c'| ≤ K |log t| / t`, enough?

The paper answers both in the negative. Stated here is the existence of the pathology under the
hypotheses of its second theorem on infinite derivative loss: `A` has an unbounded sequence of
positive eigenvalues, `T > 0`, `0 < μ₁ < μ₂`, the rates `ω, ψ > 0` are nonincreasing on `(0, T]`,
`ω(t) → ∞` and `ω(t) ψ(t) / |log t| → ∞` as `t → 0⁺`, and the speed satisfies `μ₁ ≤ c ≤ μ₂`,
`|c'| ≤ ω / t` and `|c''| ≤ ω² exp(ψ) / t²`. The choice `ψ(t) = 1 / t` gives (Q1), for every
nonincreasing `ω → ∞`. The choice `ω(t) = |log t|`, `T < 1`, gives (Q2), for every nonincreasing
`ψ → ∞`.

Conventions. As in the paper, `A e_n = lam n • e_n` for orthonormal vectors `e_n` (not necessarily a
basis) and an unbounded sequence `lam n > 0`. A solution is given by its components along the `e_n`,
because for `t > 0` the pair `(u(t), u'(t))` leaves all the spaces below. Infinite derivative loss is
the paper's definition: one solution with data in `D(A^(β+1/2)) × D(A^β)` for all `β` such that
`(u(t), u'(t))` lies in no space `D(A^(β+1/2)) × D(A^β)`, for every `t ∈ (0, T]`. Here `β` runs
through all real numbers; the paper writes `β > 0` for the data and `-β < 0` for the solution.

The former edition only verified an explicit formula used in the proof of the paper.

Not treated: the positive result of the paper (finite derivative loss when
`ω(t) (1 + ψ(t)) ≤ K |log t|`, its question (Q3)), and the stronger form of the counterexamples, that
the set of such speeds is residual in the sense of Baire.
-/

namespace OMA.S_arxiv_2004_11704_c2

open Filter Topology Set

/-- `c` is an admissible propagation speed: continuous on `[0, T]`, of class `C²` for `t > 0`, with
values in `[μ₁, μ₂]`, `|c'| ≤ ω / t` and `|c''| ≤ ω² exp(ψ) / t²` on `(0, T]`. -/
def IsSpeed (T μ₁ μ₂ : ℝ) (ω ψ c : ℝ → ℝ) : Prop :=
  ContinuousOn c (Icc 0 T) ∧ ContDiffOn ℝ 2 c (Ioi 0) ∧
  (∀ t ∈ Icc 0 T, μ₁ ≤ c t ∧ c t ≤ μ₂) ∧
  (∀ t ∈ Ioc 0 T, |deriv c t| ≤ ω t / t) ∧
  (∀ t ∈ Ioc 0 T, |deriv (deriv c) t| ≤ ω t ^ 2 * Real.exp (ψ t) / t ^ 2)

/-- `u n` and `v n` are the components along `e_n` of a solution of `u'' + c(t) A u = 0` on `[0, T]`
and of its time derivative, where `A e_n = lam n • e_n`. -/
def IsSolution (T : ℝ) (c : ℝ → ℝ) (lam : ℕ → ℝ) (u v : ℕ → ℝ → ℝ) : Prop :=
  ∀ n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (u n) (v n t) (Icc 0 T) t ∧
    HasDerivWithinAt (v n) (-(lam n * c t * u n t)) (Icc 0 T) t

/-- `(x, y) ∈ D(A ^ (β + 1/2)) × D(A ^ β)` for the vectors with components `x n` and `y n`. -/
def InDomain (lam : ℕ → ℝ) (β : ℝ) (x y : ℕ → ℝ) : Prop :=
  Summable (fun n => (lam n ^ (β + 1 / 2) * x n) ^ 2) ∧
  Summable (fun n => (lam n ^ β * y n) ^ 2)

/-- Every unbounded sequence of eigenvalues and all rates as above admit a speed `c` and a solution
with an infinite derivative loss. -/
theorem main : ∀ (lam : ℕ → ℝ), (∀ n, 0 < lam n) → ¬ BddAbove (range lam) →
    ∀ (T μ₁ μ₂ : ℝ), 0 < T → 0 < μ₁ → μ₁ < μ₂ →
    ∀ (ω ψ : ℝ → ℝ), (∀ t ∈ Ioc 0 T, 0 < ω t ∧ 0 < ψ t) →
      AntitoneOn ω (Ioc 0 T) → AntitoneOn ψ (Ioc 0 T) →
      Tendsto ω (𝓝[>] 0) atTop →
      Tendsto (fun t => ω t * ψ t / |Real.log t|) (𝓝[>] 0) atTop →
    ∃ c : ℝ → ℝ, IsSpeed T μ₁ μ₂ ω ψ c ∧
      ∃ u v : ℕ → ℝ → ℝ, IsSolution T c lam u v ∧
        (∀ β : ℝ, InDomain lam β (fun n => u n 0) (fun n => v n 0)) ∧
        (∀ β : ℝ, ∀ t ∈ Ioc 0 T, ¬ InDomain lam β (fun n => u n t) (fun n => v n t)) := by
  sorry

end OMA.S_arxiv_2004_11704_c2
