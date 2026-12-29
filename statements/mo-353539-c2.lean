-- corrects: mo-353539
import Mathlib

/-!
# The Grünwald-Letnikov fractional derivative of the Riemann zeta function

Source: https://mathoverflow.net/questions/353539
Credit: @yhay81

The source wants to show that for `Re s > 1` the fractional derivative of order `α` of `ζ` is
`∑_{k ≥ 2} e^{iπα} log^α(k) / k^s`. It applies the difference quotient
`(1/h^α) ∑_{m ≥ 0} (-1)^m binom(α, m) f(s - m h)` to the partial sums `ζ_N`, lets `h → 0⁺`, and
sums the inner series by the generalized binomial theorem, although `k^h ≥ 1`. It asks: is there a
rigorous way to justify this?

The answer stated here, for real `α > 0`:
* if the step `h` tends to `0` from the left instead, then yes, for `Re s > 1`: the series over `m`
  converge, the quotient for `ζ` tends to the claimed series, the quotient for each `ζ_N` tends to
  the partial sum of the claimed series, and these partial sums tend to it as `N → ∞`;
* with `h > 0`, as written in the source, no: if `α` is not a natural number and `N ≥ 2`, the
  series over `m` for `ζ_N` diverges for every `h > 0`, so the limit `h → 0⁺` is not defined.

Conventions: an infinite sum over `m` is the limit of its partial sums. The factor `1/h^α` is
`(1/h)^α` with the principal power, so it is the usual positive number for `h > 0`, and for
`h < 0` it is `e^{iπα} / |h|^α`, which agrees with the reading `(-1)^α = e^{iπα}` in the source
(one over the principal power `h^α` would give the factor `e^{-iπα}` instead).
The source does not state the range of `α`. We take `α > 0`, because the claimed formula has no
term for `k = 1`; for `α = 0` it would give `ζ(s) - 1`.

The former edition states the binomial theorem for natural exponents, without a fractional
derivative or the zeta function.
-/

namespace OMA.S_mo_353539_c2

open Filter Topology

/-- The partial sum over `m < M` of `∑ (-1)^m binom(α, m) f(s - m h)`. -/
noncomputable def glPartial (α : ℝ) (f : ℂ → ℂ) (s : ℂ) (h : ℝ) (M : ℕ) : ℂ :=
  ∑ m ∈ Finset.range M, (-1 : ℂ) ^ m * ((Ring.choose α m : ℝ) : ℂ) * f (s - (m : ℂ) * (h : ℂ))

/-- `L` is the Grünwald-Letnikov derivative of order `α` of `f` at `s`, the step `h` tending to
`0` along the filter `l`: for `h` near the limit the series over `m` converges, to `F h` say, and
`(1/h)^α * F h` tends to `L`. -/
def HasGLDeriv (l : Filter ℝ) (α : ℝ) (f : ℂ → ℂ) (s L : ℂ) : Prop :=
  ∃ F : ℝ → ℂ, (∀ᶠ h in l, Tendsto (glPartial α f s h) atTop (𝓝 (F h))) ∧
    Tendsto (fun h : ℝ => (((1 / h : ℝ) : ℂ) ^ (α : ℂ)) * F h) l (𝓝 L)

/-- The partial sum `ζ_N(s) = ∑_{k=1}^N 1 / k^s`. -/
noncomputable def zetaPartial (N : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s

/-- The `k`-th term `e^{iπα} log^α(k) / k^s` of the claimed formula. -/
noncomputable def claimedTerm (α : ℝ) (s : ℂ) (k : ℕ) : ℂ :=
  Complex.exp (Complex.I * Real.pi * α) * ((Real.log k ^ α : ℝ) : ℂ) / (k : ℂ) ^ s

theorem main : ∀ (α : ℝ), 0 < α →
    (∀ s : ℂ, 1 < s.re →
      Summable (fun k : ℕ => claimedTerm α s (k + 2)) ∧
      HasGLDeriv (𝓝[<] 0) α riemannZeta s (∑' k : ℕ, claimedTerm α s (k + 2)) ∧
      (∀ N : ℕ, HasGLDeriv (𝓝[<] 0) α (zetaPartial N) s
        (∑ k ∈ Finset.Icc 2 N, claimedTerm α s k)) ∧
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 2 N, claimedTerm α s k) atTop
        (𝓝 (∑' k : ℕ, claimedTerm α s (k + 2)))) ∧
    ((∀ n : ℕ, α ≠ n) → ∀ (s : ℂ) (N : ℕ), 2 ≤ N → ∀ h : ℝ, 0 < h →
      ¬ ∃ S : ℂ, Tendsto (glPartial α (zetaPartial N) s h) atTop (𝓝 S)) := by
  sorry

end OMA.S_mo_353539_c2
