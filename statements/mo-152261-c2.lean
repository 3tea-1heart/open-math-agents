-- corrects: mo-152261
import Mathlib

/-!
# Does the GGPY sieve lemma need a factor for the discontinuities of G?

Source: https://mathoverflow.net/questions/152261
Credit: @yhay81

The question is about Lemma 6.1 of J. Maynard, Small gaps between primes (arXiv 1311.4600v1), taken
from Lemma 4 of Goldston, Graham, Pintz and Yildirim. As printed by Maynard: for κ, A₁, A₂, L > 0 and γ with
0 ≤ γ(p)/p ≤ 1 - A₁ and -L ≤ ∑_{w ≤ p ≤ z} γ(p) log p / p - κ log(z/w) ≤ A₂ for 2 ≤ w ≤ z,
put g(p) = γ(p)/(p - γ(p)). For piecewise differentiable G on [0,1] the lemma states the formula
  ∑_{d < z} μ(d)² g(d) G(log d / log z)
    = 𝔖 (log z)^κ / Γ(κ) ∫₀¹ G(x) x^(κ-1) dx + O(𝔖 L G_max (log z)^(κ-1))
with a constant independent of G and L. The source asks whether the error term needs the total
variation or the number of discontinuities of G as a factor, or not.

`main` answers that it cannot be left out. The hypotheses can be met for every κ > 0, and for every γ
that meets them:
* for every C, even depending on γ and L, and all large z, some G violates the bound with constant C;
* if κ ≤ 1 (Maynard applies the lemma with κ = 1), then for every C there is a number n such
  that, for all large z, some G with at most n exceptional points violates the bound with constant C.
So a bounded function of the number of discontinuities is not enough as a factor either. In the proof
G is a step function with values 0 and 1 that jumps at points log d / log z; in the first part the
number of jumps grows with z. Not treated: which factor suffices, the existence of the
Riemann-Stieltjes integrals in the published proof, and the case of one discontinuity, for which the
source says that Maynard's proof is not affected.

The former edition had arbitrary real coefficients in place of μ(d)² g(d), an arbitrary number in place
of 𝔖, and only κ = 1; its test functions could differ from a constant at finitely many isolated points.
Here the sieve data are those of the lemma, and G must be continuous from the right on [0,1), so that
its values at single points cannot be changed.

Conventions. Only the values of γ at primes matter. 𝔖 is the limit of the products over p < N.
G is a function on ℝ of which only the values on [0,1] enter the formula. `J` contains all points of
[0,1] near which G is not continuously differentiable. In `gMax` the term |G'(t)| is read as 0 where G
is not differentiable.
-/

namespace OMA.S_mo_152261_c2

open Filter Topology

/-- The hypotheses of the lemma on `γ`, and `S` is the singular series. -/
structure SieveData (κ A₁ A₂ L : ℝ) (γ : ℕ → ℝ) (S : ℝ) : Prop where
  A₁_pos : 0 < A₁
  A₂_pos : 0 < A₂
  L_pos : 0 < L
  density : ∀ p : ℕ, p.Prime → 0 ≤ γ p / p ∧ γ p / p ≤ 1 - A₁
  dimension : ∀ w z : ℝ, 2 ≤ w → w ≤ z →
    -L ≤ (∑ p ∈ (Finset.Icc ⌈w⌉₊ ⌊z⌋₊).filter Nat.Prime, γ p * Real.log p / p)
        - κ * Real.log (z / w) ∧
    (∑ p ∈ (Finset.Icc ⌈w⌉₊ ⌊z⌋₊).filter Nat.Prime, γ p * Real.log p / p)
        - κ * Real.log (z / w) ≤ A₂
  series : Tendsto (fun N : ℕ => ∏ p ∈ (Finset.range N).filter Nat.Prime,
    (1 - γ p / p)⁻¹ * (1 - 1 / (p : ℝ)) ^ κ) atTop (𝓝 S)

/-- `g(d) = ∏_{p ∣ d} γ(p) / (p - γ(p))`. -/
noncomputable def g (γ : ℕ → ℝ) (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, γ p / (p - γ p)

/-- `sup_{t ∈ [0,1]} (|G(t)| + |G'(t)|)`. -/
noncomputable def gMax (G : ℝ → ℝ) : ℝ :=
  sSup ((fun t => |G t| + |deriv G t|) '' Set.Icc 0 1)

/-- `G` is piecewise continuously differentiable on `[0,1]` with exceptional points in `J`, the
supremum `gMax G` is finite, and `G` is continuous from the right on `[0,1)`. -/
def Piecewise (G : ℝ → ℝ) (J : Finset ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1, x ∉ J → ContDiffAt ℝ 1 G x) ∧
  BddAbove ((fun t => |G t| + |deriv G t|) '' Set.Icc 0 1) ∧
  ∀ x ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt G (Set.Ici x) x

/-- The left side of the formula minus its main term. -/
noncomputable def error (κ : ℝ) (γ : ℕ → ℝ) (S z : ℝ) (G : ℝ → ℝ) : ℝ :=
  (∑ d ∈ Finset.Ico 1 ⌈z⌉₊,
    (ArithmeticFunction.moebius d : ℝ) ^ 2 * g γ d * G (Real.log d / Real.log z))
  - S * Real.log z ^ κ / Real.Gamma κ * ∫ x in (0 : ℝ)..1, G x * x ^ (κ - 1)

theorem main : ∀ κ : ℝ, 0 < κ →
    (∃ A₁ A₂ L γ S, SieveData κ A₁ A₂ L γ S) ∧
    ∀ A₁ A₂ L γ S, SieveData κ A₁ A₂ L γ S →
      (∀ C : ℝ, ∃ z₀ : ℝ, ∀ z ≥ z₀, ∃ G J, Piecewise G J ∧
        C * (S * L * gMax G * Real.log z ^ (κ - 1)) < |error κ γ S z G|) ∧
      (κ ≤ 1 → ∀ C : ℝ, ∃ n : ℕ, ∃ z₀ : ℝ, ∀ z ≥ z₀, ∃ G J, Piecewise G J ∧ J.card ≤ n ∧
        C * (S * L * gMax G * Real.log z ^ (κ - 1)) < |error κ γ S z G|) := by
  sorry

end OMA.S_mo_152261_c2
