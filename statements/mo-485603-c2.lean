-- corrects: mo-485603
import Mathlib

/-!
# Harmonic functions of polynomial growth on `ℝⁿ`

Source: https://mathoverflow.net/questions/485603
Credit: @yhay81

The source recalls Liouville's theorem (a bounded harmonic function on `ℝⁿ` is constant), then takes `p > 0`
and a harmonic `f` with `|f x| ≤ (1 + |x|) ^ p`, and asks for the strongest conclusion on `f`. The asker
expects a threshold, depending on `p` and `n`, below which `f` must be constant.

Stated here, for every `n ≥ 1` and every real `p > 0`:
1. every such `f` is a polynomial function of degree at most `p`;
2. conversely, every harmonic polynomial of degree at most `p` satisfies the growth bound after
   multiplication by some positive constant, so 1 is the strongest conclusion up to constant factors;
3. every such `f` is constant if and only if `p < 1`, so the threshold is `1` for every `n`.

The former edition stated Liouville's theorem for bounded entire functions on `ℂ`, without the growth
condition. The answer in 1 is given in the comments by Christian Remling and Alexandre Eremenko, and Conrad
remarks there that linear functions make the threshold independent of `n`.

Conventions: `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with the Euclidean norm; harmonic is Mathlib's
`InnerProductSpace.HarmonicOnNhd` on the whole space (twice continuously differentiable with zero Laplacian);
the power is the real power. The space `ℝ⁰` is left out because every function on it is constant.
-/

namespace OMA.S_mo_485603_c2

open InnerProductSpace

/-- `f` is harmonic on all of `ℝⁿ` and `|f x| ≤ (1 + |x|) ^ p` for all `x`. -/
def HarmonicWithGrowth (n : ℕ) (p : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  HarmonicOnNhd f Set.univ ∧ ∀ x, |f x| ≤ (1 + ‖x‖) ^ p

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ p : ℝ, 0 < p →
    (∀ f : EuclideanSpace ℝ (Fin n) → ℝ, HarmonicWithGrowth n p f →
      ∃ P : MvPolynomial (Fin n) ℝ, (P.totalDegree : ℝ) ≤ p ∧
        ∀ x, f x = MvPolynomial.eval (fun i => x i) P) ∧
    (∀ P : MvPolynomial (Fin n) ℝ, (P.totalDegree : ℝ) ≤ p →
      HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin n) => MvPolynomial.eval (fun i => x i) P) Set.univ →
      ∃ c : ℝ, 0 < c ∧ HarmonicWithGrowth n p (fun x => c * MvPolynomial.eval (fun i => x i) P)) ∧
    ((∀ f : EuclideanSpace ℝ (Fin n) → ℝ, HarmonicWithGrowth n p f → ∃ a : ℝ, ∀ x, f x = a) ↔
      p < 1) := by
  sorry

end OMA.S_mo_485603_c2
