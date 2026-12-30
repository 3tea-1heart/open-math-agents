-- corrects: mo-154666
import Mathlib

/-!
# Berry-Esseen bound for triangular arrays with i.i.d. rows

Source: https://mathoverflow.net/questions/154666
Credit: @yhay81

The source takes a triangular array of independent random variables `X_{n1}, ..., X_{nn}` whose rows are
identically distributed, with mean `μ_n`, variance `σ_n ^ 2` and third absolute central moment `ρ_n`, all finite.
With `F_n(x) = P((S_n - n μ_n) / (√n σ_n) ≤ x)` for the row sum `S_n`, it asks whether a bound
`|F_n(x) - Φ(x)| ≤ C ρ_n / (σ_n ^ 3 √n)` exists. The theorem states this bound, with one constant `C` that serves
all arrays, all `n ≥ 1` and all real `x`; `Φ` is the distribution function of the standard normal law.

Conventions: `X n i` with `i : Fin n` is row `n`; only independence inside each row is assumed. `MemLp (X n i) 3 P`
says that the third absolute moment is finite. `0 < σ n` is assumed because the source divides by `σ_n`.

The source would also accept a rate `O(1 / n ^ a)` with `0 < a ≤ 1 / 2` under further moment conditions. That weaker
variant is not stated separately. The bound itself does not say that its right side tends to `0`; this depends on
`ρ_n / σ_n ^ 3`.

The former edition was about one array of Bernoulli variables with success probability `1 / (n + 2) ^ 2` and said
that its distribution functions at `0` do not tend to `1 / 2`; it contained no rate of convergence.

In a comment to the question Bill Johnson points to the Berry-Esseen theorem in Durrett's book
`Probability: Theory and Examples`, Theorem 4.9, for this case.
-/

namespace OMA.S_mo_154666_c2

open MeasureTheory ProbabilityTheory

theorem main : ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : (n : ℕ) → Fin n → Ω → ℝ) (μ σ ρ : ℕ → ℝ),
      (∀ n, iIndepFun (X n) P) →
      (∀ n i j, IdentDistrib (X n i) (X n j) P P) →
      (∀ n i, MemLp (X n i) 3 P) →
      (∀ n i, ∫ ω, X n i ω ∂P = μ n) →
      (∀ n i, ∫ ω, (X n i ω - μ n) ^ 2 ∂P = σ n ^ 2) →
      (∀ n i, ∫ ω, |X n i ω - μ n| ^ 3 ∂P = ρ n) →
      (∀ n, 0 < σ n) →
      ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
        |P.real {ω | ((∑ i, X n i ω) - n * μ n) / (√n * σ n) ≤ x} - cdf (gaussianReal 0 1) x|
          ≤ C * ρ n / (σ n ^ 3 * √n) := by
  sorry

end OMA.S_mo_154666_c2
