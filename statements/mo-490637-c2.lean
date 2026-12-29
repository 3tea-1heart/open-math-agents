-- corrects: mo-490637
import Mathlib

/-!
# A combinatorial inequality

Source: https://mathoverflow.net/questions/490637
Credit: @yhay81

The question (Bruce Levin): let n >= 7 be an integer, let m = floor(n/3), and let K take the values
k in {1, ..., m} with probabilities proportional to binom(2k-1, k). Prove that
2 E_m[binom(n-1-2K, K)] >= E_m[binom(n-2K, K)] for all n >= 7.

The former edition stated this inequality only for 7 <= n <= 150. This edition states it for every
integer n >= 7. It is the only question of the source.

Conventions: P m k is the probability P_m[K = k], and E m f is the expectation of f(K), both real.
For 1 <= k <= n/3 the natural-number subtractions 2k-1, n-1-2k and n-2k do not truncate.

In an answer, Bruce Levin reports a complete proof in his article arXiv:2607.07837.
The accompanying Lean proof was written without consulting that article. It uses a linear recurrence of
order four in n for the sums of binom(2k, k) binom(n-2k, k) over k >= 0.
-/

namespace OMA.S_mo_490637_c2

/-- The probability that K = k, for k in {1, ..., m}: proportional to binom(2k-1, k). -/
noncomputable def P (m k : ℕ) : ℝ :=
  (Nat.choose (2 * k - 1) k : ℝ) / ∑ j ∈ Finset.Icc 1 m, (Nat.choose (2 * j - 1) j : ℝ)

/-- The expectation of f(K) when K takes the value k in {1, ..., m} with probability P m k. -/
noncomputable def E (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, P m k * f k

theorem main : ∀ n : ℕ, 7 ≤ n →
    2 * E (n / 3) (fun k => (Nat.choose (n - 1 - 2 * k) k : ℝ)) ≥
      E (n / 3) (fun k => (Nat.choose (n - 2 * k) k : ℝ)) := by
  sorry

end OMA.S_mo_490637_c2
