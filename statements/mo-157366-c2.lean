-- corrects: mo-157366
import Mathlib

/-!
# Logarithms of ratios of squarefree numbers: a polynomial bound

Source: https://mathoverflow.net/questions/157366
Credit: @petepp2

Let `N = 2^M` and let `a_1, ..., a_N` be the squarefree products of the first `M` primes, that is,
the divisors of `p_1 ⋯ p_M`. The question: is there a bound polynomial in `N` for the sum of
`1 / |log (a_m / a_n)|` over the pairs `m ≠ n`, when up to `c N` pairs may be discarded, for a
constant `c`?

What changed: the original statement bounded the full sum, without discarding any pair. A few very
close pairs could refute it without answering the question.

## Conventions

* The sum runs over ordered pairs of distinct divisors, as in the source.
* The source discards the pairs with a ratio closest to 1. These have the largest terms, so to allow
  any set `T` of at most `c N` pairs, as `main` does, is the same thing.
* The bound is written `C * N ^ C`. For `N ≥ 2` this is the same as a bound `N ^ C'`.
-/

namespace OMA.S_mo_157366_c2

/-- The product of the first `M` primes. -/
noncomputable def primorial' (M : ℕ) : ℕ := ∏ i ∈ Finset.range M, Nat.nth Nat.Prime i

/-- The ordered pairs of distinct divisors of `p_1 ⋯ p_M`. -/
noncomputable def pairs (M : ℕ) : Finset (ℕ × ℕ) := (primorial' M).divisors.offDiag

/-- After removing at most `c * 2 ^ M` pairs, the sum is bounded polynomially in `2 ^ M`. -/
theorem main : ∃ C c : ℝ, ∀ M : ℕ, 1 ≤ M →
    ∃ T : Finset (ℕ × ℕ), (T.card : ℝ) ≤ c * (2 : ℝ) ^ M ∧
      ∑ q ∈ pairs M \ T, 1 / |Real.log (q.1 : ℝ) - Real.log (q.2 : ℝ)| ≤
        C * ((2 : ℝ) ^ M) ^ C := by
  sorry

end OMA.S_mo_157366_c2
