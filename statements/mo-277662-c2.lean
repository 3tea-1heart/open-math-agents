-- corrects: mo-277662
import Mathlib

/-!
# What is the entropy of binomial decay? A formula for all `N`, `T` and `p`

Source: https://mathoverflow.net/questions/277662
Credit: @yhay81

The source starts with `N` indistinguishable tokens and waits `T` turns; every turn each token has
probability `p` of disappearing. It asks for an analytic formula for the entropy `E(N, T, p)` of
this process, with particular interest in `T = ∞`. The former edition states only the case
`N = 2`, `T = ∞`, which the source already gives. This edition states an exact formula, a finite
sum, for every `N`, every finite `T` and `T = ∞`.

Conventions.
* An outcome is the record of the number of tokens lost at each turn. The turns are indexed by
  `Fin T` for finite `T` and by `ℕ` for `T = ∞`. If `n` tokens are left, then `k` of them are lost
  in the next turn with probability `C(n,k) p^k (1-p)^(n-k)`, and the probability of a record is
  the product of these numbers over all turns.
* As in the formulas of the source, `E` is the sum of `P ln P` over all outcomes, without a minus
  sign, so the Shannon entropy is `-E`. `HasSum` says that the series converges to the given value.
* `0 < p ≤ 1`, with `0 ln 0 = 0`. For `p = 0` nothing ever happens and the entropy is `0`.

With `q = 1 - p` and `c_m = ∑_{k ≤ m} (-1)^(m-k) C(m,k) ln(k!)`, the formula for `T = ∞` is
`N (ln p + (q/p) ln q) + ∑_{m=2}^{N} C(N,m) c_m (1 - p^m - q^m) / (1 - q^m)`.
For finite `T` the first term gets the factor `1 - q^T` and the term with index `m` gets the factor
`1 - q^(mT)`. For `N = 1` and `N = 2` with `T = ∞` this gives the two formulas in the source.

Not treated: whether the formula is in the literature, and approximations of `E`, which the source
would also welcome.
-/

namespace OMA.S_mo_277662_c2

/-- Probability that exactly `k` of `n` tokens disappear in one turn. -/
noncomputable def lossProb (p : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Number of tokens left just before turn `t`, if `k s` tokens are lost at each turn `s`. -/
def remaining {ι : Type} [Preorder ι] [LocallyFiniteOrderBot ι] (N : ℕ) (k : ι → ℕ) (t : ι) : ℕ :=
  N - ∑ s ∈ Finset.Iio t, k s

/-- Probability of the record `k` of losses, starting with `N` tokens; `ι` is the set of turns.
A record that loses more tokens than there are has probability `0`. -/
noncomputable def pathProb {ι : Type} [Preorder ι] [LocallyFiniteOrderBot ι]
    (N : ℕ) (p : ℝ) (k : ι → ℕ) : ℝ :=
  ∏' t : ι, lossProb p (remaining N k t) (k t)

/-- `E` is the sum of `P ln P` over all records of losses, where `ι` is the set of turns. -/
def IsEntropy (ι : Type) [Preorder ι] [LocallyFiniteOrderBot ι] (N : ℕ) (p E : ℝ) : Prop :=
  HasSum (fun k : ι → ℕ => pathProb N p k * Real.log (pathProb N p k)) E

/-- The coefficient `c_m`, the `m`-th finite difference of `ln(k!)` at `k = 0`. -/
noncomputable def coeff (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-1) ^ (m - k) * (m.choose k : ℝ) * Real.log (k.factorial : ℝ)

theorem main : ∀ (N : ℕ) (p : ℝ), 0 < p → p ≤ 1 →
    (∀ T : ℕ, IsEntropy (Fin T) N p
      (N * (1 - (1 - p) ^ T) * (Real.log p + (1 - p) / p * Real.log (1 - p)) +
        ∑ m ∈ Finset.Icc 2 N, (N.choose m : ℝ) * coeff m *
          ((1 - p ^ m - (1 - p) ^ m) * (1 - (1 - p) ^ (m * T)) / (1 - (1 - p) ^ m)))) ∧
    IsEntropy ℕ N p
      (N * (Real.log p + (1 - p) / p * Real.log (1 - p)) +
        ∑ m ∈ Finset.Icc 2 N, (N.choose m : ℝ) * coeff m *
          ((1 - p ^ m - (1 - p) ^ m) / (1 - (1 - p) ^ m))) := by
  sorry

end OMA.S_mo_277662_c2
