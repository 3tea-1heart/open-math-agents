-- corrects: mo-215062
import Mathlib

/-!
# A generalization of coupon collector problem - `≥ 1` pick per experiment

Source: https://mathoverflow.net/questions/215062
Credit: @yhay81

`T ≥ 1` coupons numbered `1, ..., T` are mixed with `S ≥ 0` dummy coupons. At each trial `N ≥ 1`
of the `T + S` coupons are selected at random and then put back. The post asks:

1. What is the probability that after `k` trials each numbered coupon was selected at least once?
2. How many trials does one need to select each numbered coupon at least once with probability
   `1 - 1/c`, for some `c > 1`?
3. How many trials does one need to select one fixed numbered coupon at least once with probability
   `1 - 1/c`, for some `c > 1`?

It adds: `I am looking for sharp asymptotics`.

The former edition stated only the counting formula of question 1. It left out questions 2 and 3
and all asymptotics. This edition answers the three questions.

Conventions. The coupons are `Fin T ⊕ Fin S`; the numbered ones are `Sum.inl j`. A trial selects
an `N`-element set of coupons, all `C(T+S, N)` sets being equally likely, and the trials are
independent. So a probability after `k` trials is a number of sequences of `k` sets divided by the
number of all such sequences (`pAll` for all numbered coupons, `pOne` for a fixed one). In
questions 2 and 3 the number of trials needed is the least `k` for which the probability is at
least `1 - 1/c` (the post says `expected number of trials`, but it prescribes the probability of
success, so what it asks for is this threshold and not the mean of the waiting time).
Write `m = T + S` and `rate = log (m / (m - N))`; one trial misses a given coupon with
probability `(m - N) / m = exp (-rate)`.

The theorem is the conjunction of the following statements.

* Question 1, exact, for all parameters with `N ≤ m`: the probability is
  `C(m, N)^(-k) ∑_{i=0}^{T} (-1)^i C(T, i) C(m-i, N)^k`.
* Question 2, sharp asymptotics as `T → ∞`, for fixed `c`, uniformly in `S` and in `N` as long as
  `m - N → ∞` too: the least number of trials is
  `(log T - log log (c/(c-1)) + o(1)) / rate`, rounded up to an integer.
* Question 2 in the remaining range, where all but a bounded number of the coupons are drawn at each
  trial: for large `T` two trials are enough. (With `D` the `T₀` of the previous statement, the two
  statements together cover all `N` from `1` to `m`.)
* Question 2 for fixed `N` (and `c`), as `T → ∞`, uniformly in `S`: the least number of trials is
  `(m / N) (log T - log log (c/(c-1)) + o(1))`.
* Question 3, exact, for all parameters with `N < m`: the least number of trials is
  `log c / rate`, rounded up to an integer. (For `N = m` one trial is enough. As
  `N / m ≤ rate ≤ N / (m - N)`, the number `log c / rate` is between `(m / N - 1) log c` and
  `(m / N) log c`, which gives the asymptotics `(m / N) log c` when `N / m → 0`.)

The formula for question 1 is in a comment of Max Alekseyev on the post (inclusion-exclusion).
The arguments for questions 2 and 3 are our own. The one for question 2 is a Poisson limit for the
number of numbered coupons that are still missing, obtained from the formula for question 1,
with a second moment bound when that number is large in the mean.
-/

namespace OMA.S_mo_215062_c2

open Finset

/-- All sequences of `k` trials; each trial selects `N` of the `T + S` coupons. -/
def draws (T S N k : ℕ) : Finset (Fin k → Finset (Fin T ⊕ Fin S)) :=
  Fintype.piFinset fun _ => powersetCard N univ

/-- The probability that after `k` trials every numbered coupon was selected at least once. -/
noncomputable def pAll (T S N k : ℕ) : ℝ :=
  (((draws T S N k).filter fun x => ∀ j : Fin T, ∃ t, Sum.inl j ∈ x t).card : ℝ) /
    (draws T S N k).card

/-- The probability that after `k` trials the numbered coupon `j` was selected at least once. -/
noncomputable def pOne (T S N k : ℕ) (j : Fin T) : ℝ :=
  (((draws T S N k).filter fun x => ∃ t, Sum.inl j ∈ x t).card : ℝ) / (draws T S N k).card

/-- `log (m / (m - N))` with `m = T + S`, that is, minus the logarithm of the probability
`(m - N) / m` that one trial misses a given coupon. -/
noncomputable def rate (T S N : ℕ) : ℝ :=
  Real.log (((T : ℝ) + S) / ((T : ℝ) + S - N))

/-- The answers to questions 1, 2 and 3. -/
theorem main :
    -- Question 1
    (∀ T S N k : ℕ, 1 ≤ T → 1 ≤ N → N ≤ T + S →
      pAll T S N k =
        (∑ i ∈ range (T + 1), (-1 : ℝ) ^ i * (T.choose i : ℝ) * ((T - i + S).choose N : ℝ) ^ k) /
          ((T + S).choose N : ℝ) ^ k) ∧
    -- Question 2, uniformly in `S` and `N`
    (∀ c : ℝ, 1 < c → ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, ∀ T S N : ℕ,
      T₀ ≤ T → 1 ≤ N → N + T₀ ≤ T + S →
        ∃ K : ℕ, IsLeast {k : ℕ | 1 - 1 / c ≤ pAll T S N k} K ∧
          ⌈(Real.log T - Real.log (Real.log (c / (c - 1))) - ε) / rate T S N⌉₊ ≤ K ∧
          K ≤ ⌈(Real.log T - Real.log (Real.log (c / (c - 1))) + ε) / rate T S N⌉₊) ∧
    -- Question 2, when all but at most `D` coupons are drawn at each trial
    (∀ c : ℝ, 1 < c → ∀ D : ℕ, ∃ T₀ : ℕ, ∀ T S N : ℕ,
      T₀ ≤ T → N ≤ T + S → T + S ≤ N + D → 1 - 1 / c ≤ pAll T S N 2) ∧
    -- Question 2, for fixed `N`
    (∀ N : ℕ, 1 ≤ N → ∀ c : ℝ, 1 < c → ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, ∀ T S : ℕ, T₀ ≤ T →
      ∃ K : ℕ, IsLeast {k : ℕ | 1 - 1 / c ≤ pAll T S N k} K ∧
        |(K : ℝ) - ((T : ℝ) + S) / N * (Real.log T - Real.log (Real.log (c / (c - 1))))| ≤
          ε * (((T : ℝ) + S) / N)) ∧
    -- Question 3
    (∀ T S N : ℕ, 1 ≤ N → N < T + S → ∀ j : Fin T, ∀ c : ℝ, 1 < c →
      IsLeast {k : ℕ | 1 - 1 / c ≤ pOne T S N k j} ⌈Real.log c / rate T S N⌉₊) := by
  sorry

end OMA.S_mo_215062_c2
