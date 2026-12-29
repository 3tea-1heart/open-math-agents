-- corrects: mo-229705
import Mathlib

/-!
# A sufficient condition for the ratios of a sequence of primes to be dense

Source: https://mathoverflow.net/questions/229705
Credit: @yhay81

The question: for a strictly increasing sequence of primes `p_1 < p_2 < ...`, is there any
sensible condition on the sequence such that the ratio set `{p_n / p_m : m, n ≥ 1}` is dense in
the positive reals?

The former edition only stated that some sequence has a ratio set that is not dense. It gave no
sufficient condition, which is what the question asks for.

This edition states a sufficient condition, for every strictly increasing sequence of primes: if
`p_(n+1) / p_n` tends to `1`, then every positive real is a limit of ratios `p_n / p_m`. The
second part says that it is not enough to ask that the quotients `p_(n+1) / p_n` be bounded: some
sequence with `p_(n+1) ≤ 4 p_n` for all `n` has a ratio set that is not dense.

The condition is not claimed to be necessary. By the prime number theorem the sequence of all
primes satisfies it; this remark is not part of the statement.

Conventions: indices start at `0` instead of `1`, and density in the positive reals is written as
`Set.Ioi 0 ⊆ closure A`, with the closure taken in `ℝ`.

A comment under the question describes sequences with `p_(n+1) ≥ 2 p_n`, whose ratios avoid the
interval `(1/2, 1)`; the second part uses such a sequence, with the upper bound from Bertrand's
postulate. Other comments suggest conditions in terms of densities relative to the set of primes;
those are not treated here.
-/

namespace OMA.S_mo_229705_c2

/-- If consecutive quotients of a strictly increasing sequence of primes tend to `1`, its ratio
set is dense in the positive reals; bounded consecutive quotients do not suffice. -/
theorem main :
    (∀ p : ℕ → ℕ, StrictMono p → (∀ n, (p n).Prime) →
      Filter.Tendsto (fun n => (p (n + 1) : ℝ) / p n) Filter.atTop (nhds 1) →
      Set.Ioi (0 : ℝ) ⊆ closure {x : ℝ | ∃ m n, x = (p n : ℝ) / p m}) ∧
    (∃ p : ℕ → ℕ, StrictMono p ∧ (∀ n, (p n).Prime) ∧ (∀ n, p (n + 1) ≤ 4 * p n) ∧
      ¬ Set.Ioi (0 : ℝ) ⊆ closure {x : ℝ | ∃ m n, x = (p n : ℝ) / p m}) := by
  sorry

end OMA.S_mo_229705_c2
