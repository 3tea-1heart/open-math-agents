-- corrects: mo-351287
import Mathlib

/-!
# Upper density of the integers whose Fibonacci entry point exceeds n/4

Source: https://mathoverflow.net/questions/351287
Credit: @yhay81

For `n ≥ 1` let `z(n) = min {k > 0 : n ∣ F_k}` be the Fibonacci entry point of `n`. The source asks
whether the set `A = {n ≥ 1 : z(n) > n/4}` has positive upper density, that is, whether
`limsup_{x → ∞} |A ∩ [1,x]| / x > 0`. The asker believes that it does. The theorem below states exactly
this belief, so that a proof answers the question yes and a refutation answers it no.

The former edition stated two finite checks of facts recalled in the source (`z(n) ≤ 2n` for `n ≤ 150`,
and equality for `n = 6 * 5^j` with `j ≤ 3`) and not the density question.

Conventions: `z` is the infimum of a set of natural numbers, which is the minimum because the set is
nonempty for every `n ≥ 1`; `n/4` is the real quotient; `x` runs over the natural numbers.

The answer by Sungjin Kim on the source page says that the answer is no and that `A` has density zero,
with an argument outlined by Simon Rubinstein-Salzedo and one step completed by Sungjin Kim.
-/

namespace OMA.S_mo_351287_c2

/-- The Fibonacci entry point: the least `k > 0` such that `n` divides the `k`-th Fibonacci number. -/
noncomputable def z (n : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ n ∣ Nat.fib k}

/-- The set of the source: all `n ≥ 1` with `z(n) > n/4`. -/
def A : Set ℕ := {n : ℕ | 1 ≤ n ∧ (z n : ℝ) > (n : ℝ) / 4}

theorem main : 0 < Filter.limsup
    (fun x : ℕ => ((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ)) Filter.atTop := by
  sorry

end OMA.S_mo_351287_c2
