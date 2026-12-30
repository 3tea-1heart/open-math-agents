-- corrects: mo-292309
import Mathlib

/-!
# The best function `f_k` in `tr (AB)^k ≤ tr f_k(A) + tr f_k(B)` for Hermitian `A`, `B`

Source: https://mathoverflow.net/questions/292309
Credit: @yhay81

For Hermitian square matrices `A`, `B` and a positive integer `k`, the source asks whether there is
a bound `tr (AB)^k ≤ tr f_k(A) + tr f_k(B)`, what `f_k` is, and whether certain `f_k` are known to
give tight bounds. It gives `x^2/2` for `k = 1` and `x^4/2` for `k = 2`, and finds it tempting to
conjecture `f_k(x) = x^(2k)/2`.

The former edition states only the cases `k = 1` and `k = 2`, which the source already gives.
This edition states the conjecture for every `k ≥ 1`, together with tightness in this sense:
for every size `n ≥ 1`, the function `x^(2k)/2` is the least one (pointwise) among all functions
`f : ℝ → ℝ` for which the bound holds for all Hermitian `n × n` matrices.

Conventions: the matrices are complex, and `f(A)` is Mathlib's functional calculus `cfc f A`, that
is, `f` applied to the eigenvalues of `A`; no continuity of `f` is assumed. All the traces involved
are real numbers, so the inequality is written with real parts. The size `n = 0` is excluded.

A comment by Suvrit under the question suggests obtaining `f_k` from the Lieb-Thirring inequality
and the AM-GM inequality.
-/

namespace OMA.S_mo_292309_c2

/-- The bound `tr (AB)^k ≤ tr f(A) + tr f(B)` holds for all Hermitian `n × n` matrices. -/
def IsTraceBound (n k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ A B : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian → B.IsHermitian →
    ((A * B) ^ k).trace.re ≤ (cfc f A).trace.re + (cfc f B).trace.re

theorem main : ∀ n k : ℕ, 0 < n → 0 < k →
    IsLeast {f : ℝ → ℝ | IsTraceBound n k f} (fun x => x ^ (2 * k) / 2) := by
  sorry

end OMA.S_mo_292309_c2
