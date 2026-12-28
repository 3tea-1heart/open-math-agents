-- corrects: mse-1482881
import Mathlib

/-!
# Limit superior, limit inferior and a series for the sum of the non-divisors of n

Source: https://math.stackexchange.com/questions/1482881
Credit: @yhay81

Let delta(n) be the sum of the integers k with 1 <= k <= n that do not divide n, so that
delta(n) = n(n+1)/2 - sigma(n). The source poses two questions.

First question. (a) Compute or bound, unconditionally, the lim sup and the lim inf of
delta(n) / (n log log n). (b) The same for the scaling n^alpha (log log n)^beta.
Second question. For C = sum over n >= 5041 of 1 / (delta(n) + e^gamma n log log n), the source
derives C < 2 * (sum over n >= 5041 of 1/(n(n+1))) from the Riemann hypothesis (through Robin's
criterion). (a) Give the best unconditional behaviour of this series. (b, optional) Approximate C.

The theorem below states, without any hypothesis:
* first question (a): both limits are +infinity;
* first question (b): for all real constants alpha and beta, both limits are +infinity if
  alpha < 2, or alpha = 2 and beta < 0; both are 1/2 if alpha = 2 and beta = 0; both are 0
  in all other cases;
* second question (a): the series converges, and the upper bound which the source derives from the
  Riemann hypothesis holds unconditionally;
* second question (b): 0.0003963 < C. The upper bound just mentioned equals 2/5041 = 0.00039674...,
  so C is located within 5e-7 and its decimal expansion begins 0.000396.

The former edition stated only the first question (a) and the convergence of the series. It left out
the first question (b), the bound for C and the approximation of C.

Not treated: the optional part (c) of the first question (statements on the limits under the Riemann
hypothesis), and exponents alpha, beta that vary with n.

Conventions: the limits are taken in the extended real numbers; powers are real powers. The finitely
many n for which log log n is undefined or not positive do not influence the limits.
-/

open Filter

namespace OMA.S_mse_1482881_c2

/-- The sum of the integers `k` with `1 ≤ k ≤ n` that do not divide `n`. -/
def delta (n : ℕ) : ℕ := ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k ∣ n), k

/-- The common value of the lim sup and the lim inf of `delta n / (n ^ α * (log log n) ^ β)`. -/
noncomputable def limitValue (α β : ℝ) : EReal :=
  if α < 2 ∨ (α = 2 ∧ β < 0) then ⊤
  else if α = 2 ∧ β = 0 then ((1 / 2 : ℝ) : EReal)
  else 0

/-- The term `1 / (delta n + e ^ γ * n * log log n)` of the series. -/
noncomputable def term (n : ℕ) : ℝ :=
  1 / ((delta n : ℝ) +
    Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)))

/-- The constant `C`, the sum of `term n` over all `n ≥ 5041`. -/
noncomputable def C : ℝ := ∑' i : ℕ, term (i + 5041)

theorem main :
    (limsup (fun n : ℕ =>
        (((delta n : ℝ) / ((n : ℝ) * Real.log (Real.log (n : ℝ))) : ℝ) : EReal)) atTop = ⊤ ∧
      liminf (fun n : ℕ =>
        (((delta n : ℝ) / ((n : ℝ) * Real.log (Real.log (n : ℝ))) : ℝ) : EReal)) atTop = ⊤) ∧
    (∀ α β : ℝ,
      limsup (fun n : ℕ =>
        (((delta n : ℝ) / ((n : ℝ) ^ α * Real.log (Real.log (n : ℝ)) ^ β) : ℝ) : EReal)) atTop
          = limitValue α β ∧
      liminf (fun n : ℕ =>
        (((delta n : ℝ) / ((n : ℝ) ^ α * Real.log (Real.log (n : ℝ)) ^ β) : ℝ) : EReal)) atTop
          = limitValue α β) ∧
    Summable (fun i : ℕ => term (i + 5041)) ∧
    C < 2 * ∑' i : ℕ, 1 / (((i + 5041 : ℕ) : ℝ) * (((i + 5041 : ℕ) : ℝ) + 1)) ∧
    0.0003963 < C := by
  sorry

end OMA.S_mse_1482881_c2
