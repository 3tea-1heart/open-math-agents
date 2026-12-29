-- corrects: mo-124923
import Mathlib

/-!
# The infinite product of the q-exponentials e_q(x q^i)

Source: https://mathoverflow.net/questions/124923
Credit: @yhay81

The source defines `[k]_q = (1 - q^k)/(1 - q)`, `[n]_q! = [n]_q ⋯ [1]_q`, `e_q(u) = ∑ u^n/[n]_q!`, and
asks for a closed form expression for `∏_{i ≥ 0} e_q(x q^i)`. This is its only question.

The former edition put `0^i` in place of `q^i` and `1` in place of `[n]_q!`, that is, it treated only
`q = 0`, where the product reduces to one geometric series.

This edition treats every complex `q` with `|q| < 1` and every complex `x` with `|(1 - q) x| < 1`; this
second condition makes the series `e_q(x q^i)` converge for all `i ≥ 0`. The source calls `x` an
indeterminate; here it is a complex number in that disc. The answer is given in two forms:

* `∏_{i ≥ 0} e_q(x q^i) = exp (∑_{n ≥ 1} ((1 - q) x)^n / (n (1 - q^n)^2))`;
* the same number is the product `∏_{m ≥ 0} (1 - (1 - q) x q^m)^{-(m+1)}`.

In a comment Gjergji Zaimi asks whether a product of MacMahon type would count as a closed form, and the
asker, Alexander Moll, answers that he hopes for something else, and that a certain value of `x` gives
the MacMahon generating function for plane partitions. The second form is of that type (take
`(1 - q) x = q`); the first form is a single series inside an exponential.

In the statement the sum over `n ≥ 1` is written with `n + 1`, `n ≥ 0`. The convergence of all series and
products is part of the claim.
-/

namespace OMA.S_mo_124923_c2

/-- The q-number `[k]_q = (1 - q^k)/(1 - q)`. -/
noncomputable def qNum (q : ℂ) (k : ℕ) : ℂ := (1 - q ^ k) / (1 - q)

/-- The q-factorial `[n]_q! = [1]_q [2]_q ⋯ [n]_q`. -/
noncomputable def qFact (q : ℂ) (n : ℕ) : ℂ := ∏ k ∈ Finset.range n, qNum q (k + 1)

/-- The q-exponential `e_q(u) = ∑ u^n/[n]_q!`. -/
noncomputable def qExp (q u : ℂ) : ℂ := ∑' n : ℕ, u ^ n / qFact q n

theorem main : ∀ q x : ℂ, ‖q‖ < 1 → ‖(1 - q) * x‖ < 1 →
    (∀ i : ℕ, Summable fun n : ℕ => (x * q ^ i) ^ n / qFact q n) ∧
    (Summable fun n : ℕ => ((1 - q) * x) ^ (n + 1) / ((n + 1 : ℂ) * (1 - q ^ (n + 1)) ^ 2)) ∧
    HasProd (fun i : ℕ => qExp q (x * q ^ i))
      (Complex.exp (∑' n : ℕ, ((1 - q) * x) ^ (n + 1) / ((n + 1 : ℂ) * (1 - q ^ (n + 1)) ^ 2))) ∧
    HasProd (fun m : ℕ => ((1 - (1 - q) * x * q ^ m) ^ (m + 1))⁻¹)
      (Complex.exp (∑' n : ℕ, ((1 - q) * x) ^ (n + 1) / ((n + 1 : ℂ) * (1 - q ^ (n + 1)) ^ 2))) := by
  sorry

end OMA.S_mo_124923_c2
