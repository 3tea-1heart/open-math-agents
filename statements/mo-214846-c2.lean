-- corrects: mo-214846
import Mathlib

/-!
# The asymptotics of the sum of greatest common divisors

Source: https://mathoverflow.net/questions/214846
Credit: @yhay81

The source sets `G_n = ∑_{i=1}^n ∑_{j=1}^n gcd(i,j)` and asks for the asymptotics of `G_n`, preferably
with as much of it as is known. The former edition stated only the finite identity
`G_n = ∑_{d ≤ n} φ(d) ⌊n/d⌋^2` and no asymptotics.

This edition states, for `n → ∞`,
* the leading term `G_n ~ n^2 log n / ζ(2)`, which is the answer given by Fedor Petrov in a comment;
* the expansion `G_n = (n^2/ζ(2)) (log n + 2γ - 1/2 - ζ'(2)/ζ(2)) - n^2/2 + O(n^(3/2))`,
  where `γ` is the Euler-Mascheroni constant.

The proof uses the decomposition in Ofir Gorodetsky's second comment, in which `G_n` is a summatory
function with Dirichlet series `(ζ(s-1)/ζ(s)) (2ζ(s-1) - ζ(s))`, and Dirichlet's hyperbola method.

Not treated: the best remainder known to date, which is smaller than `O(n^(3/2))` (better bounds in
Dirichlet's divisor problem improve the exponent), and the dependence of the remainder on the zeros
of `ζ` that the comments mention.

Conventions: `ζ` is Mathlib's `riemannZeta`, a function on `ℂ`, so both sides are read in `ℂ`.
-/

namespace OMA.S_mo_214846_c2

open Filter Asymptotics

/-- `G n` is the sum of `gcd(i, j)` over `1 ≤ i, j ≤ n`. -/
def G (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, Nat.gcd i j

/-- The main terms: `(n^2/ζ(2)) (log n + 2γ - 1/2 - ζ'(2)/ζ(2)) - n^2/2`. -/
noncomputable def mainTerms (n : ℕ) : ℂ :=
  (n : ℂ) ^ 2 / riemannZeta 2 *
      ((Real.log n : ℂ) + 2 * (Real.eulerMascheroniConstant : ℂ) - 1 / 2
        - deriv riemannZeta 2 / riemannZeta 2)
    - (n : ℂ) ^ 2 / 2

theorem main :
    IsEquivalent atTop (fun n : ℕ => (G n : ℂ))
      (fun n : ℕ => (n : ℂ) ^ 2 * (Real.log n : ℂ) / riemannZeta 2) ∧
    (fun n : ℕ => (G n : ℂ) - mainTerms n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  sorry

end OMA.S_mo_214846_c2
