-- corrects: mo-291946
import Mathlib

/-!
# The sum of the binomial coefficients C(2z, z - k n) over k ≥ 1

Source: https://mathoverflow.net/questions/291946
Credit: @yhay81

The source asks for a simpler form of `∑_{k ≥ 1} C(2z, z - k n)` for complex `z` and natural `n`, where
`C(2z, z - k n) = Γ(2z+1) / (Γ(z-kn+1) Γ(z+kn+1))`, and then for a closed form when `z` is an integer.
The former edition treats only `n = 1` with `z` a natural number.

This edition treats both questions, for every `n ≥ 1` (for `n = 0` all terms are equal). The closed form is
`(1/2) * ((1/n) * ∑_{j=0}^{n-1} (4 cos²(π j / n))^z - C(2z, z))`.
* First part: `z` is complex and `2z` is not a negative integer (there `Γ(2z+1)` has a pole). The series, as the
  limit of its partial sums, converges exactly when `Re z > 0`, or `z = 0`, or `n` is odd and `Re z > -1/2`;
  and whenever it converges, its sum is the closed form.
* Second part: `z` is a natural number (at a negative integer `z` the factor `Γ(2z+1)` has a pole).
  The terms with `k n > z` vanish, so the sum runs over `1 ≤ k ≤ z / n` (rounded down), with ordinary
  binomial coefficients.

Conventions: Mathlib puts `Γ = 0` at the poles and `x / 0 = 0`, so a term with a pole of `Γ` in its denominator
is `0`, in agreement with `1/Γ = 0` there. The powers have a nonnegative real base; `0 ^ 0 = 1`.

For integer `z` the corresponding formula for the sum over all integers `k` was given by Max Alekseyev in a
comment under the question; he added that he does not know whether it extends well to complex `z`.
-/

namespace OMA.S_mo_291946_c2

/-- The term `C(2z, z - k n)` as the source writes it, with the Gamma function. -/
noncomputable def term (n : ℕ) (z : ℂ) (k : ℕ) : ℂ :=
  Complex.Gamma (2 * z + 1) /
    (Complex.Gamma (z - k * n + 1) * Complex.Gamma (z + k * n + 1))

/-- The partial sum over `1 ≤ k ≤ N`. -/
noncomputable def partialSum (n : ℕ) (z : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 N, term n z k

/-- The closed form; the last quotient is the central coefficient `C(2z, z)`. -/
noncomputable def closedForm (n : ℕ) (z : ℂ) : ℂ :=
  ((∑ j ∈ Finset.range n, ((4 * Real.cos (Real.pi * j / n) ^ 2 : ℝ) : ℂ) ^ z) / n
    - Complex.Gamma (2 * z + 1) / Complex.Gamma (z + 1) ^ 2) / 2

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, (∀ m : ℕ, 2 * z ≠ -((m : ℂ) + 1)) →
      ((∃ s : ℂ, Filter.Tendsto (partialSum n z) Filter.atTop (nhds s)) ↔
        (0 < z.re ∨ z = 0 ∨ (Odd n ∧ -(1 / 2) < z.re))) ∧
      (∀ s : ℂ, Filter.Tendsto (partialSum n z) Filter.atTop (nhds s) → s = closedForm n z)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ z : ℕ,
      ∑ k ∈ Finset.Icc 1 (z / n), ((2 * z).choose (z - k * n) : ℝ) =
        ((∑ j ∈ Finset.range n, (2 * Real.cos (Real.pi * j / n)) ^ (2 * z)) / n
          - ((2 * z).choose z : ℝ)) / 2) := by
  sorry

end OMA.S_mo_291946_c2
