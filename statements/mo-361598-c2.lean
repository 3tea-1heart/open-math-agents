-- corrects: mo-361598
import Mathlib

/-!
# A recursion which defines polynomials with integer coefficients?

Source: https://mathoverflow.net/questions/361598 (asked by Johann Cigler)
Credit: @yhay81

With `[n] = 1 + q + ... + q^(n-1)` and `u(n) = ∏_{j=1}^n gcd([j],[n])` the source defines `r(1) = 1` and
`r(n) = ∑_{d ∣ n, d > 1} (-1)^d u(n) / (d u(n/d)^d) r(n/d)^d + (1-q)^(n-1) u(n) / (n [n])`,
reports that computations suggest that `r(n)` is a polynomial in `q` with integer coefficients, and asks
how to prove this for all `n`.
The theorem states this for every `n ≥ 1`.

The former edition only stated the values of the formula for `r(p)` at `p = 3` and `p = 5`; the
recursion and the general claim did not occur in it.

Conventions: `q` is an indeterminate, the variable `X` of `ℚ[X]`. The gcd is the polynomial gcd (as the
asker confirms in a comment), normalised to be monic. The recursion is carried out in the field `ℚ(q)`
of rational functions, so that all divisions are the usual ones. The value `r 0` has no meaning in the
source and is excluded.

Proof idea: with `a_n = r(n)/u(n)` the recursion says that the formal product `∏ (1 + a_n x^n)` equals
`∑ x^n / ([1][2]...[n])`; hence `a_n` has a monic integral denominator, while the recursion itself shows
that `r(n)` lies in `ℚ[q]`.
-/

namespace OMA.S_mo_361598_c2

open Polynomial

/-- `[n] = 1 + q + ... + q^(n-1)`. -/
noncomputable def br (n : ℕ) : ℚ[X] := ∑ i ∈ Finset.range n, X ^ i

open Classical in
/-- The monic greatest common divisor of two polynomials over `ℚ` (not both zero). -/
noncomputable def polyGcd (f g : ℚ[X]) : ℚ[X] := normalize (EuclideanDomain.gcd f g)

/-- `u(n) = ∏_{j=1}^n gcd([j],[n])`. -/
noncomputable def u (n : ℕ) : ℚ[X] := ∏ j ∈ Finset.Icc 1 n, polyGcd (br j) (br n)

/-- The recursion of the source, in the field `ℚ(q)`; `d` runs over the divisors of `n` with `d > 1`. -/
noncomputable def r (n : ℕ) : RatFunc ℚ :=
  if n = 1 then 1 else
    ∑ d ∈ {d ∈ n.divisors | 1 < d}.attach,
      (-1) ^ d.1 * ((u n : RatFunc ℚ) / ((d.1 : RatFunc ℚ) * (u (n / d.1) : RatFunc ℚ) ^ d.1))
        * r (n / d.1) ^ d.1
    + (1 - RatFunc.X) ^ (n - 1) * (u n : RatFunc ℚ) / ((n : RatFunc ℚ) * (br n : RatFunc ℚ))
termination_by n
decreasing_by
  have h := d.2
  simp only [Finset.mem_filter, Nat.mem_divisors] at h
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h.1.2) h.2

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ P : ℤ[X], r n = ((P.map (Int.castRingHom ℚ) : ℚ[X]) : RatFunc ℚ) := by
  sorry

end OMA.S_mo_361598_c2
