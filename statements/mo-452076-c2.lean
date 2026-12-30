-- corrects: mo-452076
import Mathlib

/-!
# Is this irregular curve asymptotic to log(2)(log(x) - log(2))^2 - log(2)/2?

Source: https://mathoverflow.net/questions/452076
Credit: @yhay81

With `a(n) = sum_{d | n} d mu(d)`, equation (1) of the source, the question is whether the partial
sums of the signed row sums (8) have the asymptotic (9):

  `sum_{n=1}^{x} sum_{k=1}^{n} (-1)^(n k) a(gcd(n,k)) / k ~ log(2) (log(x) - log(2))^2 - log(2)/2`.

`main` states (9) as asked. In a comment the asker, Mats Granvik, confirms that `f ~ g` means
`f(x)/g(x) -> 1` as `x -> infinity`; this is the form used here, with `x` running through the
natural numbers.

The former edition states equation (4) of the source, an identity for the unsigned sums that the
source states before the question, and not the question.

The source continues with `Or is it something else?`. This edition treats only the yes-or-no
question about (9); it does not say which asymptotic, if any, holds instead, and it does not treat
the formula `~ c*log(x)^2` with an unspecified constant `c` that the source displays further below.

The companion proof refutes `main`.
-/

namespace OMA.S_mo_452076_c2

/-- `a(n) = sum_{d | n} d mu(d)`, equation (1) of the source. -/
def a (n : ℕ) : ℤ := ∑ d ∈ n.divisors, (d : ℤ) * ArithmeticFunction.moebius d

/-- The signed row sum, equation (8) of the source. -/
noncomputable def rowSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (n * k) * (a (Nat.gcd n k) : ℝ) / (k : ℝ)

/-- The asymptotic (9) of the source: the quotient of the two sides tends to `1`. -/
theorem main :
    Filter.Tendsto
      (fun x : ℕ => (∑ n ∈ Finset.Icc 1 x, rowSum n) /
        (Real.log 2 * (Real.log x - Real.log 2) ^ 2 - Real.log 2 / 2))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_452076_c2
