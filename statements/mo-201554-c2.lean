-- corrects: mo-201554
import Mathlib

/-!
# A polynomial identity with three factorials and three binomials

Source: https://mathoverflow.net/questions/201554
Credit: @yhay81

The source puts `Z_n = ∑_{k=0}^n (n)_k x^(n-k)`, with `(n)_k` the falling factorial, defines `D_n` as a
combination of `Z_{n-1} Z_{n-2}`, `Z_n Z_{n-2}` and `Z_n Z_{n-1}`, and conjectures
`D_n = ∑_{0 ≤ i ≤ j ≤ n-2} (n-j)! (n-j-1)! (j-i)! C(n-2,j) C(j,i) C(2n+1-i-j,j-i) x^(i+j)`.
It reports a computer check for `n ≤ 40` and asks for help with a proof. `main` is this conjecture for
every `n ≥ 2`, as an identity in `ℤ[X]`.

The former edition states the identity only for `2 ≤ n ≤ 6`.

One coefficient differs from the printed text, as in the former edition. The source prints
`D_n = x^2 Z_{n-1} Z_{n-2} - 2 n x Z_n Z_{n-2} + Z_n Z_{n-1}`. With that middle coefficient `2 n` the
identity already fails for `n = 2`, where the right side is `2`. With the middle coefficient `2` one gets
`D_2 = 2` and `D_3 = 2 (6 + 6 x + x^2)`, which are the values that Alexey Ustinov lists in a comment under
the question. So `2 n` is read as a misprint for `2`.

Conventions: the source gives no range for `n`; `n ≥ 2` is assumed because `Z_{n-2}` occurs. In this
range no subtraction of natural numbers below is truncated.
-/

open Polynomial

namespace OMA.S_mo_201554_c2

/-- `Z_n = ∑_{k=0}^n (n)_k x^(n-k)`, where `(n)_k = n (n-1) ⋯ (n-k+1)`. -/
noncomputable def Z (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), (n.descFactorial k : ℤ[X]) * X ^ (n - k)

/-- `D_n = x^2 Z_{n-1} Z_{n-2} - 2 x Z_n Z_{n-2} + Z_n Z_{n-1}`, used for `n ≥ 2`. -/
noncomputable def D (n : ℕ) : ℤ[X] :=
  X ^ 2 * Z (n - 1) * Z (n - 2) - 2 * X * Z n * Z (n - 2) + Z n * Z (n - 1)

/-- The identity (1) of the source for all `n ≥ 2`; the double sum runs over `0 ≤ i ≤ j ≤ n - 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    D n = ∑ j ∈ Finset.range (n - 1), ∑ i ∈ Finset.range (j + 1),
      ((n - j).factorial * (n - j - 1).factorial * (j - i).factorial *
        (n - 2).choose j * j.choose i * (2 * n + 1 - i - j).choose (j - i) : ℕ) *
          (X : ℤ[X]) ^ (i + j) := by
  sorry

end OMA.S_mo_201554_c2
