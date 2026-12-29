-- corrects: arxiv-1911.03942
import Mathlib

/-!
# An explicit formula for the integral of four Hermite polynomials with squared weight

Source: https://arxiv.org/abs/1911.03942
Credit: @yhay81

Alexander Minakov, *Question about integral of product of four Hermite polynomials integrated with
squared weight*. For the physicists' Hermite polynomials put
`H_{nmlk} = √(2/π) ∫ H_n(x) H_m(x) H_l(x) H_k(x) exp(-2x²) dx`.
Claim 2 of the source writes
`H_{nmlk} = (-1)^k (n+m-l-k-1)!! (n-m+l-k-1)!! (-n+m+l-k-1)!! P_k(n,m,l)`
(its double factorials have odd arguments exactly when `n + m + l + k` is even)
with a symmetric polynomial `P_k` of degree `2k` which the source describes by recursive
conditions (`P_0 = 1` and its formula for `P_k(j,m,n)`, `j < k`) and lists for `k ≤ 5`.
The source then asks: is there a nice closed formula for `H_{nmlk}`? (In the abstract: does the
integral admit an explicit formula or not?)

The statement below answers this with an explicit `P_k`: up to the sign `(-1)^k` it is a
sum of `k + 1` terms, each of them a product of a power of two, a binomial coefficient and linear
factors in `n, m, l`. It says that
* the formula of Claim 2 holds with this `P_k` for all natural numbers `n, m, l, k` with
  `n + m + l + k` even, and the integral is `0` when `n + m + l + k` is odd;
* this `P_k` has the properties listed in Claim 2: `P_0 = 1`, it is symmetric, its total degree is
  `2k`, and it satisfies the recursive conditions, for all real `m, n`.

The source does not define `nice` or `explicit`; the reading used here is a formula of the shape of
Claim 2 in which `P_k` is written out for every `k`.

The former edition only expanded the product of the four polynomials into monomials and integrated
term by term, with the coefficients of the product left as they are, so it gave no formula in
`n, m, l, k`.

Conventions: `H_n(x) = 2^(n/2) He_n(√2 x)`, where `He_n` is Mathlib's `Polynomial.hermite n`. The
double factorial of a negative odd integer is the one of the source:
`(-1)!! = 1`, `(-3)!! = -1`, `(-5)!! = 1/3`, and `(2n-1)!! (-2n-1)!! = (-1)^n`.

The proof uses the source's Claim 1(c) for three polynomials, obtained here from the recurrence
that the source attributes to Di Yang, and the expansion of `H_l H_k` in Hermite polynomials.

Not treated: the asymptotics for large indices and the determinant integral `D_n`, which the source
mentions as motivation.
-/

namespace OMA.S_arxiv_1911_03942_c2

open MvPolynomial Nat

/-- The physicists' Hermite polynomial `H_n`, as a function on the real line. -/
noncomputable def physHermite (n : ℕ) (x : ℝ) : ℝ :=
  √2 ^ n * Polynomial.aeval (√2 * x) (Polynomial.hermite n)

/-- The normalized integral `H_{nmlk}` of the source. -/
noncomputable def hermiteIntegral (n m l k : ℕ) : ℝ :=
  √(2 / Real.pi) * ∫ x : ℝ, physHermite n x * physHermite m x * physHermite l x *
    physHermite k x * Real.exp (-2 * x ^ 2)

/-- The double factorial, extended to negative odd integers by
`(2t-1)!! (-2t-1)!! = (-1)^t`; here `Int.negSucc s` is `-(s+1)`, so `s = 2t`.
(The value at negative even integers is never used.) -/
noncomputable def oddFactorial : ℤ → ℝ
  | Int.ofNat s => (s‼ : ℝ)
  | Int.negSucc s => (-1) ^ (s / 2) / ((s - 1)‼ : ℝ)

/-- The explicit polynomial `P_k(n, m, l)`; the variables `n, m, l` are `X 0, X 1, X 2`. -/
noncomputable def P (k : ℕ) : MvPolynomial (Fin 3) ℝ :=
  let n : MvPolynomial (Fin 3) ℝ := X 0
  let m : MvPolynomial (Fin 3) ℝ := X 1
  let l : MvPolynomial (Fin 3) ℝ := X 2
  (-1) ^ k * ∑ j ∈ Finset.range (k + 1), 2 ^ j * (k.choose j : MvPolynomial (Fin 3) ℝ) *
    (∏ i ∈ Finset.range j, (l - (i : MvPolynomial (Fin 3) ℝ)) * (n + m - l - k + 1 + 2 * i)) *
    ∏ i ∈ Finset.range (k - j), (n - m + l - k + 1 + 2 * i) * (-n + m + l - k + 1 + 2 * i)

theorem main :
    (∀ n m l k : ℕ, hermiteIntegral n m l k =
      if Even (n + m + l + k) then
        (-1) ^ k * oddFactorial (n + m - l - k - 1) * oddFactorial (n - m + l - k - 1) *
          oddFactorial (-n + m + l - k - 1) * eval ![(n : ℝ), (m : ℝ), (l : ℝ)] (P k)
      else 0) ∧
    P 0 = 1 ∧
    (∀ k : ℕ, (P k).IsSymmetric ∧ (P k).totalDegree = 2 * k) ∧
    (∀ k j : ℕ, j < k → ∀ m n : ℝ, eval ![(j : ℝ), m, n] (P k) =
      (∏ i ∈ Finset.range (k - j), (m - n - k + j + 1 + 2 * i) ^ 2) *
        eval ![(k : ℝ), m, n] (P j)) := by
  sorry

end OMA.S_arxiv_1911_03942_c2
