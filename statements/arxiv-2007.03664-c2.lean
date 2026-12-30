-- corrects: arxiv-2007.03664
import Mathlib

/-!
# Parity of coefficients of classical mock theta functions (Wang, Conjecture 1.2)

Source: https://arxiv.org/abs/2007.03664
Credit: Sudharsan Rajendiran

L. Wang, Parity of coefficients of mock theta functions (arXiv:2007.03664). A power series `g` with
integer coefficients `c(g; n)` is of parity type `(a, 1 - a)` if `c(g; n)` is even with probability
`a` for `n ≥ 0`, i.e. `#{0 ≤ n ≤ N : c(g; n) even} / (N + 1) → a`. Conjecture 1.2 of the paper states
that 19 classical mock theta functions are of parity type `(1/2, 1/2)` and that the 4 functions
`f₀(q)`, `f₁(q)` (fifth order), `2μ(q)` and `λ(q)` (sixth order) are of parity type `(3/4, 1/4)`.

Correction (second reading): the previous version stated only the part about `f₀` and `f₁`,
2 of the 23 functions; the question asks for the parity type of each of the 23 functions. This
version states the whole Conjecture 1.2. The definitions of `mockCoeff`, `f0`, `f1` and
`ParityType` are unchanged; the 21 other functions are added with the definitions of the paper:
order 2 (3.3), order 3 (§4), order 5 (§5), order 6 (§6, with Ramanujan's `μ(q)` corrected as in
the paper), order 7 (§7), order 8 (§8), order 10 (§9). Here `(a; q^d)_n = ∏_{j<n} (1 - a q^{dj})`.
* `(1/2, 1/2)`: `μ⁽²⁾, f⁽³⁾, φ⁽³⁾, χ⁽³⁾, φ₀⁽⁵⁾, φ₁⁽⁵⁾, χ₀⁽⁵⁾, χ₁⁽⁵⁾, φ⁽⁶⁾, ψ⁽⁶⁾, γ⁽⁶⁾, F₀⁽⁷⁾, F₁⁽⁷⁾,
  F₂⁽⁷⁾, S₀⁽⁸⁾, S₁⁽⁸⁾, U₀⁽⁸⁾, X⁽¹⁰⁾, χ⁽¹⁰⁾`;
* `(3/4, 1/4)`: `f₀⁽⁵⁾, f₁⁽⁵⁾, 2μ⁽⁶⁾, λ⁽⁶⁾`, where `μ⁽⁶⁾(q) = 1/2 + (1/2) ∑ (-1)^n q^{n+1} (1 + q^n)
  (q; q²)_n / (-q; q)_{n+1}` and `λ⁽⁶⁾(q) = ∑ (-1)^n q^n (q; q²)_n / (-q; q)_n`. (The previous header
  said that these two are not given by formally convergent series; with the paper's definitions
  they are: the `n`-th summand has order at least `n`.)
`f⁽³⁾` has `c(f⁽³⁾; n) ≡ p(n) (mod 4)` (Theorem 4.1), so the statement contains the open parity
problem for the partition function. In every series below the `n`-th summand has order at least
`n`, so truncating at `n ≤ N` gives the exact coefficient of `q^N`. Sums that start at `n = 1`
(`F₁⁽⁷⁾`, `χ⁽¹⁰⁾`) have a zero summand at `n = 0`.

Conventions: the series are taken in `PowerSeries ℚ`; the coefficient of `q^N` only involves the
summands with index at most `N`, so we truncate the sum there. Evenness of a rational coefficient
`c` means `c = 2 m` for an integer `m` (all coefficients are integers).
-/

namespace OMA.S_arxiv_2007_03664_c2

open PowerSeries

/-- The `N`-th coefficient of `∑_k q^{e k} / (-q; q)_k`, truncated to `k ≤ N` (exact when `e k ≥ k`). -/
noncomputable def mockCoeff (e : ℕ → ℕ) (N : ℕ) : ℚ :=
  coeff N (∑ k ∈ Finset.range (N + 1),
    (X : PowerSeries ℚ) ^ e k * (∏ j ∈ Finset.Icc 1 k, (1 + (X : PowerSeries ℚ) ^ j))⁻¹)

/-- Coefficients of the fifth-order mock theta function `f₀(q) = ∑ q^{n²} / (-q; q)_n`. -/
noncomputable def f0 (N : ℕ) : ℚ := mockCoeff (fun k => k ^ 2) N

/-- Coefficients of the fifth-order mock theta function `f₁(q) = ∑ q^{n² + n} / (-q; q)_n`. -/
noncomputable def f1 (N : ℕ) : ℚ := mockCoeff (fun k => k ^ 2 + k) N

open Classical in
/-- `c` has parity type `(a, 1 - a)`: the proportion of `0 ≤ n ≤ N` with `c n` even tends to `a`. -/
def ParityType (c : ℕ → ℚ) (a : ℝ) : Prop :=
  Filter.Tendsto
    (fun N : ℕ => ((((Finset.range (N + 1)).filter (fun n => ∃ m : ℤ, c n = 2 * m)).card : ℝ) /
      ((N : ℝ) + 1)))
    Filter.atTop (nhds a)

/-- `(a; q^d)_n = ∏_{j<n} (1 - a q^{dj})`. -/
noncomputable def poch (a : PowerSeries ℚ) (d n : ℕ) : PowerSeries ℚ :=
  ∏ j ∈ Finset.range n, (1 - a * (X : PowerSeries ℚ) ^ (d * j))

/-- The `N`-th coefficient of `∑_n t n`, truncated to `n ≤ N` (exact when `t n` has order `≥ n`). -/
noncomputable def seriesCoeff (t : ℕ → PowerSeries ℚ) (N : ℕ) : ℚ :=
  coeff N (∑ k ∈ Finset.range (N + 1), t k)

noncomputable abbrev 𝕢 : PowerSeries ℚ := X

/-- `μ⁽²⁾(q) = ∑ (-1)^n (q; q²)_n q^{n²} / (-q²; q²)_n²`. -/
noncomputable def mu2 : ℕ → ℚ :=
  seriesCoeff fun n => (-1) ^ n * poch 𝕢 2 n * 𝕢 ^ (n ^ 2) * (poch (-𝕢 ^ 2) 2 n ^ 2)⁻¹
/-- `f⁽³⁾(q) = ∑ q^{n²} / (-q; q)_n²`. -/
noncomputable def f3 : ℕ → ℚ := seriesCoeff fun n => 𝕢 ^ (n ^ 2) * (poch (-𝕢) 1 n ^ 2)⁻¹
/-- `φ⁽³⁾(q) = ∑ q^{n²} / (-q²; q²)_n`. -/
noncomputable def phi3 : ℕ → ℚ := seriesCoeff fun n => 𝕢 ^ (n ^ 2) * (poch (-𝕢 ^ 2) 2 n)⁻¹
/-- `χ⁽³⁾(q) = ∑ q^{n²} (-q; q)_n / (-q³; q³)_n`. -/
noncomputable def chi3 : ℕ → ℚ :=
  seriesCoeff fun n => 𝕢 ^ (n ^ 2) * poch (-𝕢) 1 n * (poch (-𝕢 ^ 3) 3 n)⁻¹
/-- `φ₀⁽⁵⁾(q) = ∑ q^{n²} (-q; q²)_n`. -/
noncomputable def phi0 : ℕ → ℚ := seriesCoeff fun n => 𝕢 ^ (n ^ 2) * poch (-𝕢) 2 n
/-- `φ₁⁽⁵⁾(q) = ∑ q^{(n+1)²} (-q; q²)_n`. -/
noncomputable def phi1 : ℕ → ℚ := seriesCoeff fun n => 𝕢 ^ ((n + 1) ^ 2) * poch (-𝕢) 2 n
/-- `χ₀⁽⁵⁾(q) = ∑ q^n / (q^{n+1}; q)_n`. -/
noncomputable def chi0 : ℕ → ℚ := seriesCoeff fun n => 𝕢 ^ n * (poch (𝕢 ^ (n + 1)) 1 n)⁻¹
/-- `χ₁⁽⁵⁾(q) = ∑ q^n / (q^{n+1}; q)_{n+1}`. -/
noncomputable def chi1 : ℕ → ℚ :=
  seriesCoeff fun n => 𝕢 ^ n * (poch (𝕢 ^ (n + 1)) 1 (n + 1))⁻¹
/-- `φ⁽⁶⁾(q) = ∑ (-1)^n (q; q²)_n q^{n²} / (-q; q)_{2n}`. -/
noncomputable def phi6 : ℕ → ℚ :=
  seriesCoeff fun n => (-1) ^ n * poch 𝕢 2 n * 𝕢 ^ (n ^ 2) * (poch (-𝕢) 1 (2 * n))⁻¹
/-- `ψ⁽⁶⁾(q) = ∑ (-1)^n q^{(n+1)²} (q; q²)_n / (-q; q)_{2n+1}`. -/
noncomputable def psi6 : ℕ → ℚ :=
  seriesCoeff fun n => (-1) ^ n * 𝕢 ^ ((n + 1) ^ 2) * poch 𝕢 2 n * (poch (-𝕢) 1 (2 * n + 1))⁻¹
/-- `γ⁽⁶⁾(q) = ∑ q^{n²} (q; q)_n / (q³; q³)_n`. -/
noncomputable def gamma6 : ℕ → ℚ :=
  seriesCoeff fun n => 𝕢 ^ (n ^ 2) * poch 𝕢 1 n * (poch (𝕢 ^ 3) 3 n)⁻¹
/-- `F₀⁽⁷⁾(q) = ∑ q^{n²} / (q^{n+1}; q)_n`. -/
noncomputable def F07 : ℕ → ℚ := seriesCoeff fun n => 𝕢 ^ (n ^ 2) * (poch (𝕢 ^ (n + 1)) 1 n)⁻¹
/-- `F₁⁽⁷⁾(q) = ∑_{n ≥ 1} q^{n²} / (q^n; q)_n`. -/
noncomputable def F17 : ℕ → ℚ :=
  seriesCoeff fun n => if n = 0 then 0 else 𝕢 ^ (n ^ 2) * (poch (𝕢 ^ n) 1 n)⁻¹
/-- `F₂⁽⁷⁾(q) = ∑ q^{n²+n} / (q^{n+1}; q)_{n+1}`. -/
noncomputable def F27 : ℕ → ℚ :=
  seriesCoeff fun n => 𝕢 ^ (n ^ 2 + n) * (poch (𝕢 ^ (n + 1)) 1 (n + 1))⁻¹
/-- `S₀⁽⁸⁾(q) = ∑ q^{n²} (-q; q²)_n / (-q²; q²)_n`. -/
noncomputable def S08 : ℕ → ℚ :=
  seriesCoeff fun n => 𝕢 ^ (n ^ 2) * poch (-𝕢) 2 n * (poch (-𝕢 ^ 2) 2 n)⁻¹
/-- `S₁⁽⁸⁾(q) = ∑ q^{n(n+2)} (-q; q²)_n / (-q²; q²)_n`. -/
noncomputable def S18 : ℕ → ℚ :=
  seriesCoeff fun n => 𝕢 ^ (n * (n + 2)) * poch (-𝕢) 2 n * (poch (-𝕢 ^ 2) 2 n)⁻¹
/-- `U₀⁽⁸⁾(q) = ∑ q^{n²} (-q; q²)_n / (-q⁴; q⁴)_n`. -/
noncomputable def U08 : ℕ → ℚ :=
  seriesCoeff fun n => 𝕢 ^ (n ^ 2) * poch (-𝕢) 2 n * (poch (-𝕢 ^ 4) 4 n)⁻¹
/-- `X⁽¹⁰⁾(q) = ∑ (-1)^n q^{n²} / (-q; q)_{2n}`. -/
noncomputable def X10 : ℕ → ℚ :=
  seriesCoeff fun n => (-1) ^ n * 𝕢 ^ (n ^ 2) * (poch (-𝕢) 1 (2 * n))⁻¹
/-- `χ⁽¹⁰⁾(q) = ∑_{n ≥ 1} (-1)^{n-1} q^{n²} / (-q; q)_{2n-1}`. -/
noncomputable def chi10 : ℕ → ℚ :=
  seriesCoeff fun n => if n = 0 then 0 else
    (-1) ^ (n - 1) * 𝕢 ^ (n ^ 2) * (poch (-𝕢) 1 (2 * n - 1))⁻¹
/-- `λ⁽⁶⁾(q) = ∑ (-1)^n q^n (q; q²)_n / (-q; q)_n`. -/
noncomputable def lambda6 : ℕ → ℚ :=
  seriesCoeff fun n => (-1) ^ n * 𝕢 ^ n * poch 𝕢 2 n * (poch (-𝕢) 1 n)⁻¹
/-- `2μ⁽⁶⁾(q) = 1 + ∑ (-1)^n q^{n+1} (1 + q^n) (q; q²)_n / (-q; q)_{n+1}`. -/
noncomputable def twoMu6 (N : ℕ) : ℚ :=
  coeff N (1 + ∑ k ∈ Finset.range (N + 1),
    (-1) ^ k * 𝕢 ^ (k + 1) * (1 + 𝕢 ^ k) * poch 𝕢 2 k * (poch (-𝕢) 1 (k + 1))⁻¹)

/-- Conjecture 1.2 of Wang (arXiv:2007.03664). -/
theorem main :
    (ParityType mu2 (1 / 2) ∧ ParityType f3 (1 / 2) ∧ ParityType phi3 (1 / 2) ∧
      ParityType chi3 (1 / 2) ∧ ParityType phi0 (1 / 2) ∧ ParityType phi1 (1 / 2) ∧
      ParityType chi0 (1 / 2) ∧ ParityType chi1 (1 / 2) ∧ ParityType phi6 (1 / 2) ∧
      ParityType psi6 (1 / 2) ∧ ParityType gamma6 (1 / 2) ∧ ParityType F07 (1 / 2) ∧
      ParityType F17 (1 / 2) ∧ ParityType F27 (1 / 2) ∧ ParityType S08 (1 / 2) ∧
      ParityType S18 (1 / 2) ∧ ParityType U08 (1 / 2) ∧ ParityType X10 (1 / 2) ∧
      ParityType chi10 (1 / 2)) ∧
    (ParityType f0 (3 / 4) ∧ ParityType f1 (3 / 4) ∧ ParityType twoMu6 (3 / 4) ∧
      ParityType lambda6 (3 / 4)) := by
  sorry

end OMA.S_arxiv_2007_03664_c2
