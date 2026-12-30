-- corrects: mo-15346
import Mathlib

/-!
# Mean and distribution of the sum of the m smallest values of a sample

Source: https://mathoverflow.net/questions/15346
Credit: @yhay81

The source takes a sample `X_1, ..., X_n` from a known distribution with CDF `F` and asks two
questions about the sum `S` of its `m` smallest values: what is the expected value of `S`, and
what is the PDF and/or CDF of `S`? Both are answered here, the second one by the CDF.

The former edition stated only a finite identity between sums of binomial terms in a real number
`y`. It contained no sample, no expected value and no distribution.

Conventions. The `X_i` are independent real random variables with common law `μ`, `F = cdf μ`,
and `1 ≤ m ≤ n`. The law `μ` is arbitrary, atoms are allowed, and values are counted with
multiplicity. Write `G(t)` for the sum over `k < m` of `(m - k) * C(n,k) * F(t)^k * (1-F(t))^(n-k)`.

The statement has four parts.
1. If `μ` lives on `[0, ∞)`, then `E S` is the integral of `G` over `(0, ∞)`. Both sides are taken
   in `[0, ∞]`, so no integrability is assumed. The integrals from `0` to `∞` in the source belong
   to this case.
2. If `μ` has a finite first moment, of any sign, then `E S` is the integral of `G` over `(0, ∞)`
   minus the integral of `m - G` over `(-∞, 0]`.
3. For every `μ` and every real `s`, `P(S ≤ s)` is `C(n,m)` times the integral of
   `weight μ (n - m) y` over the vectors `y` in `ℝ^m` with coordinate sum at most `s`, for the
   product measure `μ^m`. The weight depends only on `F`, on the point masses of `μ` and on `y`.
4. If `μ` has no atoms, the weight in part 3 is `(1 - F(max y))^(n - m)`.

For a general `μ` parts 3 and 4 give the CDF as an `m`-fold integral, not in closed form.

The formula in part 1 and its derivation from the tails of the order statistics are in the answer
of Douglas Zare. Not treated: a formula for the PDF, and the asker's tentative formula for the
expected value, which is displayed before the two questions.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_15346_c2

/-- The `i`-th smallest value of `x` (counted from `i = 0`, with multiplicity). -/
noncomputable def orderStat {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ := x (Tuple.sort x i)

/-- The sum of the `m` smallest values of `x`. -/
noncomputable def sumSmallest {n : ℕ} (m : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), orderStat x i

/-- The probability that exactly `k` of `n` independent observations are at most `t`,
where `F` is the CDF of one observation. -/
noncomputable def binomialMass (F : ℝ → ℝ) (n k : ℕ) (t : ℝ) : ℝ :=
  (n.choose k : ℝ) * F t ^ k * (1 - F t) ^ (n - k)

/-- The sum over `k < m` of `(m - k)` times the probability that exactly `k` of `n`
observations are at most `t`. -/
noncomputable def meanIntegrand (F : ℝ → ℝ) (n m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, ((m : ℝ) - k) * binomialMass F n k t

/-- The factor by which a vector `y` of `m` values is weighted when it is to be the vector of the
`m` smallest of `m + l` values. Here `M` is the largest entry of `y` and `r` is the number of
entries equal to `M`. The index `j` counts those of the other `l` values that are equal to `M`; the
remaining `l - j` values are larger. The binomial coefficient in the denominator is the number of
ways to choose which of the `r + j` tied values are counted among the `m` smallest. -/
noncomputable def weight (μ : Measure ℝ) {m : ℕ} (l : ℕ) (y : Fin m → ℝ) : ℝ :=
  let M : ℝ := ⨆ i, y i
  let r : ℕ := (Finset.univ.filter fun i => y i = M).card
  ∑ j ∈ Finset.range (l + 1),
    (l.choose j : ℝ) * μ.real {M} ^ j * (1 - cdf μ M) ^ (l - j) / ((r + j).choose j : ℝ)

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (n m : ℕ) (X : Fin n → Ω → ℝ),
    1 ≤ m → m ≤ n → (∀ i, Measurable (X i)) → iIndepFun X P → (∀ i, P.map (X i) = μ) →
    ((∀ᵐ x ∂μ, 0 ≤ x) →
      ∫⁻ ω, ENNReal.ofReal (sumSmallest m fun i => X i ω) ∂P =
        ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (meanIntegrand (cdf μ) n m t)) ∧
    (Integrable (fun x : ℝ => x) μ →
      ∫ ω, sumSmallest m (fun i => X i ω) ∂P =
        (∫ t in Set.Ioi 0, meanIntegrand (cdf μ) n m t) -
          ∫ t in Set.Iic 0, ((m : ℝ) - meanIntegrand (cdf μ) n m t)) ∧
    (∀ s : ℝ, P.real {ω | sumSmallest m (fun i => X i ω) ≤ s} =
      (n.choose m : ℝ) * ∫ y in {y : Fin m → ℝ | ∑ i, y i ≤ s},
        weight μ (n - m) y ∂(Measure.pi fun _ => μ)) ∧
    ((∀ x : ℝ, μ {x} = 0) → ∀ s : ℝ, P.real {ω | sumSmallest m (fun i => X i ω) ≤ s} =
      (n.choose m : ℝ) * ∫ y in {y : Fin m → ℝ | ∑ i, y i ≤ s},
        (1 - cdf μ (⨆ i, y i)) ^ (n - m) ∂(Measure.pi fun _ => μ)) := by
  sorry

end OMA.S_mo_15346_c2
