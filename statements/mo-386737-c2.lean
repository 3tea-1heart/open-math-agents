-- corrects: mo-386737
import Mathlib

/-!
# Laplace transform calculation

Source: https://mathoverflow.net/questions/386737
Credit: @yhay81

The question asks how to compute the Laplace transform
`∫₀^∞ (v+1)^ν (2v+1)^k v^α exp(-p v) dv` for integers `α, ν, k`.

The former edition stated only that the integrand is not integrable when `α ≤ -1`; it contained no
evaluation of the transform.

This edition treats all integers `ν, k, α` and all complex `p` with `Re p > 0`: the transform exists
exactly for `α ≥ 0`, and then it is evaluated for all `ν` and `k`. The parts of the theorem are, in
order (parts 2 to 5 are for `α ≥ 0`):

1. the integrand is Lebesgue integrable on `(0, ∞)` exactly when `α ≥ 0`;
2. for `ν, k ≥ 0` the transform is a finite combination of terms `n! / p^(n+1)` (the formula of a posted
   answer, with its double sum indexed by the two binomial expansions);
3. for `k ≥ 0` and any integer `ν` it is the finite sum `A` of the integrals `E n p`;
4. for `ν ≥ 0` and any integer `k` it is the finite sum `B` of the integrals `E n (p/2)`;
5. for `ν = -a < 0` and `k = -b < 0` it is a finite sum of values of `A` and `B`;
6. for `n ≥ 0`, `E n p` is `exp(-p)` times an explicit polynomial in `1/p`;
7. for `n ≥ 0`, `E (-n-1) p` is an explicit polynomial in `p` times `E (-1) p` plus `exp(-p)` times an
   explicit polynomial in `p`; here `E (-1) p = ∫₁^∞ exp(-p t) / t dt` is the exponential integral
   `E₁(p)`.

Here `E n p = ∫₁^∞ t^n exp(-p t) dt`. Together 3, 4 and 5 cover all signs of `ν` and `k`.
The condition `Re p > 0` is our convention; the question does not specify `p`.
-/

namespace OMA.S_mo_386737_c2

open MeasureTheory

/-- The integrand of the Laplace transform in the question. -/
noncomputable def g (ν k α : ℤ) (p : ℂ) (v : ℝ) : ℂ :=
  ((v : ℂ) + 1) ^ ν * (2 * (v : ℂ) + 1) ^ k * (v : ℂ) ^ α * Complex.exp (-p * v)

/-- The Laplace transform in the question. -/
noncomputable def L (ν k α : ℤ) (p : ℂ) : ℂ := ∫ v : ℝ in Set.Ioi 0, g ν k α p v

/-- `E n p = ∫₁^∞ t^n exp(-p t) dt`; `E (-1) p` is the exponential integral `E₁(p)`. -/
noncomputable def E (n : ℤ) (p : ℂ) : ℂ :=
  ∫ t : ℝ in Set.Ioi 1, (t : ℂ) ^ n * Complex.exp (-p * t)

/-- The value of the transform for `k ≥ 0`, `α ≥ 0` and any integer `ν`. -/
noncomputable def A (ν : ℤ) (k α : ℕ) (p : ℂ) : ℂ :=
  Complex.exp p * ∑ i ∈ Finset.range (α + 1), ∑ j ∈ Finset.range (k + 1),
    (α.choose i : ℂ) * (k.choose j : ℂ) * (-1) ^ (α - i + (k - j)) * 2 ^ j * E (ν + i + j) p

/-- The value of the transform for `ν ≥ 0`, `α ≥ 0` and any integer `k`. -/
noncomputable def B (ν : ℕ) (k : ℤ) (α : ℕ) (p : ℂ) : ℂ :=
  Complex.exp (p / 2) / 2 ^ (α + ν + 1) *
    ∑ i ∈ Finset.range (α + 1), ∑ j ∈ Finset.range (ν + 1),
      (α.choose i : ℂ) * (ν.choose j : ℂ) * (-1) ^ (α - i) * E (k + i + j) (p / 2)

theorem main :
    (∀ (ν k α : ℤ) (p : ℂ), 0 < p.re →
      (IntegrableOn (g ν k α p) (Set.Ioi 0) ↔ 0 ≤ α)) ∧
    (∀ (ν k α : ℕ) (p : ℂ), 0 < p.re →
      L ν k α p = ∑ i ∈ Finset.range (ν + 1), ∑ j ∈ Finset.range (k + 1),
        (ν.choose i : ℂ) * (k.choose j : ℂ) * 2 ^ j *
          ((i + j + α).factorial : ℂ) / p ^ (i + j + α + 1)) ∧
    (∀ (ν : ℤ) (k α : ℕ) (p : ℂ), 0 < p.re → L ν k α p = A ν k α p) ∧
    (∀ (ν : ℕ) (k : ℤ) (α : ℕ) (p : ℂ), 0 < p.re → L ν k α p = B ν k α p) ∧
    (∀ (a b α : ℕ) (p : ℂ), 1 ≤ a → 1 ≤ b → 0 < p.re →
      L (-(a : ℤ)) (-(b : ℤ)) α p =
        (∑ m ∈ Finset.range a, ((a + b - 1).choose m : ℂ) * 2 ^ m * (-1) ^ (a + b - 1 - m) *
          A ((m : ℤ) - a) (a - 1 - m) α p) +
        ∑ m ∈ Finset.Ico a (a + b), ((a + b - 1).choose m : ℂ) * 2 ^ m *
          (-1) ^ (a + b - 1 - m) * B (m - a) ((a : ℤ) - 1 - m) α p) ∧
    (∀ (n : ℕ) (p : ℂ), 0 < p.re →
      E n p = Complex.exp (-p) *
        ∑ r ∈ Finset.range (n + 1), (n.factorial : ℂ) / (r.factorial : ℂ) / p ^ (n + 1 - r)) ∧
    (∀ (n : ℕ) (p : ℂ), 0 < p.re →
      E (-(n : ℤ) - 1) p = (-p) ^ n / (n.factorial : ℂ) * E (-1) p +
        Complex.exp (-p) / (n.factorial : ℂ) *
          ∑ r ∈ Finset.range n, (-p) ^ r * ((n - 1 - r).factorial : ℂ)) := by
  sorry

end OMA.S_mo_386737_c2
