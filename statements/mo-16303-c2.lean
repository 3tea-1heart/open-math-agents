-- corrects: mo-16303
import Mathlib

/-!
# Uniform error term for a shifted Gaussian lattice sum

Source: https://mathoverflow.net/questions/16303
Credit: @yhay81

The question asks for a description of the error term in the asymptotics of
`∑_{k ∈ ℤ^n} exp(-(|k|^2 + |k+a|^2)/(2T))` as `T → ∞`, uniform in `a ∈ ℤ^n`, and it is
particularly interested in large `a = O(T^(1-ε))`.

The former edition completes the square in one summand; it contains neither the sum over `k`,
nor the limit `T → ∞`, nor an error term.

Here `latticeSum a T` is the sum in the question and `mainTerm a T = (πT)^(n/2) exp(-|a|^2/(4T))`.
The theorem states, for every `n`:

* for all `T > 0` and all `a`, the series converges and equals `mainTerm a T` times the product
  over `i` of `∑_{m ∈ ℤ} (-1)^(m a_i) exp(-π^2 m^2 T)`;
* with a constant `C` depending only on `n`, for all `T ≥ 1` and all `a ∈ ℤ^n`, the error
  `latticeSum - mainTerm` is at most `C exp(-π^2 T) mainTerm` in absolute value, and it equals
  `2 exp(-π^2 T) (∑ i, (-1)^(a_i)) mainTerm` up to at most `C exp(-2π^2 T) mainTerm`.

The error is measured relative to `mainTerm`, which itself depends on `a`, and there is no
restriction on the size of `a`; so the range `a = O(T^(1-ε))` is included.
The method is Poisson summation in each coordinate.
The closing request of the question for known results in the literature is not treated.
-/

namespace OMA.S_mo_16303_c2

/-- The summand `exp(-(|k|^2 + |k+a|^2)/(2T))`, with Euclidean norms written out. -/
noncomputable def gaussTerm {n : ℕ} (a : Fin n → ℤ) (T : ℝ) (k : Fin n → ℤ) : ℝ :=
  Real.exp (-((∑ i, (k i : ℝ) ^ 2) + ∑ i, ((k i : ℝ) + (a i : ℝ)) ^ 2) / (2 * T))

/-- The sum over the lattice `ℤ^n` from the question. -/
noncomputable def latticeSum {n : ℕ} (a : Fin n → ℤ) (T : ℝ) : ℝ :=
  ∑' k : Fin n → ℤ, gaussTerm a T k

/-- The main term `(πT)^(n/2) exp(-|a|^2/(4T))`. -/
noncomputable def mainTerm {n : ℕ} (a : Fin n → ℤ) (T : ℝ) : ℝ :=
  (Real.pi * T) ^ ((n : ℝ) / 2) * Real.exp (-(∑ i, (a i : ℝ) ^ 2) / (4 * T))

theorem main : ∀ n : ℕ,
    (∀ T : ℝ, 0 < T → ∀ a : Fin n → ℤ,
      Summable (gaussTerm a T) ∧
      latticeSum a T = mainTerm a T *
        ∏ i, ∑' m : ℤ, (-1 : ℝ) ^ (m * a i) * Real.exp (-Real.pi ^ 2 * (m : ℝ) ^ 2 * T)) ∧
    ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ a : Fin n → ℤ,
      |latticeSum a T - mainTerm a T| ≤ C * Real.exp (-Real.pi ^ 2 * T) * mainTerm a T ∧
      |latticeSum a T - mainTerm a T -
          2 * Real.exp (-Real.pi ^ 2 * T) * (∑ i, (-1 : ℝ) ^ (a i)) * mainTerm a T| ≤
        C * Real.exp (-2 * Real.pi ^ 2 * T) * mainTerm a T := by
  sorry

end OMA.S_mo_16303_c2
