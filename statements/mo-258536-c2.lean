-- corrects: mo-258536
import Mathlib

/-!
# First-order growth of the r-dimensional Kasteleyn-Temperley-Fisher numbers

Source: https://mathoverflow.net/questions/258536
Credit: @yhay81

The question fixes `r ≥ 3` and asks for an asymptotic, at least of first order, as `n → ∞`, for
`K_r(n) = ∏_{ℓ_1=1}^n ... ∏_{ℓ_r=1}^n (4 cos²(π ℓ_1/(2n+1)) + ... + 4 cos²(π ℓ_r/(2n+1)))`.

The former edition stated only the example `K_1(n) = 1`, not the growth for `r ≥ 3`.

Stated here, for every `r ≥ 3`: `log K_r(n) ~ I_r n^r`, with the error bound
`log K_r(n) = I_r n^r + O(n^(r-1))`, where `I_r` is the integral of
`log (4 cos²(π x_1/2) + ... + 4 cos²(π x_r/2))` over the unit cube `[0,1]^r`. The statement includes that
this integral converges and that `I_r > 0`. The asymptotic is thus on the logarithmic scale: `K_r(n)`
is determined up to a factor `exp(O(n^(r-1)))`, and no asymptotic with ratio tending to 1 is claimed.

This is the form of the answer in the comment of Carlo Beenakker under the question, which gives the limit of
`n^(-r) log K_r(n)` as `2 log 2 + C_r`, with `C_r` given by an integral over the `r`-dimensional unit
cube. The examples `r = 1` and `r = 2` quoted in the source are not treated.
-/

namespace OMA.S_mo_258536_c2

open Filter Asymptotics MeasureTheory

/-- `K_r(n)`: the product over all `(ℓ_1, ..., ℓ_r)` in `{1, ..., n}^r` of
`4 cos²(π ℓ_1/(2n+1)) + ... + 4 cos²(π ℓ_r/(2n+1))`. -/
noncomputable def K (r n : ℕ) : ℝ :=
  ∏ l ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n),
    ∑ j : Fin r, 4 * Real.cos (Real.pi * (l j : ℝ) / (2 * (n : ℝ) + 1)) ^ 2

/-- The integrand `log (4 cos²(π x_1/2) + ... + 4 cos²(π x_r/2))`. -/
noncomputable def F (r : ℕ) (x : Fin r → ℝ) : ℝ :=
  Real.log (∑ j : Fin r, 4 * Real.cos (Real.pi * x j / 2) ^ 2)

/-- The growth constant: the integral of `F r` over the unit cube `[0,1]^r`. -/
noncomputable def I (r : ℕ) : ℝ :=
  ∫ x in Set.Icc (0 : Fin r → ℝ) 1, F r x

theorem main : ∀ r : ℕ, 3 ≤ r →
    IntegrableOn (F r) (Set.Icc (0 : Fin r → ℝ) 1) ∧ 0 < I r ∧
    (fun n : ℕ => Real.log (K r n)) ~[atTop] (fun n : ℕ => I r * (n : ℝ) ^ r) ∧
    (fun n : ℕ => Real.log (K r n) - I r * (n : ℝ) ^ r) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (r - 1)) := by
  sorry

end OMA.S_mo_258536_c2
