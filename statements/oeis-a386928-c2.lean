-- corrects: oeis-a386928
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# A386928: rank of the elliptic curve `y^2 = x^3 + n x + n`

Source: https://oeis.org/A386928
Credit: Sudharsan Rajendiran

The question: for every `n ≥ 29`, is the algebraic rank of `E_n : y^2 = x^3 + n * x + n` over `ℚ`
equal to its analytic rank?

What changed: the original statement gave the rank of 59 curves as a table of numbers. It did not
mention the analytic rank, and it stopped at `n = 87`.

## Conventions

* `E_n` is the Weierstrass curve with coefficients `0, 0, 0, n, n`. Its algebraic rank is the rank
  of the group of rational points as a `ℤ`-module.
* The analytic rank is the order at `s = 1` of the analytic continuation of the `L`-series of
  `E_n`. The statement asks for a meromorphic function `L` on `ℂ` that equals the `L`-series for
  `3 / 2 < re s` and whose order at 1 is the algebraic rank. Such a continuation is unique.
-/

namespace OMA.S_oeis_a386928_c2

/-- The curve `y^2 = x^3 + n x + n` over `ℚ`. -/
def curve (n : ℕ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (n : ℚ), (n : ℚ)⟩

/-- The algebraic rank of `E_n` over `ℚ`. -/
noncomputable def algebraicRank (n : ℕ) : ℕ := Module.finrank ℤ (curve n).Point

/-- For every `n ≥ 29` the algebraic rank of `E_n` equals its analytic rank. -/
theorem main :
    ∀ n : ℕ, 29 ≤ n → ∃ L : ℂ → ℂ, Meromorphic L ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s = (curve n).LSeries s) ∧
      meromorphicOrderAt L 1 = algebraicRank n := by
  sorry

end OMA.S_oeis_a386928_c2
