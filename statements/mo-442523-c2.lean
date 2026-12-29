-- corrects: mo-442523
import Mathlib

/-!
# Growth of the coefficients in polynomial approximation of Lipschitz functions

Source: https://mathoverflow.net/questions/442523
Credit: @yhay81

The source asks for bounds `U(N,L,n)` such that every `L`-Lipschitz `f : [0,1] → ℝ` with
`‖f‖_∞ < N` has a polynomial `p` with `‖f - p‖_∞ < 1/n` and with the sum of the absolute values of
the coefficients of `p` below `U(N,L,n)`. The title asks for their growth, and the last paragraph
hopes that they do not grow very fast.

`IsCoeffBound U` says that `U` is such a bound. The theorem has two parts.
1. `U(N,L,n) = 3 N exp(3 L n)` is such a bound.
2. Every such bound satisfies `U(N,L,n) > exp(L n / 26) / (3 n)` whenever `N > 2/n`. So exponential
   growth in `L n` cannot be avoided. The constants `3` and `26` are not claimed to be optimal.

Conventions: `n ≥ 1`. Functions are given on `ℝ` and only their values on `[0,1]` are used. As `f`
and `p` are continuous on the compact set `[0,1]`, the strict bounds on the sup norms are written
pointwise.

The former edition treated only affine `f`, where the error is zero and `n` plays no role.
Oleg Eroshkin's comment points to Bernstein polynomials and Giorgio Metafune's to Markov's inequality.
The proof takes another way: a Jackson-type trigonometric kernel for part 1, and for part 2 the zeros
of a polynomial close to `(2/n) cos(L n x / 2)`.
Not treated here: bounds in terms of a general continuous `f`, and the linked question 442509 that
the source gives as its motivation.
-/

namespace OMA.S_mo_442523_c2

/-- The sum of the absolute values of the coefficients of `p`. -/
noncomputable def coeffSum (p : Polynomial ℝ) : ℝ := ∑ i ∈ p.support, |p.coeff i|

/-- `U` is a bound as asked for in the source: every `L`-Lipschitz function on `[0,1]` with sup norm
below `N` is within `1/n` of a polynomial whose coefficient sum is below `U N L n`. -/
def IsCoeffBound (U : ℝ → NNReal → ℕ → ℝ) : Prop :=
  ∀ (N : ℝ) (L : NNReal) (n : ℕ), 0 < n →
    ∀ f : ℝ → ℝ, LipschitzOnWith L f (Set.Icc 0 1) → (∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| < N) →
      ∃ p : Polynomial ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - p.eval x| < 1 / (n : ℝ)) ∧
        coeffSum p < U N L n

theorem main :
    IsCoeffBound (fun N L n => 3 * N * Real.exp (3 * (L : ℝ) * (n : ℝ))) ∧
    ∀ U : ℝ → NNReal → ℕ → ℝ, IsCoeffBound U →
      ∀ (N : ℝ) (L : NNReal) (n : ℕ), 0 < n → 2 / (n : ℝ) < N →
        Real.exp ((L : ℝ) * (n : ℝ) / 26) / (3 * (n : ℝ)) < U N L n := by
  sorry

end OMA.S_mo_442523_c2
