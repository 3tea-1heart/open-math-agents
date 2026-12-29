-- corrects: mo-66955
import Mathlib

/-!
# Forms positive on the sphere as sums of squares of harmonic forms

Source: https://mathoverflow.net/questions/66955
Credit: @yhay81

The source takes a homogeneous polynomial `p` of degree `2d` in `n` real variables that is positive
on the unit sphere, and asks whether there are some `m > 0` and homogeneous harmonic polynomials
`g_1, ..., g_k` of degree `m + d` with `|x|^(2m) p = g_1^2 + ... + g_k^2`.

This edition states the negative answer in every dimension `n ≥ 2`: for each such `n` it is not true
that all `d` and all such `p` admit such a representation.

The former edition quantified over all `n`, including `n = 1`, where the sphere is `{1, -1}` and a
homogeneous harmonic polynomial of degree at least 2 is zero. It could therefore be refuted in that
degenerate case alone. Here `n = 0` and `n = 1` are excluded, and the failure is claimed for each
remaining `n` separately. The proof uses `p = x_1^(4n) + ε |x|^(4n)` with a small `ε > 0`.

Conventions: harmonic means that the sum of the second partial derivatives is zero, and `k = 0` is
allowed (an empty sum). An earlier version of the question assumed `p` harmonic; the asker removed
that assumption after Andrew's answer, and it is not treated here.
-/

namespace OMA.S_mo_66955_c2

open MvPolynomial

/-- The polynomial `g` is harmonic: its Laplacian is zero. -/
def IsHarmonic {n : ℕ} (g : MvPolynomial (Fin n) ℝ) : Prop :=
  ∑ i, pderiv i (pderiv i g) = 0

/-- The polynomial `|x|^2 = x_1^2 + ... + x_n^2`. -/
noncomputable def normSq (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, X i ^ 2

/-- For every `n ≥ 2` it is false that each form `p` of degree `2d` positive on the unit sphere of
`ℝ^n` satisfies `|x|^(2m) p = g_1^2 + ... + g_k^2` for some `m > 0` and some homogeneous harmonic
polynomials `g_j` of degree `m + d`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ¬ ∀ (d : ℕ) (p : MvPolynomial (Fin n) ℝ),
        p.IsHomogeneous (2 * d) →
        (∀ x : Fin n → ℝ, ∑ i, x i ^ 2 = 1 → 0 < eval x p) →
        ∃ m : ℕ, 0 < m ∧ ∃ (k : ℕ) (g : Fin k → MvPolynomial (Fin n) ℝ),
          (∀ j, (g j).IsHomogeneous (m + d) ∧ IsHarmonic (g j)) ∧
          normSq n ^ m * p = ∑ j, g j ^ 2 := by
  sorry

end OMA.S_mo_66955_c2
