-- corrects: arxiv-1903.05957
import Mathlib

/-!
# The Atiyah-Sutcliffe determinant in terms of dot products and triple products

Source: https://arxiv.org/abs/1903.05957 (J. Malkoun, The Atiyah-Sutcliffe determinant)
Credit: @yhay81

Section 3 of the paper conjectures that the normalized Atiyah-Sutcliffe determinant `D` of `n`
distinct points of `ℝ³` can be expressed as a rational linear combination of terms containing
factors of only two types, `(v_ab, v_cd)` and `det (v_ab, v_cd, v_ef)`, where `v_ab` is the unit
vector from the point `a` to the point `b`.

`D` is a complex number, and its imaginary part does not vanish in general for `n = 4`. The paper's
own illustration of the conjecture for `n = 4` gives two such combinations, one for `Re D` and one
for `Im D`. This is the reading used here: for every `n ≥ 2` there are two polynomials with rational
coefficients in the dot products and the triple products, depending only on `n`, that give `Re D`
and `Im D` for every configuration. The former edition asked that `D` itself be equal to one
real-valued combination, which forces `D` to be real.

The definitions follow Section 1 of the paper. A finite `t` has homogeneous coordinates `(1, t)`,
so the linear factor is `X - t` and the bracket of `t` and `t'` is `t - t'`. The point `∞` has
coordinates `(0, -1)`, so its linear factor is `1`, as in the paper, and brackets with `∞` are the
same 2-by-2 determinants.

Not treated: the two Atiyah-Sutcliffe conjectures recalled in the paper (linear independence of the
polynomials, and `|D| ≥ 1`), and the explicit formula that the paper conjectures for `n = 4`.
-/

namespace OMA.S_arxiv_1903_05957_c2

open Polynomial

noncomputable section

/-- Points of `ℝ³`. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The unit vector `v_ab` pointing from `x a` to `x b`. -/
def dir {n : ℕ} (x : Fin n → Space) (a b : Fin n) : Space :=
  ‖x b - x a‖⁻¹ • (x b - x a)

/-- Stereographic projection from the unit sphere to the Riemann sphere. -/
def stereo (v : Space) : OnePoint ℂ :=
  if v 2 = 1 then OnePoint.infty
  else (((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) / (1 - (v 2 : ℂ)) : ℂ)

/-- Homogeneous coordinates on the Riemann sphere: `(1, t)` for finite `t`, and `(0, -1)` for `∞`. -/
def hom : OnePoint ℂ → ℂ × ℂ
  | none => (0, -1)
  | some t => (1, t)

/-- The linear factor of a point: `X - t` for finite `t`, and `1` for `∞`. -/
def linFactor (p : OnePoint ℂ) : ℂ[X] := C (hom p).1 * X - C (hom p).2

/-- The difference `t - t'` in homogeneous coordinates (a 2-by-2 determinant). -/
def bracket (p q : OnePoint ℂ) : ℂ := (hom p).2 * (hom q).1 - (hom q).2 * (hom p).1

/-- The polynomial `p_a`, the product over `b ≠ a` of the factors `X - t_ab`. -/
def poly {n : ℕ} (x : Fin n → Space) (a : Fin n) : ℂ[X] :=
  ∏ b ∈ Finset.univ.erase a, linFactor (stereo (dir x a b))

/-- The normalized Atiyah-Sutcliffe determinant: the determinant of the matrix whose `a`-th column
lists the coefficients of `p_a` by decreasing powers, divided by the product over `a < b` of
`t_ab - t_ba`. -/
def D {n : ℕ} (x : Fin n → Space) : ℂ :=
  (Matrix.of fun i a : Fin n => (poly x a).coeff (n - 1 - (i : ℕ))).det /
    ∏ a : Fin n, ∏ b ∈ Finset.Ioi a, bracket (stereo (dir x a b)) (stereo (dir x b a))

/-- Ordered pairs of distinct indices. -/
abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- The two types of factors: `(v_ab, v_cd)` and `det (v_ab, v_cd, v_ef)`. -/
inductive Factor (n : ℕ)
  | dot (p q : Pair n)
  | triple (p q r : Pair n)

/-- The value of a factor at the configuration `x`. -/
def Factor.val {n : ℕ} (x : Fin n → Space) : Factor n → ℝ
  | .dot p q => inner ℝ (dir x p.1.1 p.1.2) (dir x q.1.1 q.1.2)
  | .triple p q r => Matrix.det (Matrix.of fun i j : Fin 3 =>
      (![dir x p.1.1 p.1.2, dir x q.1.1 q.1.2, dir x r.1.1 r.1.2] i) j)

end

/-- For every `n ≥ 2` the real and the imaginary part of the normalized Atiyah-Sutcliffe determinant
are rational linear combinations, independent of the configuration, of products of dot products
and triple products of the unit vectors `v_ab`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ P Q : MvPolynomial (Factor n) ℚ,
    ∀ x : Fin n → Space, Function.Injective x →
      (D x).re = MvPolynomial.aeval (Factor.val x) P ∧
      (D x).im = MvPolynomial.aeval (Factor.val x) Q := by
  sorry

end OMA.S_arxiv_1903_05957_c2
