-- corrects: mo-135387
import Mathlib

/-!
# Quasi-unipotence of the monodromy fails over every annulus

Source: https://mathoverflow.net/questions/135387 (shenghao, 30 June 2013)
Credit: @yhay81

By a theorem of Borel, the monodromy of a polarized (integral) variation of Hodge structure over a
punctured disk is quasi-unipotent. The question asks:

1. Are there any counter-examples when `S` is a complex annulus?
2. If yes, are there any of geometric origin, i.e. from a holomorphic family of projective manifolds?
3. To get started, what is the universal covering, as a complex manifold, of `a < |z| < b`?

The former edition only stated that one explicit matrix, `!![5, 2; 2, 1]`, is not quasi-unipotent.
No annulus and no variation of Hodge structure occurred in it. This edition states the answers to
questions 1 and 3 in full.

* Question 1. For EVERY annulus `a < |z| < b` with `0 < a < b` there is a polarized variation of
  `ℤ`-Hodge structure over it whose monodromy is not quasi-unipotent. (For `a = 0`, the punctured
  disk, Borel's theorem says that there is none; this case is excluded by `0 < a`.)
* Question 3. The exponential map is a covering of the annulus by the strip
  `log a < Re w < log b`, with deck transformations `w ↦ w + 2πin`; the strip is simply connected
  and biholomorphic to the upper half-plane (as the comments under the question say).
* Question 2 is not stated formally. The examples found here have weight 1 with `F^0` everything
  and `F^2 = 0`, and the theorem records this. By the classical dictionary (Riemann), a polarized
  `ℤ`-variation of this type is the `H^1` of a holomorphic family of polarized abelian varieties.

Conventions. A local system on the annulus is given by its pull-back to the strip, which is the
constant lattice `ℤ^ι`, and by the monodromy matrix `T`, which glues the fibre over `w` to the
fibre over `w + 2πi`. A variation of Hodge structure on the annulus is therefore a `T`-equivariant
variation on the strip; the Hodge filtration is a family of subspaces `F p w` of `ℂ^ι`. Values of
`F p w` for `w` outside the strip play no role. The polarization is a bilinear form `Q` on the
lattice, and the sign in the second bilinear relation is the usual one:
`i^(p-q) Q(x, conj x) > 0` for nonzero `x` of type `(p, q)`.

The argument is our own. The comments under the question (by ulrich, and one signed Matthew) propose
instead a family of elliptic curves over a larger disk with several singular fibres inside the
annulus. We use that the quotient of the upper half-plane by a hyperbolic element of `SL_2(ℤ)` is an
annulus, which carries a tautological variation of rank 2; its direct images under the coverings
`z ↦ z^n`, restricted and rescaled, reach every annulus.
-/

open scoped ComplexOrder

namespace OMA.S_mo_135387_c2

/-- The annulus `a < |z| < b`. -/
def annulus (a b : ℝ) : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b}

/-- The strip `log a < Re w < log b`, the universal cover of the annulus through `w ↦ exp w`. -/
def strip (a b : ℝ) : Set ℂ := {w | Real.log a < w.re ∧ w.re < Real.log b}

/-- The complex conjugate of a subspace of `ℂ^ι`. -/
def conj {ι : Type} (W : Submodule ℂ (ι → ℂ)) : Submodule ℂ (ι → ℂ) where
  carrier := {x | star x ∈ W}
  add_mem' {x y} hx hy := by
    change star (x + y) ∈ W
    rw [star_add]
    exact W.add_mem hx hy
  zero_mem' := by
    change star (0 : ι → ℂ) ∈ W
    rw [star_zero]
    exact W.zero_mem
  smul_mem' c x hx := by
    change star (c • x) ∈ W
    rw [star_smul]
    exact W.smul_mem (star c) hx

/-- The `ℂ`-bilinear form on `ℂ^ι` with integral matrix `Q`. -/
def form {ι : Type} [Fintype ι] (Q : Matrix ι ι ℤ) (x y : ι → ℂ) : ℂ :=
  x ⬝ᵥ (Q.map (Int.cast : ℤ → ℂ)).mulVec y

/-- A polarized variation of `ℤ`-Hodge structure of weight `k` on the annulus `a < |z| < b`, with
underlying lattice `ℤ^ι`, written on the universal cover. -/
structure PVHS (a b : ℝ) (k : ℤ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- the matrix of the polarization -/
  Q : Matrix ι ι ℤ
  /-- the monodromy matrix -/
  T : Matrix ι ι ℤ
  /-- the Hodge filtration `F^p` at the point `w` of the strip -/
  F : ℤ → ℂ → Submodule ℂ (ι → ℂ)
  /-- the monodromy is an automorphism of the lattice -/
  det_T : IsUnit T.det
  /-- the polarization is nondegenerate -/
  det_Q : Q.det ≠ 0
  /-- the polarization is symmetric for even weight and alternating for odd weight -/
  Q_symm : Q.transpose = (k.negOnePow : ℤ) • Q
  /-- the polarization is invariant under the monodromy -/
  Q_T : T.transpose * Q * T = Q
  /-- the Hodge filtration is decreasing -/
  anti : ∀ w ∈ strip a b, Antitone fun p => F p w
  /-- the filtration is `0` for large `p` -/
  bot : ∃ p, ∀ w ∈ strip a b, F p w = ⊥
  /-- the filtration is everything for small `p` -/
  top : ∃ p, ∀ w ∈ strip a b, F p w = ⊤
  /-- `F^p` is a holomorphic subbundle: locally it has a holomorphic frame -/
  hol : ∀ p, ∀ w₀ ∈ strip a b, ∃ U ⊆ strip a b, IsOpen U ∧ w₀ ∈ U ∧
    ∃ (d : ℕ) (v : Fin d → ℂ → ι → ℂ), (∀ i, DifferentiableOn ℂ (v i) U) ∧
      ∀ w ∈ U, LinearIndependent ℂ (fun i => v i w) ∧
        Submodule.span ℂ (Set.range fun i => v i w) = F p w
  /-- Griffiths transversality: the derivative of a holomorphic section of `F^p` is a section
  of `F^(p-1)` -/
  transversal : ∀ p, ∀ U ⊆ strip a b, IsOpen U → ∀ v : ℂ → ι → ℂ, DifferentiableOn ℂ v U →
    (∀ w ∈ U, v w ∈ F p w) → ∀ w ∈ U, deriv v w ∈ F (p - 1) w
  /-- the filtration descends to the annulus: it is equivariant for the monodromy -/
  monodromy : ∀ p, ∀ w ∈ strip a b, F p (w + 2 * Real.pi * Complex.I) =
    (F p w).map (Matrix.toLin' (T.map (Int.cast : ℤ → ℂ)))
  /-- `F` is a Hodge filtration of weight `k`: `ℂ^ι` is the direct sum of `F^p` and the conjugate
  of `F^(k+1-p)` -/
  hodge : ∀ p, ∀ w ∈ strip a b, IsCompl (F p w) (conj (F (k + 1 - p) w))
  /-- the first bilinear relation -/
  orth : ∀ p, ∀ w ∈ strip a b, ∀ x ∈ F p w, ∀ y ∈ F (k + 1 - p) w, form Q x y = 0
  /-- the second bilinear relation, on the classes of type `(p, k - p)`, i.e. on the intersection of
  `F^p` and the conjugate of `F^(k-p)` -/
  pos : ∀ p, ∀ w ∈ strip a b, ∀ x ∈ F p w, x ∈ conj (F (k - p) w) → x ≠ 0 →
    0 < Complex.I ^ (2 * p - k) * form Q x (star x)

/-- A matrix is quasi-unipotent if some positive power of it is unipotent. -/
def QuasiUnipotent {ι : Type} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℤ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ IsNilpotent (T ^ m - 1)

/-- Over every annulus there is a polarized variation of `ℤ`-Hodge structure (of weight 1, with
Hodge types `(1, 0)` and `(0, 1)` only) whose monodromy is not quasi-unipotent. The second part
describes the universal covering of the annulus. -/
theorem main : ∀ a b : ℝ, 0 < a → a < b →
    (∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (H : PVHS a b 1 ι),
      (∀ w ∈ strip a b, H.F 0 w = ⊤ ∧ H.F 2 w = ⊥) ∧ ¬ QuasiUnipotent H.T) ∧
    (Complex.exp ⁻¹' annulus a b = strip a b ∧
      IsCoveringMapOn Complex.exp (annulus a b) ∧
      (∀ w w' : ℂ, Complex.exp w' = Complex.exp w ↔
        ∃ n : ℤ, w' = w + n * (2 * Real.pi * Complex.I)) ∧
      SimplyConnectedSpace (strip a b) ∧
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {z | 0 < z.im} ∧
        Set.BijOn f {z | 0 < z.im} (strip a b)) := by
  sorry

end OMA.S_mo_135387_c2
