-- corrects: mo-311259
import Mathlib

/-!
# Defective eigenvalues of the block matrix [[A, B], [-B, 0]]

Source: https://mathoverflow.net/questions/311259
Credit: @yhay81

The source takes the real `2d × 2d` block matrix `[[A, B], [-B, 0]]` with
`A = diag(-a, 0, ..., 0, -a)`, `a > 0`, and, as its example of `B`, the tridiagonal matrix with
diagonal `2, 3, ..., 3, 2` and off-diagonal entries `-1`. It asks how to show that this matrix has
no defective eigenvalues.

The theorem below says that this is false in every dimension: for the displayed `B` and for
every `d ≥ 2` there is some `a > 0` for which the matrix has a defective eigenvalue.

Proof idea: with `p = e_1 - e_d`, choose `m > 0` that maximises `m * pᵀ (m² I + B²)⁻¹ p`. For a
suitable `a > 0` there is then a Jordan chain of length two at the eigenvalue `-m`.

Conventions. Eigenvalues are complex. An eigenvalue is defective when its geometric multiplicity
(the dimension of the eigenspace) is smaller than its algebraic multiplicity (as a root of the
characteristic polynomial). The case `d = 1` is left out, since the two corners of `A` and of `B`
then coincide.

The former edition let `B` be an arbitrary real matrix and allowed `d = 1`, so it could be refuted
by a matrix outside the family displayed in the source. Here `B` is the displayed matrix.

Not treated: the further questions of the source about a formula for the polynomial
`det (λ² I - λ A + B²)`, about its roots, and about bounds on the eigenvalues.
-/

namespace OMA.S_mo_311259_c2

open Matrix

/-- `A = diag(-a, 0, ..., 0, -a)`. -/
def A (d : ℕ) (a : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  diagonal fun i => if i.val = 0 ∨ i.val + 1 = d then -a else 0

/-- The tridiagonal matrix with diagonal `2, 3, ..., 3, 2` and off-diagonal entries `-1`. -/
def B (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  of fun i j =>
    if i = j then (if i.val = 0 ∨ i.val + 1 = d then 2 else 3)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0

/-- The block matrix `[[A, B], [-B, 0]]`, with its real entries regarded as complex numbers. -/
def M (d : ℕ) (a : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ :=
  (fromBlocks (A d a) (B d) (-B d) 0).map Complex.ofReal

/-- `z` is a defective eigenvalue of `N`: it is an eigenvalue, and its geometric multiplicity is
smaller than its algebraic multiplicity. -/
def IsDefectiveEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    (N : Matrix n n ℂ) (z : ℂ) : Prop :=
  Module.End.HasEigenvalue (toLin' N) z ∧
    Module.finrank ℂ (Module.End.eigenspace (toLin' N) z) < N.charpoly.rootMultiplicity z

theorem main : ∀ d : ℕ, 2 ≤ d →
    ∃ a : ℝ, 0 < a ∧ ∃ z : ℂ, IsDefectiveEigenvalue (M d a) z := by
  sorry

end OMA.S_mo_311259_c2
