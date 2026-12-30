-- corrects: mo-137659
import Mathlib

/-!
# A nonsingular real zero makes the real zero set of an irreducible polynomial irreducible

Source: https://mathoverflow.net/questions/137659
Credit: @yhay81

The question (by Ron) recalls that the set of real zeros of an irreducible polynomial `p` may be a
reducible algebraic set, with the example `(x^2 - 1)^2 + (y^2 - 1)^2`, and asks for a simple
sufficient condition on `p` under which its real zeros form an irreducible algebraic set.

The former edition stated only that the zero set of that example consists of four points; it
contained no sufficient condition. This edition states the criterion given in the answer by Hans:
if `p` in `ℝ[x_1, ..., x_n]` is irreducible and there is a real point `v` with `p(v) = 0` and
`∇p(v) ≠ 0`, then the set of real zeros of `p` is irreducible in the Zariski topology of `ℝ^n`.
It holds for every `n`. The source also suggests, with a `maybe`, something along the lines of
Eisenstein's criterion; no condition of that kind is treated here.

Conventions: an algebraic set is the common real zero set of an ideal of real polynomials. It is
irreducible if it is nonempty and is not the union of two algebraic sets both different from it.
-/

namespace OMA.S_mo_137659_c2

open MvPolynomial

/-- The set of real zeros of `p` in `ℝ^n`. -/
def realZeros {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x | eval x p = 0}

/-- A real algebraic set in `ℝ^n`: the common zero set of an ideal of real polynomials. -/
def IsAlgebraicSet {n : ℕ} (Z : Set (Fin n → ℝ)) : Prop :=
  ∃ I : Ideal (MvPolynomial (Fin n) ℝ), Z = zeroLocus ℝ I

/-- An irreducible real algebraic set: an algebraic set that is nonempty and is not the union of
two algebraic sets both different from it. -/
def IsIrreducibleAlgebraicSet {n : ℕ} (Z : Set (Fin n → ℝ)) : Prop :=
  IsAlgebraicSet Z ∧ Z.Nonempty ∧
    ∀ A B : Set (Fin n → ℝ), IsAlgebraicSet A → IsAlgebraicSet B → Z = A ∪ B → Z = A ∨ Z = B

/-- The gradient of `p` at the point `v`. -/
noncomputable def gradient {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => eval v (pderiv i p)

theorem main : ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ), Irreducible p →
    (∃ v : Fin n → ℝ, eval v p = 0 ∧ gradient p v ≠ 0) →
    IsIrreducibleAlgebraicSet (realZeros p) := by
  sorry

end OMA.S_mo_137659_c2
