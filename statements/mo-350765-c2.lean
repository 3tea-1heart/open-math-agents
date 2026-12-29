-- corrects: mo-350765
import Mathlib

/-!
# Inverses of principal submatrices of two positive definite matrices

Source: https://mathoverflow.net/questions/350765
Credit: @yhay81

The source takes two positive definite real p x p matrices A and B and a set S of indices. It
suspects that the max norm of (A_S)⁻¹ - (B_S)⁻¹ is at most a constant times the max norm of
A⁻¹ - B⁻¹, where the hidden constants do not depend on p. Here A_S is the submatrix of A indexed
by S, and the max norm is the largest absolute value of an entry.

The former edition asked for one constant valid for all positive definite A and B, however badly
conditioned. That reading already fails for 2 x 2 matrices, so it does not test the dependence
on p. In this edition the constant may depend on the conditioning: for all 0 < m ≤ M there should
be a constant C, depending only on m and M, that works for every p, every S and all positive
definite A and B with all eigenvalues in the interval from m to M. The source does not say what
the constants may depend on besides p; the bounds m and M are our reading of that point.

The norm is that of the Mathlib scope Matrix.Norms.Elementwise, the largest absolute value of an
entry (and 0 for the empty matrix). The source asks no other question.
-/

namespace OMA.S_mo_350765_c2

open scoped Matrix.Norms.Elementwise

/-- The principal submatrix `A_S`, with rows and columns indexed by the elements of `S`. -/
def principal {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (S : Finset (Fin p)) : Matrix S S ℝ :=
  A.submatrix (fun i => (i : Fin p)) (fun i => (i : Fin p))

theorem main : ∀ m M : ℝ, 0 < m → m ≤ M →
    ∃ C : ℝ, ∀ (p : ℕ) (S : Finset (Fin p)) (A B : Matrix (Fin p) (Fin p) ℝ),
      A.PosDef → B.PosDef →
      spectrum ℝ A ⊆ Set.Icc m M → spectrum ℝ B ⊆ Set.Icc m M →
      ‖(principal A S)⁻¹ - (principal B S)⁻¹‖ ≤ C * ‖A⁻¹ - B⁻¹‖ := by
  sorry

end OMA.S_mo_350765_c2
