-- corrects: mo-291645
import Mathlib

/-!
# How far A (A + B)⁻¹ A is from A for two density matrices with almost orthogonal supports

Source: https://mathoverflow.net/questions/291645
Credit: @yhay81

Let A and B be positive matrices of trace one with ‖A - B‖₁ ≥ 2 - ε. For ε = 0 the supports are
orthogonal and A (A + B)⁻¹ A = A. The source asks how this formula is corrected for small ε > 0:
can one bound ‖A (A + B)⁻¹ A - A‖?

The former edition states only the exact case AB = BA = 0, in a ring; it contains no ε and no norm.

The source does not say which norm measures the error, so the theorem treats two: the trace norm
(the l₁-norm of the hypothesis) and the operator norm. For complex matrices of any size at least 2
and 0 ≤ ε ≤ 2 it gives the largest possible error, which is (ε/2)(1 - ε/4) in the trace norm and
ε/(2 + ε) in the operator norm. In particular both errors are at most ε/2.
The source's wish for an approximate formula is treated in this form only: the value A, with its
exact worst-case error; no correction term is given.

The proof uses the parallel sum A (A + B)⁻¹ B = A - A (A + B)⁻¹ A and its variational formula.

Conventions. Positive means positive semidefinite. A + B may be singular, so its inverse is taken
on its support: G is the Moore-Penrose inverse of A + B, given by the four Penrose equations. It is
the usual inverse when A + B is invertible. ‖M‖₁ is the trace of |M|, the square root of M* M.
The size 1 is left out, because there A = B = 1. For ε ≥ 2 the hypothesis
holds for all A and B, so ε > 2 adds nothing to ε = 2.
-/

namespace OMA.S_mo_291645_c2

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- The trace norm (l₁-norm) of a matrix: the trace of its absolute value. -/
noncomputable def traceNorm {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : ℝ :=
  (CFC.abs M).trace.re

/-- `G` is the Moore-Penrose inverse of `S`, that is, the inverse of `S` on its support. -/
structure IsPseudoinverse {n : Type*} [Fintype n] (S G : Matrix n n ℂ) : Prop where
  mul_mul_left : S * G * S = S
  mul_mul_right : G * S * G = G
  isHermitian_left : (S * G).IsHermitian
  isHermitian_right : (G * S).IsHermitian

/-- `A` is a density matrix: positive semidefinite of trace one. -/
def IsDensity {n : Type*} [Fintype n] (A : Matrix n n ℂ) : Prop :=
  A.PosSemidef ∧ A.trace = 1

/-- All values of the error `A (A + B)⁻¹ A - A`, measured by `size`, for density matrices `A`, `B`
with `‖A - B‖₁ ≥ 2 - ε`. -/
def errors (n : Type*) [Fintype n] [DecidableEq n] (size : Matrix n n ℂ → ℝ) (ε : ℝ) : Set ℝ :=
  {r | ∃ A B G : Matrix n n ℂ, IsDensity A ∧ IsDensity B ∧ 2 - ε ≤ traceNorm (A - B) ∧
    IsPseudoinverse (A + B) G ∧ r = size (A * G * A - A)}

theorem main : ∀ (n : Type*) [Fintype n] [DecidableEq n] [Nontrivial n] (ε : ℝ),
    0 ≤ ε → ε ≤ 2 →
      IsGreatest (errors n traceNorm ε) (ε / 2 * (1 - ε / 4)) ∧
      IsGreatest (errors n (fun M => ‖M‖) ε) (ε / (2 + ε)) := by
  sorry

end OMA.S_mo_291645_c2
