-- corrects: mo-450720
import Mathlib

/-!
# Polar decomposition of invertible quaternionic matrices for the nonstandard involution

Source: https://mathoverflow.net/questions/450720
Credit: @yhay81

The question. Let `φ` be the nonstandard involution `t + xi + yj + zk ↦ t - xi + yj + zk` of the
real quaternions `ℍ`, and for a quaternionic matrix `M` let `M^φ` be its `φ`-conjugate transpose.
The source asks whether every `M ∈ GL_n(ℍ)` has a polar decomposition with respect to `φ`, that is,
whether `M = (M √(M^φ M)⁻¹) √(M^φ M)` for a suitable square root, where the first factor is unitary
and the second is Hermitian, both with respect to `φ`. The source points out that several square
roots may exist and that a suitable one might have to be chosen.

The statement below is this question, answered affirmatively, for every size `n` and every
invertible `M`: there are `U` and `P` such that `U` is `φ`-unitary (`U^φ U = 1 = U U^φ`), `P` is
`φ`-Hermitian (`P^φ = P`), `P` is a square root of `M^φ M`, `P` is invertible, and `M = U P`
(so that `U = M P⁻¹`).

The former edition only stated that `φ` is a real-linear anti-automorphism of order two, which is
background of the question and not the question itself.

Conventions: `phi q` is `φ q`, written in the coordinates of `ℍ[ℝ]`; `adj M` is `M^φ`, the transpose
of `M` with `φ` applied to every entry. The empty case `n = 0` is included and harmless.

About the argument: the answer posted at the source treats a `φ`-Hermitian matrix without
eigenvalues in the nonpositive reals by a real polynomial in the matrix. For negative eigenvalues it
perturbs the matrix by a small real scalar, which leaves negative real eigenvalues negative and
real, so that step does not work as written. The proof given with this edition is our own: it splits
the matrix by `φ`-Hermitian idempotents and, for a negative eigenvalue, constructs a `φ`-Hermitian
matrix with square `-1` that commutes with the given one on the corresponding block.
-/

namespace OMA.S_mo_450720_c2

open Quaternion

/-- The nonstandard involution `t + xi + yj + zk ↦ t - xi + yj + zk` of the quaternions. -/
def phi (q : ℍ[ℝ]) : ℍ[ℝ] := ⟨q.re, -q.imI, q.imJ, q.imK⟩

/-- The `φ`-conjugate transpose of a quaternionic matrix. -/
def adj {m n : Type} (M : Matrix m n ℍ[ℝ]) : Matrix n m ℍ[ℝ] :=
  Matrix.of fun i j => phi (M j i)

/-- Every invertible quaternionic matrix `M` is `U * P` with `U` unitary and `P` Hermitian with
respect to the nonstandard involution, where `P` is an invertible square root of `adj M * M`. -/
theorem main : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℍ[ℝ]), IsUnit M →
    ∃ U P : Matrix (Fin n) (Fin n) ℍ[ℝ],
      adj U * U = 1 ∧ U * adj U = 1 ∧ adj P = P ∧ P * P = adj M * M ∧ IsUnit P ∧ M = U * P := by
  sorry

end OMA.S_mo_450720_c2
