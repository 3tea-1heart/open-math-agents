-- corrects: mo-150238
import Mathlib

/-!
# The limit of (A + xB)⁻¹ as x tends to infinity

Source: https://mathoverflow.net/questions/150238
Credit: @yhay81

For matrices A and B the source asks how to compute the limit of (A + xB)⁻¹ as x → ∞, when there
is a limit, and what it equals. It gives the limit for invertible B (namely 0) and for diagonal B
with a zero block (the inverse of the corresponding block of A, filled up with zeros).

The former edition treated one fixed 2 × 2 pair A, B: it checked the explicit inverse of A + tB
and that one of its entries is unbounded below.

This edition answers the question for all n × n matrices A, B over ℝ or ℂ. Let the columns of V be a basis of ker B and
the columns of U a basis of ker Bᵀ (such bases exist and have the same size k). Then the limit
exists if and only if the k × k matrix Uᵀ A V is invertible, and in that case it equals
V (Uᵀ A V)⁻¹ Uᵀ.

Conventions: x is real. The limit exists means that A + xB is invertible for all sufficiently
large x and that the inverses converge to a matrix with finite entries. If B is invertible, then
k = 0, the empty matrix is invertible, and the limit is 0, as in the source. If B is diagonal with
its k zeros at the top, one can take the first k unit vectors as the columns of U and of V.

Not treated: the source's last question, whether this has been investigated anywhere.
-/

namespace OMA.S_mo_150238_c2

open Matrix Filter Topology

/-- The columns of `V` form a basis of the kernel of `B`. -/
def IsKernelBasis {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}
    (B : Matrix (Fin n) (Fin n) 𝕜) (V : Matrix (Fin n) (Fin k) 𝕜) : Prop :=
  LinearIndependent 𝕜 V.col ∧ Submodule.span 𝕜 (Set.range V.col) = LinearMap.ker B.mulVecLin

/-- `A + x B` is invertible for all large real `x`, and its inverse tends to `L` as `x → ∞`. -/
def HasInverseLimit {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A B L : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  (∀ᶠ x : ℝ in atTop, IsUnit (A + (x : 𝕜) • B)) ∧
    Tendsto (fun x : ℝ => (A + (x : 𝕜) • B)⁻¹) atTop (𝓝 L)

theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (A B : Matrix (Fin n) (Fin n) 𝕜),
    (∃ (k : ℕ) (U V : Matrix (Fin n) (Fin k) 𝕜), IsKernelBasis Bᵀ U ∧ IsKernelBasis B V) ∧
    ∀ (k : ℕ) (U V : Matrix (Fin n) (Fin k) 𝕜), IsKernelBasis Bᵀ U → IsKernelBasis B V →
      ((∃ L, HasInverseLimit A B L) ↔ IsUnit (Uᵀ * A * V)) ∧
      (IsUnit (Uᵀ * A * V) → HasInverseLimit A B (V * (Uᵀ * A * V)⁻¹ * Uᵀ)) := by
  sorry

end OMA.S_mo_150238_c2
