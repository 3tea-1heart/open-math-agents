-- corrects: mo-438471
import Mathlib

/-!
# The homotopy type of `GL(2n, ℝ) / Sp(2n, ℝ)`

Source: https://mathoverflow.net/questions/438471
Credit: @yhay81

The question: what is the homotopy type of `GL(2n, ℝ) / Sp(2n)`, the space of (linear) symplectic
structures on `ℝ^{2n}`? The asker confirms in a comment that `Sp(2n)` means `Sp(2n, ℝ)`.

The answer stated here, for every `n`, is the one given in a comment by the user mme: it is
homotopy equivalent to `O(2n) / U(n)`. The statement says moreover that the map
`O(2n) / U(n) → GL(2n, ℝ) / Sp(2n, ℝ)` induced by the inclusion `O(2n) ⊆ GL(2n, ℝ)` is a homotopy
equivalence.

The former edition treated only the case `n = 1`, through skew-symmetric `2 × 2` matrices, and
contained neither the quotient space nor a homotopy equivalence.

Conventions. Matrices are indexed by `Fin n ⊕ Fin n`, a set with `2n` elements. `Sp(2n, ℝ)` is
Mathlib's `Matrix.symplecticGroup (Fin n) ℝ`, the matrices `A` with `A J Aᵀ = J`, seen as a subgroup
of `GL(2n, ℝ)`. `U(n)` is the image in `O(2n)` of the group of unitary complex `n × n` matrices under
`X + iY ↦ [[X, -Y], [Y, X]]`. Both quotients are spaces of left cosets with the quotient topology.
The case `n = 0`, where both spaces are points, is harmless and included.

The question has no other part. Further remarks in the comments (components and homotopy groups of
`O(2n) / U(n)`, its identification for small `n`) are not treated.
-/

namespace OMA.S_mo_438471_c2

open Matrix

/-- The real `2n × 2n` matrix `[[X, -Y], [Y, X]]` of the complex `n × n` matrix `X + iY`. -/
def realify {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks (A.map Complex.re) (-(A.map Complex.im)) (A.map Complex.im) (A.map Complex.re)

/-- `U(n)` as a subgroup of `O(2n)`: the orthogonal matrices of the form `realify u` with `u`
unitary. -/
def unitarySubgroup (n : ℕ) : Subgroup (orthogonalGroup (Fin n ⊕ Fin n) ℝ) where
  carrier := {k | ∃ u ∈ unitaryGroup (Fin n) ℂ, k.1 = realify u}
  one_mem' := ⟨1, one_mem _, by
    ext (i | i) (j | j) <;> simp [realify, Matrix.one_apply, apply_ite]⟩
  mul_mem' := by
    rintro a b ⟨u, hu, hau⟩ ⟨v, hv, hbv⟩
    refine ⟨u * v, mul_mem hu hv, ?_⟩
    change a.1 * b.1 = _
    rw [hau, hbv]
    ext (i | i) (j | j) <;>
      simp [realify, Matrix.mul_apply, Finset.sum_add_distrib, sub_eq_add_neg, add_comm]
  inv_mem' := by
    rintro a ⟨u, hu, hau⟩
    refine ⟨star u, Unitary.star_mem hu, ?_⟩
    change star a.1 = _
    rw [hau]
    ext (i | i) (j | j) <;> simp [realify, Matrix.star_apply]

/-- `Sp(2n, ℝ)` as a subgroup of `GL(2n, ℝ)`. -/
abbrev symplecticSubgroup (n : ℕ) : Subgroup (GL (Fin n ⊕ Fin n) ℝ) :=
  (symplecticGroup (Fin n) ℝ).units

open scoped ContinuousMap in
/-- The inclusion `O(2n) ⊆ GL(2n, ℝ)` induces a homotopy equivalence
`O(2n) / U(n) ≃ₕ GL(2n, ℝ) / Sp(2n, ℝ)`. -/
theorem main : ∀ n : ℕ,
    ∃ e : (orthogonalGroup (Fin n ⊕ Fin n) ℝ ⧸ unitarySubgroup n) ≃ₕ
        (GL (Fin n ⊕ Fin n) ℝ ⧸ symplecticSubgroup n),
      ∀ k : orthogonalGroup (Fin n ⊕ Fin n) ℝ,
        e (QuotientGroup.mk k) = QuotientGroup.mk (Unitary.toUnits k) := by
  sorry

end OMA.S_mo_438471_c2
