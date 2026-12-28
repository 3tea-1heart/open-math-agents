-- corrects: mo-263337
import Mathlib

/-!
# First isomorphism theorem for maps between Hilbert modules

Source: https://mathoverflow.net/questions/263337
Credit: @yhay81

The source asks whether, for a bounded C(X)-linear map T between Hilbert modules H, K over C(X), with X
compact Hausdorff, such that ran T is a Hilbert module, ran T is isomorphic to the Hilbert module H / ker T.
In a comment the asker says that isomorphism means a continuous isomorphism of C(X)-modules.

The edition states the positive answer in this sense, in two parts.
* The map sending the class of x to T x is a C(X)-linear bijection from H / ker T onto ran T which is
  continuous in both directions. Here H / ker T has the quotient norm and ran T has the norm of K.
* H / ker T is a Hilbert module: it has a C(X)-valued inner product whose norm is equivalent to the
  quotient norm. It is complete for this norm, as it is complete for the quotient norm.

The former edition put the norm of ran T on H / ker T by transport along the algebraic bijection and did
not relate it to the quotient norm, so that the boundedness of T played no role.

Conventions. Hilbert modules are complete `CStarModule`s, and complex scalars act as constant functions.
The submodule ran T has the inner product of K, so it is a Hilbert module exactly when it is complete, and
this is the hypothesis. T is not assumed to be adjointable. In the second part the quotient norm itself is
not claimed to come from an inner product. An isomorphism that preserves given inner products is not
treated.

In a comment Simon Henry states the isomorphism at the level of Banach C(X)-modules and warns that
H / ker T can fail to be a Hilbert module. This does not conflict with the second part: ran T is assumed
to be a Hilbert module, its inner product is carried over to H / ker T along the induced bijection, and
the resulting norm is equivalent to the quotient norm but need not be equal to it. The answer by Matthew
Daws treats adjointable T with closed range, where ker T is complemented by a theorem of Mishchenko. No
complement of ker T is claimed or needed here. The proof uses the open mapping theorem.
-/

namespace OMA.S_mo_263337_c2

open scoped ComplexOrder

theorem main : ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {H K : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [Module C(X, ℂ) H] [IsScalarTower ℂ C(X, ℂ) H]
    [CStarModule C(X, ℂ) H] [CompleteSpace H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [Module C(X, ℂ) K] [IsScalarTower ℂ C(X, ℂ) K]
    [CStarModule C(X, ℂ) K] [CompleteSpace K]
    (T : H →L[C(X, ℂ)] K), CompleteSpace T.range →
    (∃ e : (H ⧸ T.ker) ≃L[C(X, ℂ)] T.range,
      ∀ x : H, (e (Submodule.Quotient.mk x) : K) = T x) ∧
    (∃ (N : H ⧸ T.ker → ℝ)
      (_ : letI : Norm (H ⧸ T.ker) := ⟨N⟩; CStarModule C(X, ℂ) (H ⧸ T.ker)) (a b : ℝ),
      0 < a ∧ 0 < b ∧ ∀ q : H ⧸ T.ker, a * ‖q‖ ≤ N q ∧ N q ≤ b * ‖q‖) := by
  sorry

end OMA.S_mo_263337_c2
