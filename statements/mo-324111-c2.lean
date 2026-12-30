-- corrects: mo-324111
import Mathlib

/-!
# Is every complex finite-dimensional semisimple Hopf algebra a Kac algebra?

Source: https://mathoverflow.net/questions/324111
Formalization: AI-generated, corrected version.
Credit: the original statement names no author; corrected version by the Left to Solve team.

Question: let `H` be a finite-dimensional semisimple Hopf algebra over `ℂ`. Is there always a Kac
algebra `K` isomorphic to `H` as a Hopf algebra? A Kac algebra is a complex finite-dimensional Hopf
algebra with a C⋆-algebra structure for which the comultiplication is a ⋆-homomorphism.
Equivalently: does `H` itself carry such a C⋆-structure (transport it along the isomorphism)?

What changed. The original asked only for a star (conjugate-linear involutive anti-automorphism)
making the comultiplication a ⋆-homomorphism, and claimed that in finite dimension any such star
gives a C⋆-structure. That is false: `ℂ[ℤ/3]` with `g⋆ = g` is compatible with the
comultiplication but swaps two minimal idempotents `e, f`, so `e⋆e = fe = 0`; no C⋆-norm exists.
The positivity is now required, in the finite-dimensional form: a faithful unital ⋆-representation
on `ℂⁿ`, i.e. an injective algebra map `φ : H → Mₙ(ℂ)` with `φ (a⋆) = (φ a)ᴴ`. A finite-dimensional
⋆-algebra has a C⋆-norm exactly when such a `φ` exists (a finite-dimensional C⋆-algebra is
⋆-isomorphic to a direct sum of full matrix algebras, which embeds block-diagonally; conversely the
operator norm pulls back along `φ`), so this is the Kac condition.
-/

open Bialgebra

namespace OMA.S_mo_324111_c2

/-- A C⋆-structure on a complex finite-dimensional Hopf algebra for which the comultiplication is a
star-homomorphism: a star, compatible with the comultiplication, that is realised by the
conjugate transpose under a faithful representation on some `ℂⁿ`. -/
structure KacStructure (H : Type) [Semiring H] [HopfAlgebra ℂ H] where
  starRing : StarRing H
  starModule : StarModule ℂ H
  comul_star :
    letI := starRing
    letI := starModule
    ∀ a : H, comulAlgHom ℂ H (star a) = star (comulAlgHom ℂ H a)
  faithful_star_rep :
    letI := starRing
    ∃ (n : ℕ) (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ),
      Function.Injective φ ∧ ∀ a : H, φ (star a) = (φ a).conjTranspose

theorem main :
    ∀ (H : Type) [Ring H] [HopfAlgebra ℂ H]
      [Module.Finite ℂ H] [IsSemisimpleRing H],
      Nonempty (KacStructure H) := by
  sorry

end OMA.S_mo_324111_c2
