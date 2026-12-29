-- corrects: mo-441200
import Mathlib

/-!
# Combinatorial bases of simple Lie algebras

Source: https://mathoverflow.net/questions/441200
Credit: @yhay81

The source asks: do any other (semi)simple Lie algebras have bases x_1, ..., x_n with the property
that each [x_i, x_j] is either some ± x_k or zero? The section headed Later records, after Peter Wu,
that every so_n has such a basis, and says that only this first question, for algebras different
from these, remains unanswered. The base field is ℂ, as in the examples of the source.

This edition states the positive answer: there is a simple finite-dimensional complex Lie algebra
that is not isomorphic to so_n for any n and that has a basis of the required kind. Simple is taken
rather than semisimple, because a direct sum of algebras so_n has such a basis as well, the union of
the bases of the summands.

The former edition stated only the example so_6(ℂ), with its 20 triples, which the source already
gives. The proof uses sl_3(ℂ), the algebra that LSpice asks about in a comment, with a basis of
multiples of products of the 3 x 3 shift and clock matrices.

Conventions: so_n is Mathlib's Lie algebra of complex skew-symmetric n x n matrices; simple is
Mathlib's `LieAlgebra.IsSimple` (not abelian, and no ideals except 0 and the whole algebra).

Not treated: a determination of all simple Lie algebras with such a basis, and the further questions
of the source about a name for the system of 20 triples and about its construction from a geometric
object such as the icosahedron.
-/

namespace OMA.S_mo_441200_c2

/-- `L` has a finite basis such that the bracket of any two basis elements is zero, a basis element,
or the negative of a basis element. -/
def HasSignedBasis (L : Type) [LieRing L] [LieAlgebra ℂ L] : Prop :=
  ∃ (n : ℕ) (x : Module.Basis (Fin n) ℂ L),
    ∀ i j, ⁅x i, x j⁆ = 0 ∨ ∃ k, ⁅x i, x j⁆ = x k ∨ ⁅x i, x j⁆ = -x k

theorem main : ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℂ L),
    Module.Finite ℂ L ∧ LieAlgebra.IsSimple ℂ L ∧
    (∀ n : ℕ, IsEmpty (L ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so (Fin n) ℂ)) ∧
    HasSignedBasis L := by
  sorry

end OMA.S_mo_441200_c2
