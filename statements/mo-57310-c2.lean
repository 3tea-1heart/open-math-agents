-- corrects: mo-57310
import Mathlib

/-!
# The quotients of the (2,4,4) triangle group

Source: https://mathoverflow.net/questions/57310
Credit: @yhay81

The source defines the (p,q,r) triangle group by the presentation [a, b | a^p = b^q = (ab)^r = 1]
and asks for a classification of the (infinite) quotients of the (2,4,4) triangle group. The former
edition exhibits one infinite quotient and, as its docstring says, gives no classification.

A quotient is given by its kernel, a normal subgroup N. The theorem has two parts.
1. The infinite quotients: the quotient by N is infinite if and only if N is trivial. So the group
   is infinite, and its only infinite quotient is the group itself.
2. All quotients, in case the parentheses around `infinite` are meant to include the finite ones:
   put x = ab² and y = bab. Every N is the normal closure of exactly one of the following sets:
   the set of all x^m y^n with m + ni in I, for an ideal I of the Gaussian integers; or one of the
   eight sets listed in `extraRelators`.
Different kernels may have isomorphic quotient groups; the theorem classifies the kernels.

In a comment under the question, HJRW notes that the group has a normal subgroup of index 8
isomorphic to ℤ², so that every quotient has a normal subgroup of index at most 8 that is a quotient
of ℤ².
-/

namespace OMA.S_mo_57310_c2

/-- The (p,q,r) triangle group [a, b | a^p = b^q = (ab)^r = 1]; a is generator 0, b is generator 1. -/
abbrev TriangleGroup (p q r : ℕ) : Type :=
  PresentedGroup ({FreeGroup.of 0 ^ p, FreeGroup.of 1 ^ q,
    (FreeGroup.of 0 * FreeGroup.of 1) ^ r} : Set (FreeGroup (Fin 2)))

/-- The generator a of the (2,4,4) triangle group. -/
def a : TriangleGroup 2 4 4 := PresentedGroup.of 0

/-- The generator b of the (2,4,4) triangle group. -/
def b : TriangleGroup 2 4 4 := PresentedGroup.of 1

/-- Eight sets of additional relators. -/
def extraRelators : Fin 8 → Set (TriangleGroup 2 4 4) :=
  ![{b ^ 2}, {(a * b) ^ 2}, {a}, {b ^ 2, a * b * a⁻¹ * b⁻¹}, {a, b ^ 2}, {b}, {a * b}, {a, b}]

/-- The sets of additional relators: one for each ideal of the Gaussian integers, and eight more. -/
def relators : Ideal GaussianInt ⊕ Fin 8 → Set (TriangleGroup 2 4 4)
  | .inl I => {g | ∃ z ∈ I, g = (a * b ^ 2) ^ z.re * (b * a * b) ^ z.im}
  | .inr j => extraRelators j

theorem main :
    (∀ (N : Subgroup (TriangleGroup 2 4 4)) [N.Normal],
      Infinite (TriangleGroup 2 4 4 ⧸ N) ↔ N = ⊥) ∧
    (∀ (N : Subgroup (TriangleGroup 2 4 4)) [N.Normal],
      ∃! k : Ideal GaussianInt ⊕ Fin 8, N = Subgroup.normalClosure (relators k)) := by
  sorry

end OMA.S_mo_57310_c2
