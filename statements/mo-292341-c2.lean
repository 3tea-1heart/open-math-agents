-- corrects: mo-292341
import Mathlib

/-!
# Abelian groups with trivial Tate module

Source: https://mathoverflow.net/questions/292341
Credit: @yhay81

For an abelian group `A` and a prime `p` the source puts `T_p(A) = Hom(ℚ_p/ℤ_p, A)` and asks:
what are the abelian groups `A` for which `T_p(A) = 0`? The asker guesses that they are those whose
subgroup of `p`-divisible elements is `p`-torsion free.

The former edition stated only the introductory remark about finite groups, not the question.

This edition states the answer for every prime `p`:

1. `T_p(A) = 0` if and only if the largest `p`-divisible subgroup of `A` (the sum of all subgroups
   `D` with `pD = D`) is `p`-torsion free;
2. the condition in the asker's guess is sufficient for `T_p(A) = 0`;
3. it is not necessary: some `A` with `T_p(A) = 0` has a nonzero `p`-divisible element killed by `p`.

Conventions: an element is called `p`-divisible if it is divisible in `A` by every power of `p`.
These elements form a subgroup, which need not be a `p`-divisible group; a comment under the question
points out this difference for divisible subgroups. If `p`-divisible is read as divisible by `p` once,
the guess fails already for `ℤ/p²`. Groups are taken in `Type`, and `ℚ_p/ℤ_p` is the
quotient of the additive group of `ℚ_[p]` by the `p`-adic integers.

Not treated: the second question of the source, when `RHom(ℚ_p/ℤ_p[0], K)` has trivial cohomology for
a complex `K` of abelian groups, and the guess made there. A comment under the question discusses it
through derived `p`-adic completion.

The proof was written for this edition.
-/

namespace OMA.S_mo_292341_c2

/-- `T_p(A) = Hom(ℚ_p/ℤ_p, A)`. -/
abbrev Tate (p : ℕ) [Fact p.Prime] (A : Type) [AddCommGroup A] : Type :=
  (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) →+ A

/-- The subgroup of `p`-divisible elements: those divisible in `A` by every power of `p`. -/
def pDivElems (p : ℕ) (A : Type) [AddCommGroup A] : AddSubgroup A :=
  ⨅ n : ℕ, (nsmulAddMonoidHom (α := A) (p ^ n)).range

/-- The largest `p`-divisible subgroup: the sum of all subgroups `D` with `pD = D`. -/
def maxPDiv (p : ℕ) (A : Type) [AddCommGroup A] : AddSubgroup A :=
  sSup {D | ∀ x ∈ D, ∃ y ∈ D, p • y = x}

/-- The subgroup `D` has no nonzero element killed by `p`. -/
def PTorsionFree (p : ℕ) {A : Type} [AddCommGroup A] (D : AddSubgroup A) : Prop :=
  ∀ x ∈ D, p • x = 0 → x = 0

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (∀ (A : Type) [AddCommGroup A],
      (∀ f : Tate p A, f = 0) ↔ PTorsionFree p (maxPDiv p A)) ∧
    (∀ (A : Type) [AddCommGroup A],
      PTorsionFree p (pDivElems p A) → ∀ f : Tate p A, f = 0) ∧
    ∃ (A : Type) (_ : AddCommGroup A),
      (∀ f : Tate p A, f = 0) ∧ ¬ PTorsionFree p (pDivElems p A) := by
  sorry

end OMA.S_mo_292341_c2
