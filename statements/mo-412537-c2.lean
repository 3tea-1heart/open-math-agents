-- corrects: mo-412537
import Mathlib

/-!
# Subgroups of `O₃` that are the symmetry groups of compact subsets of `ℝ³`

Source: https://mathoverflow.net/questions/412537
Credit: @yhay81

Question: is there a classification theorem for the subgroups of `O₃` that are the symmetry
groups of compact subsets of `ℝ³`?

The former edition stated only a remark from the comments (a set invariant under `SO₃` is
invariant under `O₃`). This edition states the classification. A subgroup `G` of `O₃` is the
symmetry group of a compact subset of `ℝ³` if and only if

* `G` is finite (every finite subgroup occurs), or
* `G` is the whole group `O₃`, or
* `G` is the stabiliser of a unit vector `v` (all symmetries of a right circular cone
  with axis `v`), or
* `G` is the stabiliser of the pair `{v, -v}` for a unit vector `v` (all symmetries of a
  right circular cylinder with axis `v` centred at the origin).

Conventions. `O₃` is the group of linear isometries of `ℝ³` onto itself. The symmetry group of `K`
is read in two ways, and the classification is the same for both: the group of all isometries `f` of
the space `ℝ³` with `f(K) = K` (then it is required that this group is `G`, so that it fixes the
origin), or the group of all `A` in `O₃` with `A(K) = K`. The finite subgroups of `O₃` are not listed
again: the source regards that part as settled by a known table of the finite groups of isometries.

Comments under the question propose taking the orbit of a small finite set for the finite subgroups,
and note that a set invariant under the rotations about an axis also has mirror symmetries. The proof
uses both ideas.
-/

namespace OMA.S_mo_412537_c2

/-- Euclidean 3-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The orthogonal group `O₃`: linear isometries of `ℝ³` onto itself, under composition. -/
abbrev O3 : Type := E3 ≃ₗᵢ[ℝ] E3

/-- `G` is the group of all isometries of the space `ℝ³` that preserve some compact set `K`. -/
def IsSymmetryGroupOfCompact (G : Subgroup O3) : Prop :=
  ∃ K : Set E3, IsCompact K ∧ ∀ f : E3 ≃ᵢ E3, f '' K = K ↔ ∃ A ∈ G, ∀ x, f x = A x

/-- `G` is the group of all elements of `O₃` that preserve some compact set `K`. -/
def IsOrthogonalSymmetryGroupOfCompact (G : Subgroup O3) : Prop :=
  ∃ K : Set E3, IsCompact K ∧ ∀ A : O3, A '' K = K ↔ A ∈ G

/-- Classification of the subgroups of `O₃` that are symmetry groups of compact subsets of `ℝ³`. -/
theorem main : ∀ G : Subgroup O3,
    [IsSymmetryGroupOfCompact G,
      IsOrthogonalSymmetryGroupOfCompact G,
      (G : Set O3).Finite ∨ G = ⊤ ∨
        ∃ v : E3, ‖v‖ = 1 ∧
          ((∀ A : O3, A ∈ G ↔ A v = v) ∨ (∀ A : O3, A ∈ G ↔ (A v = v ∨ A v = -v)))].TFAE := by
  sorry

end OMA.S_mo_412537_c2
