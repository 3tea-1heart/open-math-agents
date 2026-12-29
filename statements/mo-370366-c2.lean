-- corrects: mo-370366
import Mathlib

/-!
# Which representations of a complete quiver are isomorphic to the 1-representation?

Source: https://mathoverflow.net/questions/370366
Credit: @yhay81

The source calls a quiver complete if it has no loops and for every arrow the opposite arrow is
also an arrow. A 1-representation has the same space at every vertex and the identity map on every
arrow. The source asks how to find the isomorphism class of the 1-representation, how to find
whether a given representation belongs to this class, and whether the elements of the class have a
combinatorial description.

The theorem treats these three questions together, for every complete quiver `Q`, every field `K`
and every representation `R`. For the 1-representation with space `W`, the following are equivalent:
(1) `R` is isomorphic to it;
(2) every space of `R` has the dimension of `W`, and the composite of the maps of `R` along every
closed directed path is the identity;
(3) the same as (2), but only for the simple directed cycles, which are finitely many if `Q` is
finite.

The former edition states only the case of two vertices with one arrow in each direction, and there
only for representations with the same space at both vertices.

Conventions: a representation is a functor from Mathlib's path category `Paths Q` to `K`-modules,
which is the same as a space for each vertex and a linear map for each arrow; `R.map p` is the
composite along the path `p`. The 1-representation is then the constant functor. Isomorphism is
isomorphism of functors, that is, a family of linear isomorphisms commuting with the arrow maps.
The quiver may be infinite and may have several arrows between two vertices, and the spaces may be
infinite-dimensional (dimension is the cardinal `Module.rank`). A simple cycle may start at any of
its vertices, and going along an arrow and back along an opposite arrow is a simple cycle.

The question has no answer on the source page. A comment by Mike Pierce there notes that a
1-representation is determined by its dimension vector, whose entries are all equal.

Not treated: the fourth question of the source, whether this class is of particular importance in
the theory of finite quivers.
-/

namespace OMA.S_mo_370366_c2

open CategoryTheory

universe u v w x

/-- A complete quiver: no loops, and every arrow has an opposite arrow. -/
def IsComplete (Q : Type v) [Quiver.{x} Q] : Prop :=
  (∀ i : Q, IsEmpty (i ⟶ i)) ∧ ∀ i j : Q, Nonempty (i ⟶ j) → Nonempty (j ⟶ i)

/-- The 1-representation of `Q` with space `W`: the space `W` at every vertex and the identity
map on every arrow. -/
abbrev oneRep (K : Type u) [Field K] (Q : Type v) [Quiver.{x} Q] (W : ModuleCat.{w} K) :
    Paths Q ⥤ ModuleCat.{w} K :=
  (Functor.const (Paths Q)).obj W

/-- A closed directed path is a simple cycle if it has positive length and visits no vertex twice,
except that its last vertex is its first. -/
def IsSimpleCycle {Q : Type v} [Quiver.{x} Q] {i : Q} (p : Quiver.Path i i) : Prop :=
  0 < p.length ∧ p.vertices.tail.Nodup

theorem main : ∀ (K : Type u) [Field K] (Q : Type v) [Quiver.{x} Q], IsComplete Q →
    ∀ (W : ModuleCat.{w} K) (R : Paths Q ⥤ ModuleCat.{w} K),
      List.TFAE [
        Nonempty (R ≅ oneRep K Q W),
        (∀ i : Q, Module.rank K (R.obj i) = Module.rank K W) ∧
          ∀ (i : Q) (p : Quiver.Path i i), R.map p = 𝟙 (R.obj i),
        (∀ i : Q, Module.rank K (R.obj i) = Module.rank K W) ∧
          ∀ (i : Q) (p : Quiver.Path i i), IsSimpleCycle p → R.map p = 𝟙 (R.obj i)] := by
  sorry

end OMA.S_mo_370366_c2
