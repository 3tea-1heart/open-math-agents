-- corrects: mo-64517
import Mathlib

/-!
# Faithful finite group actions on connected spaces and germs at a point

Source: https://mathoverflow.net/questions/64517
Credit: @yhay81

Let a finite group `G` act faithfully by homeomorphisms on a topological space `X`, and let `x` be
a point of `X`. The source asks whether the map from the isotropy group `G_x` to the group of germs
at `x` of locally defined homeomorphisms is a monomorphism, which it states to be the case in the
smooth setting. The asker guesses that the answer is no for general topological spaces and asks for a
counterexample. The theorem below says that the answer is no, even if `X` is required to be
compact, metrizable, connected and locally path connected.

The former edition did not require `X` to be connected, so a discrete space, where the germ of a
map at `x` only records the image of `x`, was enough to settle it. That degenerate case is excluded
here.

Conventions: the action is by homeomorphisms because every `g` acts continuously and so does its
inverse. The germ of `g` at `x` is its germ as a map `X → X` along the neighbourhood filter of `x`;
two local homeomorphisms at `x` have the same germ exactly when they agree near `x`.

In a comment under the question Ryan Budney answers no and proposes a wedge of circles with several
wedge points, where an involution fixes a neighbourhood of a point and flips some of the circles.
The proof uses the same idea on a cross formed by two segments.

Not treated: the case where `X` is a connected topological manifold, for which Ryan Budney suspects
in another comment that the answer is yes.
-/

namespace OMA.S_mo_64517_c2

/-- The map from the isotropy group of `x` to germs at `x`, sending `g` to the germ of `y ↦ g • y`. -/
def isotropyToGerm (G : Type) {X : Type} [Group G] [TopologicalSpace X] [MulAction G X] (x : X) :
    MulAction.stabilizer G x → (nhds x).Germ X :=
  fun g => ((fun y : X => (g : G) • y : X → X) : (nhds x).Germ X)

theorem main : ¬ ∀ (G X : Type) [Group G] [Finite G] [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [FaithfulSMul G X] (x : X),
    Function.Injective (isotropyToGerm G x) := by
  sorry

end OMA.S_mo_64517_c2
