-- corrects: mo-234537
import Mathlib

/-!
# Convex sequential vector topologies that are not sequential

Source: https://mathoverflow.net/questions/234537
Credit: @yhay81

The source calls a vector topology on `X` convex sequential if every convex sequentially closed
subset of `X` is closed. It then asks: (1) is there a convex sequential topology that is not
sequential? (2) can this happen on a topological vector space on which all linear functionals are
continuous?

The first part of `main` states question (2) with the answer yes; the same space answers
question (1). The second part states the example that the asker, red_alert, gives in the EDIT of the
question: if `X` has countably infinite dimension, then the weak topology of the duality between `X`
and its algebraic dual is convex sequential but not sequential.
The source gives this example without a proof.

The former edition said that a topology is convex sequential if and only if the closure of a convex
hull is reached by iterated limits of sequences. That is a rewording of the definition; it did not
treat questions (1) and (2).

Not treated here: the general question of the source, whether there is some description of the class
of convex sequential topologies. The asker calls this the main question and writes that it is not solved.

Conventions: vector spaces are real, the topology is not assumed to be Hausdorff,
`SequentialSpace` is Mathlib's notion (every sequentially closed set is closed), and
`WeakBilin (Module.Dual.eval ℝ X)` is `X` with the coarsest topology for which all linear
functionals on `X` are continuous.
-/

namespace OMA.S_mo_234537_c2

/-- Every convex sequentially closed subset is closed. -/
def ConvexSequential (X : Type*) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] : Prop :=
  ∀ s : Set X, Convex ℝ s → IsSeqClosed s → IsClosed s

theorem main :
    (∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℝ X) (_ : TopologicalSpace X)
      (_ : IsTopologicalAddGroup X) (_ : ContinuousSMul ℝ X),
      (∀ f : X →ₗ[ℝ] ℝ, Continuous f) ∧ ConvexSequential X ∧ ¬ SequentialSpace X) ∧
    (∀ (X : Type*) [AddCommGroup X] [Module ℝ X], Module.rank ℝ X = Cardinal.aleph0 →
      ConvexSequential (WeakBilin (Module.Dual.eval ℝ X)) ∧
      ¬ SequentialSpace (WeakBilin (Module.Dual.eval ℝ X))) := by
  sorry

end OMA.S_mo_234537_c2
