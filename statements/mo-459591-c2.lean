-- corrects: mo-459591
import Mathlib

/-!
# Is the test function topology a Mackey topology?

Source: https://mathoverflow.net/questions/459591 (asked by Jon)
Credit: @yhay81

The question: is the canonical LF topology on `C_c^∞(ℝ^d)` equal to the Mackey topology induced by
the space of distributions? `main` states that it is, for every `d`.

As the source puts it, the Mackey topology on `X` for a chosen dual `X'` is the strongest topology
whose continuous dual is `X'`; in a comment the asker makes this precise as the strongest locally
convex topology consistent with the duality. `IsMackeyTopology` says exactly this: the topology is
itself locally convex with dual `X'`, and it is finer than every other such topology.

What is corrected: in the former edition the compared topology `t` was a bound variable of class
type, so Lean used `t` itself wherever the LF topology was meant, and the statement reduced to
`t ≤ t`. Here the LF topology and the distributions are named definitions, fixed before any other
topology is introduced.

Conventions:
* Test functions and functionals are complex valued, and functionals are complex linear.
* `lfTopology d` is Mathlib's canonical LF topology on test functions, on the open set `ℝ^d`: the
  finest locally convex topology for which the inclusions of the spaces of smooth functions
  supported in a fixed compact set are continuous. (The source describes this topology by
  convergence of nets; terceira's comment says that this description is right only for sequences.)
* In Mathlib's order on topologies, `t ≤ t'` means that `t` is finer than `t'`, so the strongest
  topology of a set is its least element.

The positive answer is given in the comments by terceira: the space of test functions is barrelled,
and barrelled spaces carry the Mackey topology.
-/

namespace OMA.S_mo_459591_c2

open scoped Distributions

/-- `t` is a locally convex vector space topology on the complex vector space `X` whose continuous
linear functionals are exactly the members of `D`. -/
def IsConsistent {X : Type} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    (D : Set (X →ₗ[ℂ] ℂ)) (t : TopologicalSpace X) : Prop :=
  @IsTopologicalAddGroup X t _ ∧ @ContinuousSMul ℂ X _ _ t ∧ @LocallyConvexSpace ℝ X _ _ _ _ t ∧
    ∀ Λ : X →ₗ[ℂ] ℂ, @Continuous X ℂ t _ Λ ↔ Λ ∈ D

/-- `τ` is the Mackey topology on `X` for the dual `D`: the strongest locally convex topology whose
continuous dual is `D`. -/
def IsMackeyTopology {X : Type} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    (D : Set (X →ₗ[ℂ] ℂ)) (τ : TopologicalSpace X) : Prop :=
  IsLeast {t : TopologicalSpace X | IsConsistent D t} τ

/-- The space `C_c^∞(ℝ^d)` of complex valued test functions. -/
abbrev TestSpace (d : ℕ) : Type :=
  𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))), ℂ)

/-- The canonical LF topology on `C_c^∞(ℝ^d)`. -/
noncomputable def lfTopology (d : ℕ) : TopologicalSpace (TestSpace d) :=
  TestFunction.topologicalSpace (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℂ ⊤

/-- The distributions on `ℝ^d`: the linear functionals on `C_c^∞(ℝ^d)` that are continuous for the
canonical LF topology. -/
def distributions (d : ℕ) : Set (TestSpace d →ₗ[ℂ] ℂ) :=
  {Λ | @Continuous (TestSpace d) ℂ (lfTopology d) _ Λ}

theorem main : ∀ d : ℕ, IsMackeyTopology (distributions d) (lfTopology d) := by
  sorry

end OMA.S_mo_459591_c2
