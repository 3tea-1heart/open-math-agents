-- corrects: mo-125540
import Mathlib

/-!
# A Lindelöf scattered P-space that is not pseudoradial

Source: https://mathoverflow.net/questions/125540
Credit: @romius

The main question: is there a Lindelöf scattered P-space which is not pseudoradial?

What changed: the original statement joined this with the two stronger questions of the source. An
example for the main question alone would not have proved it.

## Conventions

* The space is Hausdorff. The source does not say it, but its context (compactifications) uses it.
* Scattered: every nonempty subset has a relatively isolated point. P-space: every `G_δ` set is
  open.
* Pseudoradial: every set that is not closed contains a well-ordered net that converges to a point
  outside it. The net is indexed by a nonempty ordinal.
* The negation of `main` says that every such space is pseudoradial.

## Not covered

The stronger questions 2 (compact scattered spaces) and 3 (well-founded families of sets).
-/

namespace OMA.S_mo_125540_c2

universe u

open Filter
open scoped Topology

/-- Each nonempty subspace has a relatively isolated point. -/
def Scattered (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ s : Set X, s.Nonempty → ∃ x ∈ s, ∃ U : Set X, IsOpen U ∧ U ∩ s = {x}

/-- Countable intersections of opens are open. -/
def IsPSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsGδ U → IsOpen U

/-- A nonempty well-ordered net from each nonclosed set converges outside it. -/
def Pseudoradial (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ s : Set X, ¬ IsClosed s → ∃ (p : X) (_ : p ∉ s) (o : Ordinal.{u}),
    Nonempty o.ToType ∧ ∃ f : o.ToType → s,
      Tendsto (fun i => (f i : X)) atTop (𝓝 p)

/-- There is a Hausdorff Lindelöf scattered P-space which is not pseudoradial. -/
theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T2Space X ∧ LindelofSpace X ∧ Scattered X ∧ IsPSpace X ∧ ¬ Pseudoradial X := by
  sorry

end OMA.S_mo_125540_c2
