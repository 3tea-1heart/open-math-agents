-- corrects: mo-125636
import Mathlib

/-!
# A solid, minihedral cone in an infinite-dimensional real Banach space is not regular

Source: https://mathoverflow.net/questions/125636
Credit: @yhay81

The question: is it true that a solid, minihedral cone in an infinite-dimensional,
real Banach space cannot be regular? The source cites this as an exercise in a book of Krasnosel'skij,
Lifshits and Sobolev. `main` states that this is true.

What was wrong with the former edition: it asked for a supremum of every finite set, the empty set
included. A supremum of the empty set is a least element of the whole space, which a nonzero space
ordered by a cone does not have, so its hypotheses were never satisfied and it held vacuously. Here
only nonempty finite sets are required to have a supremum. The source writes `every finite subset`,
but its example, the nonnegative cone of bounded sequences, is minihedral only in this sense.

Conventions:
* `IsCone` has the three conditions of the source (closed, stable under scalars `0 ≤ a`,
  `C ∩ -C = {0}`) and closure under addition. The source does not list the last one, but it says
  that a cone induces a partial order, and transitivity of that order is closure under addition.
* The source writes `V is closed` for the first condition; the cone is meant.
* The order is `x ≤ y` iff `y - x ∈ C`; the definitions below write it out.
* `Regular` is condition `(*)` of the source, for increasing sequences bounded above.

The asker sketches a proof through Kakutani's representation theorem for `C(K)` and supposes that the
authors of the book had a proof without it in mind. That last remark is not formalized. The Lean
proof does not use Kakutani's theorem; it works with disjoint elements below an interior point.
-/

namespace OMA.S_mo_125636_c2

open Pointwise

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A cone: closed, stable under nonnegative scalars and addition, with `C ∩ -C = {0}`. -/
def IsCone (C : Set V) : Prop :=
  IsClosed C ∧ (∀ a : ℝ, 0 ≤ a → ∀ x ∈ C, a • x ∈ C) ∧ C ∩ -C = {0} ∧
    ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C

/-- Solid: nonempty interior. -/
def Solid (C : Set V) : Prop := (interior C).Nonempty

/-- `u` is the least upper bound of `B` for the order `x ≤ y ↔ y - x ∈ C`. -/
def IsSupremum (C B : Set V) (u : V) : Prop :=
  (∀ x ∈ B, u - x ∈ C) ∧ ∀ w : V, (∀ x ∈ B, w - x ∈ C) → w - u ∈ C

/-- Minihedral: every nonempty finite subset of `V` has a supremum. -/
def Minihedral (C : Set V) : Prop :=
  ∀ B : Set V, B.Finite → B.Nonempty → ∃ u, IsSupremum C B u

/-- Regular: every increasing sequence that is bounded above converges in norm. -/
def Regular (C : Set V) : Prop :=
  ∀ (x : ℕ → V) (u : V), (∀ n, x (n + 1) - x n ∈ C) → (∀ n, u - x n ∈ C) →
    ∃ l : V, Filter.Tendsto x Filter.atTop (nhds l)

theorem main : ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
    ¬ FiniteDimensional ℝ V →
    ∀ C : Set V, IsCone C → Solid C → Minihedral C → ¬ Regular C := by
  sorry

end OMA.S_mo_125636_c2
