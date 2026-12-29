import Mathlib.Init

namespace OMA.S_mo_12667

/-- Complement of a simple graph represented by a symmetric, irreflexive relation. -/
def graphCompl {V : Type*} (adj : V → V → Prop) (u v : V) : Prop :=
  u ≠ v ∧ ¬ adj u v

/-- Reachability in at most `k` steps. -/
def DistLe {V : Type*} (adj : V → V → Prop) : Nat → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => u = v ∨ ∃ w, adj u w ∧ DistLe adj k w v

/-- Taking the complement of a simple graph is an involution, and if a simple graph `G`
has two vertices `x, y` at distance `> 3`, then its complement has diameter at most `2`. -/
theorem main : ∀ {V : Type*} (adj : V → V → Prop)
    (hirr : ∀ u, ¬ adj u u) (hsym : ∀ u v, adj u v → adj v u),
    (∀ u v, graphCompl (graphCompl adj) u v ↔ adj u v) ∧
    (∀ x y : V, ¬ DistLe adj 3 x y →
      ∀ u v : V, DistLe (graphCompl adj) 2 u v) := by
  sorry

end OMA.S_mo_12667
