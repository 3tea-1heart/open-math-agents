import FormalConjectures.Wikipedia.LeinsterGroup

-- Reduction LeinsterGroup.infinitely_many_leinster_groups.R3 of Conjecture
-- Credit: @adavidzh

namespace OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R3
open LeinsterGroup
open scoped Classical in

/-- First half. -/
def H1 : Prop :=
  ¬ ∃ (n : ℕ), n % 2 = 0 ∧ ∀ G : Type, ∀ (_ : Group G) (_ : Fintype G),
      IsLeinster G → Fintype.card G < n

/-- Second half. -/
def H2 : Prop :=
  ¬ ∃ (n : ℕ), n % 2 ≠ 0 ∧ ∀ G : Type, ∀ (_ : Group G) (_ : Fintype G),
      IsLeinster G → Fintype.card G < n

theorem main : H1 → H2 →
    type_of% @LeinsterGroup.infinitely_many_leinster_groups := by
  intro h1 h2 h
  dsimp only [H1, H2] at h1 h2
  rcases h with ⟨n, hrest⟩
  by_cases hc : n % 2 = 0
  · exact h1 ⟨n, hc, hrest⟩
  · exact h2 ⟨n, hc, hrest⟩

end OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R3
