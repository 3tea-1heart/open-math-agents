import FormalConjectures.Wikipedia.LeinsterGroup

/-!
Reduces the existence of arbitrarily large Leinster groups to the infinitude of perfect
numbers (`H1`) and the existence of a Leinster group of every positive perfect order (`H2`).
-/

namespace OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R2

open LeinsterGroup

/-- Infinitely many perfect numbers. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ Nat.Perfect m

/-- Every positive perfect order is realized by a finite Leinster group. -/
def H2 : Prop :=
  ∀ m : ℕ, Nat.Perfect m →
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), Fintype.card G = m ∧ IsLeinster G

theorem main : H1 → H2 → type_of% @LeinsterGroup.infinitely_many_leinster_groups := by
  intro h1 h2 ⟨n, hn⟩
  obtain ⟨m, hnm, hperf⟩ := h1 n
  obtain ⟨G, instG, instF, hcard, hL⟩ := h2 m hperf
  have hlt := hn G instG instF hL
  omega

end OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R2
