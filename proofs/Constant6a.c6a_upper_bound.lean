import FormalConjectures.OptimizationConstants.«6a»

/- Following @aspher1 and subsequent contributors, test the family {∅, {0}}.
After removing the empty set, the filtered family has size at most one. -/

open Finset

theorem OMA.solution : type_of% @Constant6a.c6a_upper_bound := by
  apply csSup_le ⟨0, by simp⟩
  intro c H
  have ⟨i, h⟩ := H {∅, {0}} (by decide) (by decide)
  simp [filter_insert] at h
  grw [card_filter_le] at h
  simp at h
  grind
