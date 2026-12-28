import OMAReductions.R_opg_domination_in_cubic_graphs_R2

-- Credit: @dogaozden
-- Shorter proof: @minimumnz
open Finset OMA.S_opg_domination_in_cubic_graphs

/-- A vertex of full degree is a one-element dominating set. -/
lemma OMA.fullDegreeDominates {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (h : G.degree v + 1 = Fintype.card V) :
    IsDominating G {v} := by
  intro w
  by_cases e : v = w
  · simp [e]
  · exact Or.inr ⟨v, mem_singleton_self v,
      ((G.degree_eq_card_sub_one v).mp (by omega) e).symm⟩

theorem OMA.solution : OMA.R_opg_domination_in_cubic_graphs_R2.H1 := by
  intro V _ _ G _ hr hk hn
  have := hk.1
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  exact ⟨{v}, OMA.fullDegreeDominates G v (by rw [hr v]; omega),
    by rw [card_singleton]; omega⟩
