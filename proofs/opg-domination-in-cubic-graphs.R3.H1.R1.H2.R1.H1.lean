import OMAReductions.R_opg_domination_in_cubic_graphs_R3_H1_R1_H2_R1
import Mathlib

-- Credit: @qwe75983 with OpenAI Codex

/-!
In a cubic graph of order six, any vertex can be completed to a
dominating pair. Its closed neighborhood misses two vertices, and
their closed neighborhoods intersect since each has size four.
-/

open Finset OMA.S_opg_domination_in_cubic_graphs

private theorem complete_pair {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : Fintype.card V = 6)
    (hG : G.IsRegularOfDegree 3) (x : V) :
    ∃ y : V, IsDominating G {x, y} := by
  let B (v : V) := insert v (G.neighborFinset v)
  have size (v : V) : (B v).card = 4 := by
    simp [B, card_insert_of_notMem, G.card_neighborFinset_eq_degree, hG v]
  obtain ⟨a, b, _, hab⟩ := card_eq_two.mp (show (B x)ᶜ.card = 2 by
    rw [card_compl, hn, size])
  have meet : ¬ Disjoint (B a) (B b) := by
    intro h
    have bound := card_le_univ (B a ∪ B b)
    rw [card_union_of_disjoint h, size, size, hn] at bound
    omega
  obtain ⟨y, ya, yb⟩ := not_disjoint_iff.mp meet
  refine ⟨y, fun v => ?_⟩
  by_cases hv : v ∈ B x
  · rcases mem_insert.mp hv with rfl | adj
    · exact Or.inl (by simp)
    · exact Or.inr ⟨x, by simp, ((G.mem_neighborFinset _ _).mp adj).symm⟩
  · have hy : y ∈ B v := by
      have h : v ∈ ({a, b} : Finset V) := hab ▸ (mem_compl.mpr hv)
      rcases mem_insert.mp h with rfl | h
      · exact ya
      · rw [mem_singleton.mp h]
        exact yb
    rcases mem_insert.mp hy with rfl | adj
    · exact Or.inl (by simp)
    · exact Or.inr ⟨y, by simp, (G.mem_neighborFinset _ _).mp adj⟩

theorem OMA.solution : OMA.R_opg_domination_in_cubic_graphs_R3_H1_R1_H2_R1.H1 := by
  intro V _ _ G _ hsmall hG hconn hd _ _ _
  have hpos := hconn.1
  have hn : Fintype.card V = 6 := by omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨y, hy⟩ := complete_pair G hn hG x
  refine ⟨{x, y}, hy, ?_⟩
  rw [hn]
  exact (card_insert_le x {y}).trans (by simp)
