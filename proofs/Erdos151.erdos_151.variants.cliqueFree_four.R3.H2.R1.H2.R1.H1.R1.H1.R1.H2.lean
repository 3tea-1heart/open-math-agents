import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
# A square-root lower bound for the independence guarantee

If a vertex has k neighbors, these already contain an independent k-set.
Otherwise one can greedily select vertices, deleting at most k vertices at
each step. In particular H(n) cannot equal 13 once n is at least 14².
-/

open Finset SimpleGraph

private theorem independent_of_square {n k : ℕ} (hn : k * k ≤ n)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3) :
    ∃ s, G.IsNIndepSet k s := by
  classical
  let D (v : Fin n) := univ.filter (G.Adj v)
  by_cases high : ∃ v, k ≤ (D v).card
  · obtain ⟨v, hv⟩ := high
    obtain ⟨s, hs, he⟩ := exists_subset_card_eq hv
    refine ⟨s, (G.isIndepSet_neighborSet_of_triangleFree hG v).mono ?_, he⟩
    exact fun _ h => (mem_filter.mp (hs h)).2
  push Not at high
  have greedy (j : ℕ) (S : Finset (Fin n)) (hS : j * k ≤ S.card) (hj : j ≤ k) :
      ∃ s ⊆ S, G.IsNIndepSet j s := by
    induction j generalizing S with
    | zero => exact ⟨∅, empty_subset _, by simp [IsIndepSet], card_empty⟩
    | succ j ih =>
      rw [Nat.succ_mul] at hS
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < S.card by omega)
      let F := insert v (D v)
      have hf : F.card ≤ k := (card_insert_le v (D v)).trans (high v)
      have hs : j * k ≤ (S \ F).card :=
        le_trans (by omega : j * k ≤ S.card - F.card) (le_card_sdiff F S)
      obtain ⟨s, hsub, hi⟩ := ih (S \ F) hs (by omega)
      have dis (x) (hx : x ∈ s) : x ≠ v ∧ ¬ G.Adj v x := by
        have h := (mem_sdiff.mp (hsub hx)).2
        simpa [F, D] using h
      have hv' : v ∉ s := fun h => (dis v h).1 rfl
      refine ⟨insert v s, insert_subset hv (hsub.trans sdiff_subset), ?_, ?_⟩
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · exact (dis _ hy').2
        · exact fun h => (dis _ hx').2 h.symm
        · exact hi.isIndepSet hx' hy' hxy
      · rw [card_insert_of_notMem hv', hi.card_eq]
  obtain ⟨s, _, hs⟩ := greedy k univ (by simpa using hn) le_rfl
  exact ⟨s, hs⟩

private theorem guarantee {n k : ℕ} (h : k * k ≤ n) : k ≤ Erdos151.H n := by
  unfold Erdos151.H
  refine le_csSup ⟨n, ?_⟩ (independent_of_square h)
  intro j hj
  obtain ⟨s, hs⟩ := hj ⊥ (cliqueFree_bot (by decide))
  simpa [hs.card_eq] using card_le_univ s

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro n hn _ _ he
  have bound : 14 ≤ Erdos151.H n := guarantee (by omega)
  omega
