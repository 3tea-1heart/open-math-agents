import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R5
import Mathlib

-- Credit: @yi908478-oss
/-!
This is the large independent set argument from the reduction.
Delete all the edges inside the other class, using the r=2 case
of Turán's theorem (Mantel's bound) on that induced subgraph.
-/

open SimpleGraph Finset

theorem OMA.solution :
    OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R5.H1 := by
  classical
  intro V _ G tri hi
  obtain ⟨I, indep, big⟩ := hi
  let J := Iᶜ
  let H := G.induce (J : Set V)
  let incl : (J : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let S : Finset (Sym2 V) := H.edgeFinset.map incl.sym2Map
  refine ⟨S, ?_, ?_⟩
  · have hfree : H.CliqueFree (2 + 1) := by
      rw [show H = G.induce (J : Set V) from rfl, cliqueFree_induce_iff]
      intro T _ ht
      exact tri T ht
    have size : Fintype.card (J : Set V) = J.card := Fintype.card_coe J
    have h := hfree.card_edgeFinset_le
    dsimp only at h
    rw [size, show (J.card % 2).choose 2 = 0 from Nat.choose_eq_zero_of_lt
      (Nat.mod_lt _ (by decide))] at h
    have m : 4 * S.card ≤ J.card^2 := by
      unfold S
      rw [Finset.card_map]
      change H.edgeFinset.card ≤ (J.card^2 - (J.card%2)^2) * 1 / 4 + 0 at h
      rw [Nat.mul_one, Nat.add_zero] at h
      omega
    have hj : 5 * J.card ≤ 2 * Fintype.card V := by
      have hr : I.card + J.card = Fintype.card V := card_add_card_compl _
      omega
    have le : 25 * S.card ≤ (Fintype.card V)^2 := by
      nlinarith [Nat.pow_le_pow_left hj 2]
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 25), mul_comm]
    exact_mod_cast le
  · have cross (u v : V) (he : (G.deleteEdges ↑S).Adj u v) : u ∈ (I : Set V) ↔ v ∉ (I : Set V) := by
      obtain ⟨adj,ns⟩ := deleteEdges_adj.mp he
      constructor
      · exact fun hu hv => indep u hu v hv adj
      · intro hv
        by_contra hu
        let a : (J : Set V) := ⟨u,mem_compl.mpr hu⟩
        let b : (J : Set V) := ⟨v,mem_compl.mpr hv⟩
        have hab : H.Adj a b := adj
        apply ns
        exact Finset.mem_map.mpr ⟨s(a,b), mem_edgeFinset.mpr hab, rfl⟩
    intro v c _
    exact OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R5.even_cycles_of_bipartition
      (I : Set V) cross v c
