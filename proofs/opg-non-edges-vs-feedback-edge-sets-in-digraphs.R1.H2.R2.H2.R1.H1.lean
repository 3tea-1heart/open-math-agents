import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R2_H2_R1

-- Problem: opg-non-edges-vs-feedback-edge-sets-in-digraphs.R1.H2.R2.H2.R1.H1
-- Credit: @parton69
-- Uses: @bigdegenenergy for the cut transfer statement and split in #399544.
-- Uses: @kumagi for saturate and the restriction argument of restrict_solution.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/reductions/opg-non-edges-vs-feedback-edge-sets-in-digraphs.R1.H2.R2.lean (via LTS Wiki)

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs
open Finset
open scoped Classical

theorem OMA.solution : OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R2_H2_R1.H1 := by
  intro V _ _ G _ A H _ ha ht hcut
  obtain ⟨K, hHK, hka, hkt, hks⟩ :=
    OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R2.saturate V H ha ht
  refine ⟨K, inferInstance, hHK, hka, hkt, hks, ?_, ?_⟩
  · apply card_le_card
    intro p hp
    obtain ⟨hu, hne, hxy, hyx⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hu, hne, fun h => hxy (hHK _ _ h), fun h => hyx (hHK _ _ h)⟩
  · intro F hF
    let L := (A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2 ∧ ¬ H.Adj p.1 p.2)
    let T := F.filter (fun p => G.Adj p.1 p.2)
    refine ⟨T ∪ L, ?_, ?_, ?_⟩
    · intro p hp
      rcases mem_union.mp hp with hf | hl
      · exact (mem_filter.mp hf).2
      · exact (mem_filter.mp hl).2.1
    · intro m c hc
      apply hF m c
      refine ⟨hc.1, hc.2.1, ?_⟩
      intro i
      have he := (hc.2.2 i).1
      have hn := (hc.2.2 i).2
      refine ⟨hHK _ _ ?_, fun hf => hn (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hf, he⟩)))⟩
      by_contra hh
      obtain ⟨hx, hy⟩ := hcut _ _ he hh
      apply hn
      exact mem_union.mpr (Or.inr (mem_filter.mpr
        ⟨mem_product.mpr ⟨hx, mem_compl.mpr hy⟩, he, hh⟩))
    · exact (card_union_le T L).trans (Nat.add_le_add_right (card_filter_le _ _) L.card)
