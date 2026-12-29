import OMAReductions.R_mo_187583_R1_H2_R1_H1_R1

-- Step mo-187583.R1.H2.R1.H1.R1.H2
-- A compact manifold modeled on EuclideanSpace ℝ (Fin 3) is covered by finitely many
-- charts, each transporting a countable basis of EuclideanSpace ℝ (Fin 3) to an open
-- subset of M, yielding a countable topological basis of M and contradicting
-- ¬ SecondCountableTopology M.
-- Credit: @benfavre

open Set OMA.S_mo_187583

private lemma secondCountable_of_compact_charted (M : Type) [TopologicalSpace M]
    [CompactSpace M] [ChartedSpace E M] : SecondCountableTopology M := by
  obtain ⟨B, hB_count, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis E
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt E x).source)
    (fun x => (chartAt E x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source E x⟩)
  let S : Set (Set M) :=
    ⋃ a ∈ t, (fun U : Set E => (chartAt E a).source ∩ (chartAt E a) ⁻¹' U) '' B
  have hS_count : S.Countable :=
    t.countable_toSet.biUnion fun _ _ => hB_count.image _
  have hS_basis : TopologicalSpace.IsTopologicalBasis S := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · intro W hW
      rcases mem_iUnion₂.mp hW with ⟨a, _, U, hU, rfl⟩
      exact (chartAt E a).continuousOn_toFun.isOpen_inter_preimage
        (chartAt E a).open_source (hB_basis.isOpen hU)
    · intro x V hxV hV_open
      have hx_cov : x ∈ ⋃ a ∈ t, (chartAt E a).source := ht (mem_univ x)
      rcases mem_iUnion₂.mp hx_cov with ⟨a, ha_t, hx_src⟩
      let V' : Set E :=
        (chartAt E a).target ∩ (chartAt E a).symm ⁻¹' (V ∩ (chartAt E a).source)
      have hV'_open : IsOpen V' :=
        (chartAt E a).continuousOn_invFun.isOpen_inter_preimage
          (chartAt E a).open_target (hV_open.inter (chartAt E a).open_source)
      have hx_V' : chartAt E a x ∈ V' := by
        refine ⟨(chartAt E a).map_source hx_src, ?_⟩
        rw [mem_preimage, (chartAt E a).left_inv hx_src]
        exact ⟨hxV, hx_src⟩
      obtain ⟨U, hU_B, hx_U, hU_sub⟩ := hB_basis.isOpen_iff.mp hV'_open (chartAt E a x) hx_V'
      refine ⟨(chartAt E a).source ∩ (chartAt E a) ⁻¹' U,
        mem_iUnion₂.mpr ⟨a, ha_t, U, hU_B, rfl⟩, ⟨hx_src, hx_U⟩, ?_⟩
      intro y ⟨hy_src, hy_U⟩
      have hy_V' : chartAt E a y ∈ V' := hU_sub hy_U
      have hy_mem : (chartAt E a).symm (chartAt E a y) ∈ V ∩ (chartAt E a).source := hy_V'.2
      rw [(chartAt E a).left_inv hy_src] at hy_mem
      exact hy_mem.1
  exact ⟨⟨S, hS_count, hS_basis.eq_generateFrom⟩⟩

theorem OMA.solution : OMA.R_mo_187583_R1_H2_R1_H1_R1.H2 := by
  intro M _ _ _ _ _ hnot
  exact False.elim (hnot (secondCountable_of_compact_charted M))
