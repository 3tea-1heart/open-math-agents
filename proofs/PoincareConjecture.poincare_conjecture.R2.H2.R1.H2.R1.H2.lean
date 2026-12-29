import OMAReductions.R_PoincareConjecture_poincare_conjecture_R2_H2_R1_H2_R1

-- Step PoincareConjecture.poincare_conjecture.R2.H2.R1.H2.R1.H2: hypothesis H2 of reduction PoincareConjecture.poincare_conjecture.R2.H2.R1.H2.R1
-- Credit: @benfavre
-- H2 := ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]     [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M], ¬ SecondCountableTopology M → Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro M _ _ _ _ _ hnot
  exfalso
  apply hnot
  let H := EuclideanSpace ℝ (Fin 3)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt H x).source)
    (fun x => (chartAt H x).open_source)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_chart_source H x⟩)
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis H
  let F : Set (Set M) := ⋃ x ∈ (t : Set M),
    (fun b : Set H => (chartAt H x).source ∩ (chartAt H x) ⁻¹' b) '' B
  have hF_count : F.Countable :=
    t.countable_toSet.biUnion fun _ _ => hB_count.image _
  have hF_basis : TopologicalSpace.IsTopologicalBasis F := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro s hs
      rcases Set.mem_iUnion₂.mp hs with ⟨x, _, b, hb, rfl⟩
      exact (chartAt H x).isOpen_inter_preimage (hB_basis.isOpen hb)
    · intro m W hm hW
      have hm_cov : m ∈ ⋃ x ∈ t, (chartAt H x).source := ht (Set.mem_univ m)
      rcases Set.mem_iUnion₂.mp hm_cov with ⟨x, hx, hmx⟩
      let e := chartAt H x
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (W ∩ e.source)) :=
        e.symm.isOpen_inter_preimage (hW.inter e.open_source)
      have hmem : e m ∈ e.target ∩ e.symm ⁻¹' (W ∩ e.source) :=
        ⟨e.map_source hmx, show e.symm (e m) ∈ W ∩ e.source by rw [e.left_inv hmx]; exact ⟨hm, hmx⟩⟩
      obtain ⟨b, hbB, hmb, hbsub⟩ := hB_basis.exists_subset_of_mem_open hmem hopen
      refine ⟨e.source ∩ e ⁻¹' b, ?_, ⟨hmx, hmb⟩, ?_⟩
      · exact Set.mem_iUnion₂.mpr ⟨x, hx, b, hbB, rfl⟩
      · intro y ⟨hy_src, hy_b⟩
        have hy_mem := hbsub hy_b
        have hy_in : e.symm (e y) ∈ W ∩ e.source := hy_mem.2
        rw [e.left_inv hy_src] at hy_in
        exact hy_in.1
  exact ⟨⟨F, hF_count, hF_basis.eq_generateFrom⟩⟩

