import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4_H1_R1_H2_R1.H2 := by
  intro M _ _ _ _ _ _ hnot
  exfalso
  apply hnot
  let E := EuclideanSpace ℝ (Fin 2)
  have hcov : (Set.univ : Set M) ⊆ ⋃ x : M, (chartAt E x).source := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, mem_chart_source E x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt E x).source) (fun x => (chartAt E x).open_source) hcov
  let B : Set (Set M) := ⋃ x ∈ s,
    (fun U : Set E => (chartAt E x).source ∩ chartAt E x ⁻¹' U) ''
      TopologicalSpace.countableBasis E
  have hB_cnt : B.Countable :=
    s.countable_toSet.biUnion fun _ _ =>
      (TopologicalSpace.countable_countableBasis E).image _
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro V hV
      obtain ⟨x, -, U, hU, rfl⟩ := Set.mem_iUnion₂.mp hV
      exact (chartAt E x).continuousOn_toFun.isOpen_inter_preimage (chartAt E x).open_source
        ((TopologicalSpace.isBasis_countableBasis E).isOpen hU)
    · intro a u ha hu
      have ha_cov : a ∈ ⋃ x ∈ s, (chartAt E x).source := hs (Set.mem_univ a)
      obtain ⟨x, hx, hax⟩ := Set.mem_iUnion₂.mp ha_cov
      have hopen : IsOpen ((chartAt E x).symm ⁻¹' u ∩ (chartAt E x).target) := by
        rw [Set.inter_comm]
        exact (chartAt E x).continuousOn_invFun.isOpen_inter_preimage (chartAt E x).open_target hu
      have hmem : chartAt E x a ∈ (chartAt E x).symm ⁻¹' u ∩ (chartAt E x).target :=
        ⟨by simpa [(chartAt E x).left_inv hax] using ha, (chartAt E x).map_source hax⟩
      obtain ⟨U, hU, haU, hUsub⟩ :=
        (TopologicalSpace.isBasis_countableBasis E).exists_subset_of_mem_open hmem hopen
      refine ⟨(chartAt E x).source ∩ chartAt E x ⁻¹' U,
        Set.mem_iUnion₂.mpr ⟨x, hx, U, hU, rfl⟩, ⟨hax, haU⟩, ?_⟩
      rintro b ⟨hbx, hbU⟩
      have hb' := hUsub hbU
      simpa [(chartAt E x).left_inv hbx] using hb'.1
  exact ⟨⟨B, hB_cnt, hB_basis.eq_generateFrom⟩⟩
