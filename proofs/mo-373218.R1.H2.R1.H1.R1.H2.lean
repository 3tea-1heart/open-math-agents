import OMAReductions.R_mo_373218_R1_H2_R1_H1_R1

-- Step mo-373218.R1.H2.R1.H1.R1.H2
-- A compact topological space covered by an Atlas 1 X (open partial homeomorphisms
-- into Fin 1 -> ℂ) has a finite subcover of charts, each transporting a countable basis
-- of Fin 1 -> ℂ to an open subset of X, yielding SecondCountableTopology X and
-- contradicting ¬ SecondCountableTopology X.
-- Credit: @benfavre

open Set OMA.S_mo_373218

private lemma secondCountable_of_compact_atlas (X : Type) [TopologicalSpace X]
    [CompactSpace X] (A : Atlas 1 X) (hcov : ∀ x : X, x ∈ (A x).source) :
    SecondCountableTopology X := by
  obtain ⟨B, hB_count, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis (Coord 1)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => (A x).source)
    (fun x => (A x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, hcov x⟩)
  let S : Set (Set X) :=
    ⋃ a ∈ t, (fun U : Set (Coord 1) => (A a).source ∩ (A a) ⁻¹' U) '' B
  have hS_count : S.Countable :=
    t.countable_toSet.biUnion fun _ _ => hB_count.image _
  have hS_basis : TopologicalSpace.IsTopologicalBasis S := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · intro W hW
      rcases mem_iUnion₂.mp hW with ⟨a, _, U, hU, rfl⟩
      exact (A a).continuousOn_toFun.isOpen_inter_preimage
        (A a).open_source (hB_basis.isOpen hU)
    · intro x V hxV hV_open
      have hx_cov : x ∈ ⋃ a ∈ t, (A a).source := ht (mem_univ x)
      rcases mem_iUnion₂.mp hx_cov with ⟨a, ha_t, hx_src⟩
      let V' : Set (Coord 1) :=
        (A a).target ∩ (A a).symm ⁻¹' (V ∩ (A a).source)
      have hV'_open : IsOpen V' :=
        (A a).continuousOn_invFun.isOpen_inter_preimage
          (A a).open_target (hV_open.inter (A a).open_source)
      have hx_V' : A a x ∈ V' := by
        refine ⟨(A a).map_source hx_src, ?_⟩
        rw [mem_preimage, (A a).left_inv hx_src]
        exact ⟨hxV, hx_src⟩
      obtain ⟨U, hU_B, hx_U, hU_sub⟩ := hB_basis.isOpen_iff.mp hV'_open (A a x) hx_V'
      refine ⟨(A a).source ∩ (A a) ⁻¹' U,
        mem_iUnion₂.mpr ⟨a, ha_t, U, hU_B, rfl⟩, ⟨hx_src, hx_U⟩, ?_⟩
      intro y ⟨hy_src, hy_U⟩
      have hy_V' : A a y ∈ V' := hU_sub hy_U
      have hy_mem : (A a).symm (A a y) ∈ V ∩ (A a).source := hy_V'.2
      rw [(A a).left_inv hy_src] at hy_mem
      exact hy_mem.1
  exact ⟨⟨S, hS_count, hS_basis.eq_generateFrom⟩⟩

theorem OMA.solution : OMA.R_mo_373218_R1_H2_R1_H1_R1.H2 := by
  intro X _ _ _ _ A _ hnot hFanoA
  exact False.elim (hnot (secondCountable_of_compact_atlas X A hFanoA.1.1))
