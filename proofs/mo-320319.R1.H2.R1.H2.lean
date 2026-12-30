import OMAReductions.R_mo_320319_R1_H2_R1

-- Credit: @bigdegenenergy

open Set Topology TopologicalSpace

namespace OMA.P_mo_320319_R1_H2_R1_H2

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
variable {l r : X → Q} (hl : IsClosedEmbedding l) (hr : IsClosedEmbedding r)

include hl hr in
private theorem isClosedMap_join : IsClosedMap (Sum.elim l r) :=
  isClosedMap_sumElim.mpr ⟨hl.isClosedMap, hr.isClosedMap⟩

private theorem join_surjective (cover : range l ∪ range r = univ) :
    Function.Surjective (Sum.elim l r) := by
  intro q
  have hq : q ∈ range l ∪ range r := cover ▸ mem_univ q
  rcases hq with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨Sum.inl x, rfl⟩
  · exact ⟨Sum.inr x, rfl⟩

include hl hr in
private theorem fiber_finite (q : Q) : ((Sum.elim l r) ⁻¹' {q}).Finite := by
  have hleft : (l ⁻¹' {q}).Subsingleton := by
    intro x hx y hy
    exact hl.injective (hx.trans hy.symm)
  have hright : (r ⁻¹' {q}).Subsingleton := by
    intro x hx y hy
    exact hr.injective (hx.trans hy.symm)
  refine ((hleft.finite.image Sum.inl).union (hright.finite.image Sum.inr)).subset ?_
  rintro (x | x) hx
  · exact Or.inl ⟨x, hx, rfl⟩
  · exact Or.inr ⟨x, hx, rfl⟩

private def inner (p : (X ⊕ X) → Y) (u : Set (X ⊕ X)) : Set Y :=
  (p '' uᶜ)ᶜ

private theorem mem_inner_iff {p : (X ⊕ X) → Y} {q : Y} {u : Set (X ⊕ X)} :
    q ∈ inner p u ↔ p ⁻¹' {q} ⊆ u := by
  classical
  simp only [inner, mem_compl_iff, mem_image, not_exists, not_and, subset_def,
    mem_preimage, mem_singleton_iff]
  exact forall_congr' fun _ => ⟨fun h hq => by_contra fun hu => h hu hq, fun h hu hq => hu (h hq)⟩

include hl hr in
private theorem hausdorff [T2Space X] (cover : range l ∪ range r = univ) : T2Space Q := by
  let p := Sum.elim l r
  refine ⟨fun x y hxy => ?_⟩
  have hx : IsCompact (p ⁻¹' {x}) := (fiber_finite hl hr x).isCompact
  have hy : IsCompact (p ⁻¹' {y}) := (fiber_finite hl hr y).isCompact
  have hdis : Disjoint (p ⁻¹' {x}) (p ⁻¹' {y}) :=
    disjoint_left.2 fun _ ha hb => hxy (ha.symm.trans hb)
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ :=
    SeparatedNhds.of_isCompact_isCompact_isClosed hx hy hy.isClosed hdis
  refine ⟨inner p u, inner p v, ?_, ?_, mem_inner_iff.mpr hxu, mem_inner_iff.mpr hyv, ?_⟩
  · exact ((isClosedMap_join hl hr) _ hu.isClosed_compl).isOpen_compl
  · exact ((isClosedMap_join hl hr) _ hv.isClosed_compl).isOpen_compl
  · refine disjoint_left.2 fun q hqu hqv => ?_
    obtain ⟨a, ha⟩ := join_surjective cover q
    exact disjoint_left.1 huv (mem_inner_iff.mp hqu ha) (mem_inner_iff.mp hqv ha)

include hl hr in
private theorem secondCountable [SecondCountableTopology X] (cover : range l ∪ range r = univ) :
    SecondCountableTopology Q := by
  let p := Sum.elim l r
  let basis := insert (∅ : Set X) (countableBasis X)
  let join (u v : Set X) := Sum.inl '' u ∪ Sum.inr '' v
  let lift (u v : Set X) := inner p (join u v)
  have hb : basis.Countable := (countable_countableBasis X).insert _
  have hopen (u : Set X) (hu : u ∈ basis) : IsOpen u := by
    rcases hu with rfl | hu
    · exact isOpen_empty
    · exact isOpen_of_mem_countableBasis hu
  refine (isTopologicalBasis_of_isOpen_of_nhds (s := image2 lift basis basis) ?_ ?_).secondCountableTopology
    (hb.image2 hb lift)
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    have hj : IsOpen (join u v) := (isOpenMap_inl _ (hopen u hu)).union
      (isOpenMap_inr _ (hopen v hv))
    exact ((isClosedMap_join hl hr) _ hj.isClosed_compl).isOpen_compl
  · intro y s hy hs
    have select (e : X → Q)
        (he : Function.Injective e) (hc : Continuous e) :
        ∃ u ∈ basis, e ⁻¹' {y} ⊆ u ∧ u ⊆ e ⁻¹' s := by
      by_cases h : (e ⁻¹' {y}).Nonempty
      · obtain ⟨x, hx⟩ := h
        have hxs : x ∈ e ⁻¹' s := by
          change e x ∈ s
          rwa [show e x = y from hx]
        obtain ⟨u, hu, hxu, hus⟩ :=
          (isBasis_countableBasis X).exists_subset_of_mem_open hxs (hs.preimage hc)
        exact ⟨u, Or.inr hu, fun z hz => (he (hz.trans hx.symm)).symm ▸ hxu, hus⟩
      · exact ⟨∅, Or.inl rfl, (not_nonempty_iff_eq_empty.mp h).subset, empty_subset _⟩
    obtain ⟨u, hu, hlu, hus⟩ := select _ (hl).injective
      (hl).continuous
    obtain ⟨v, hv, hrv, hvs⟩ := select _ (hr).injective
      (hr).continuous
    refine ⟨lift u v, mem_image2_of_mem hu hv, mem_inner_iff.mpr ?_, ?_⟩
    · rintro (x | x) hx
      · exact Or.inl ⟨x, hlu hx, rfl⟩
      · exact Or.inr ⟨x, hrv hx, rfl⟩
    · intro q hq
      obtain ⟨a, ha⟩ := join_surjective cover q
      have hmem := mem_inner_iff.mp hq (show a ∈ p ⁻¹' {q} from ha)
      rcases hmem with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact (show l x = q from ha) ▸ hus hx
      · exact (show r x = q from ha) ▸ hvs hx

end OMA.P_mo_320319_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_320319_R1_H2_R1.H2 := by
  intro X Q _ _ _ _ l r hl hr cover
  exact ⟨OMA.P_mo_320319_R1_H2_R1_H2.hausdorff hl hr cover,
    OMA.P_mo_320319_R1_H2_R1_H2.secondCountable hl hr cover⟩
