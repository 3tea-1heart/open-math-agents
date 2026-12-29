import OMAStatements.S_mo_439724
import Mathlib

open Set Filter in
theorem OMA.solution : type_of% @OMA.S_mo_439724.main := by
  intro X Y _ _ _ _ f hc hf hs
  let D (a b : X) := {z | ∀ v ∈ Ioc a z, ∃ w < b, z < w ∧ ¬WellOrderingRel v w}
  let H (A B : Set Y) := kernImage f (⋃ x ∈ f ⁻¹' A,
    interior ({z | ∀ b, f b ∈ B → x < b → z ∈ D x b} ∩ {z | ∀ b, f b ∈ B → b < x → z ∉ D b x}))
  have key (a b) (hab : a < b) : D a b ∈ nhds a ∧ (D a b)ᶜ ∈ nhds b := by
    by_cases hne : (Ioo a b).Nonempty
    · obtain ⟨p, hp, hm⟩ := WellOrderingRel.isWellOrder.wf.has_min _ hne
      refine ⟨mem_of_superset (Iio_mem_nhds hp.1) fun z hz v hv =>
          ⟨p, hp.2, hz, hm v ⟨hv.1, (hv.2.trans_lt hz).trans hp.2⟩⟩,
        mem_of_superset (Ioi_mem_nhds hp.2) fun z hz h => ?_⟩
      obtain ⟨w, hw, h, hr⟩ := h p ⟨hp.1, hz.le⟩
      exact (hz.trans h).ne (Std.Trichotomous.trichotomous p w hr (hm w ⟨hp.1.trans (hz.trans h), hw⟩))
    · exact ⟨mem_of_superset (Iio_mem_nhds hab) fun z hz v hv => (hne ⟨v, hv.1, hv.2.trans_lt hz⟩).elim,
        mem_of_superset (Ioi_mem_nhds hab) fun z hz h =>
          let ⟨w, hw, h, _⟩ := h z ⟨hz, le_rfl⟩
          hne ⟨w, hz.trans h, hw⟩⟩
  have hG A B : IsOpen (H A B) :=
    isClosedMap_iff_kernImage.1 hf (isOpen_biUnion fun _ _ => isOpen_interior)
  have sub (A B) (hB : IsClosed B) (hd : Disjoint A B) : A ⊆ H A B := by
    rintro _ hy x rfl
    have hn := (hB.preimage hc).compl_mem_nhds (disjoint_left.1 hd hy)
    refine mem_biUnion hy (mem_interior_iff_mem_nhds.2 (inter_mem ?_ ?_))
    · by_cases h : ∃ u, x < u
      · obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds hn h
        exact mem_of_superset (key x u hu).1 fun z hz b hb hxb v hv => (hz v hv).imp fun _ =>
          .imp_left (·.trans_le (not_lt.1 fun h => hsub ⟨hxb.le, h⟩ hb))
      · exact univ_mem' fun z b _ hb => (h ⟨b, hb⟩).elim
    · by_cases h : ∃ l, l < x
      · obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds hn h
        exact mem_of_superset (key l x hl).2 fun z hz b hb hbx h => hz fun v hv =>
          h v ⟨(not_lt.1 fun h => hsub ⟨h, hbx.le⟩ hb).trans_lt hv.1, hv.2⟩
      · exact univ_mem' fun z b _ hb => (h ⟨b, hb⟩).elim
  refine ⟨⟨hs.forall.2 fun x => by simpa using hf {x} isClosed_singleton⟩, H, fun A B _ _ _ => hG A B, fun A B _ => sub A B,
    fun A B hA _ hd => ?_, fun A B A' B' _ _ _ _ _ _ hA hB =>
      kernImage_mono (biUnion_mono (preimage_mono hA) fun _ _ =>
        interior_mono fun _ h => ⟨fun b hb => h.1 b (hB hb), fun b hb => h.2 b (hB hb)⟩)⟩
  refine (Disjoint.closure_left (disjoint_left.2 fun y h1 h2 => ?_) (hG B A)).mono_right
    (sub B A hA hd.symm)
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨a, ha, h1⟩ := mem_iUnion₂.1 (h1 rfl)
  obtain ⟨b, hb, h2⟩ := mem_iUnion₂.1 (h2 rfl)
  have h1 := interior_subset h1
  have h2 := interior_subset h2
  obtain h | h := ((hd.preimage f).ne_of_mem ha hb).lt_or_gt
  exacts [h2.2 a ha h (h1.1 b hb h), h1.2 b hb h (h2.1 a ha h)]
