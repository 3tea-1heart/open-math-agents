import OMAStatements.S_mo_298194_c2

namespace OMA.P_mo_298194_c2

open MeasureTheory Set OMA.S_mo_298194_c2

/-- The lattice of countable and cocountable subsets of `W`. -/
def coco (W : Type) : Sublattice (Set W) where
  carrier := {s | s.Countable ∨ sᶜ.Countable}
  supClosed' := by
    rintro a ha b hb
    simp only [mem_ofPred_eq, sup_eq_union, compl_union] at *
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact Or.inl (ha.union hb)
      · exact Or.inr (hb.mono inter_subset_right)
    · exact Or.inr (ha.mono inter_subset_left)
  infClosed' := by
    rintro a ha b hb
    simp only [mem_ofPred_eq, inf_eq_inter, compl_inter] at *
    rcases ha with ha | ha
    · exact Or.inl (ha.mono inter_subset_left)
    · rcases hb with hb | hb
      · exact Or.inl (hb.mono inter_subset_right)
      · exact Or.inr (ha.union hb)

instance (W : Type) : BoundedOrder (coco W) where
  top := ⟨univ, Or.inr (by simp)⟩
  le_top := fun a => subset_univ (a : Set W)
  bot := ⟨∅, Or.inl (by simp)⟩
  bot_le := fun a => empty_subset (a : Set W)

theorem card_coco (W : Type) [Infinite W] (hW : Cardinal.mk W ≤ Cardinal.continuum) :
    Cardinal.mk (coco W) = Cardinal.continuum := by
  apply le_antisymm
  · let F : Bool × (ℕ → Option W) → Set W := fun p =>
      if p.1 then {w | some w ∈ range p.2} else {w | some w ∈ range p.2}ᶜ
    have key : ∀ s : Set W, s.Countable → ∃ f : ℕ → Option W, {w | some w ∈ range f} = s := by
      intro s hs
      have h1 : (insert none (some '' s)).Countable := (hs.image _).insert _
      obtain ⟨f, hf⟩ := h1.exists_eq_range (insert_nonempty _ _)
      refine ⟨f, ?_⟩
      rw [← hf]
      ext w
      simp
    have h2 : ∀ x : coco W, ∃ p, F p = (x : Set W) := by
      rintro ⟨s, hs | hs⟩
      · obtain ⟨f, hf⟩ := key s hs
        exact ⟨(true, f), by simpa [F] using hf⟩
      · obtain ⟨f, hf⟩ := key _ hs
        refine ⟨(false, f), ?_⟩
        have : F (false, f) = {w | some w ∈ range f}ᶜ := by simp [F]
        rw [this, hf, compl_compl]
    choose g hg using h2
    have hinj : Function.Injective g := by
      intro x y hxy
      apply Subtype.ext
      rw [← hg x, ← hg y, hxy]
    refine (Cardinal.mk_le_of_injective hinj).trans ?_
    have h3 : Cardinal.mk (Option W) ≤ Cardinal.continuum := by
      rw [Cardinal.mk_option]
      exact (add_le_add hW (Cardinal.nat_lt_continuum 1).le).trans (by simp)
    have h4 : Cardinal.mk (ℕ → Option W) ≤ Cardinal.continuum := by
      rw [← Cardinal.power_def, Cardinal.mk_nat]
      exact (Cardinal.power_le_power_right h3).trans (by simp)
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' (by simpa using (Cardinal.nat_lt_continuum 2).le : Cardinal.mk Bool ≤ Cardinal.continuum) h4).trans (by simp)
  · rw [← Cardinal.mk_set_nat]
    let e := Infinite.natEmbedding W
    refine Cardinal.mk_le_of_injective
      (f := fun s : Set ℕ => (⟨e '' s, Or.inl (s.to_countable.image _)⟩ : coco W)) ?_
    intro s t h
    exact e.injective.image_injective (congrArg Subtype.val h)

open Classical in
/-- The outer measure on `L` that is `0` or `1` as `c ⁻¹' s` is countable or not. -/
noncomputable def nu {W L : Type} (c : W → L) : OuterMeasure L where
  measureOf s := if (c ⁻¹' s).Countable then 0 else 1
  empty := by simp
  mono := by
    intro s t h
    split_ifs with h1 h2 <;> simp
    exact h1 (by first | exact h2.mono (preimage_mono h) | exact (‹(c ⁻¹' t).Countable›).mono (preimage_mono h))
  iUnion_nat := by
    intro s _
    split_ifs with h
    · simp
    · have : ∃ i, ¬ (c ⁻¹' s i).Countable := by
        by_contra hc
        push Not at hc
        exact h (by rw [preimage_iUnion]; exact countable_iUnion hc)
      obtain ⟨i, hi⟩ := this
      refine le_trans ?_ (ENNReal.le_tsum i)
      simp [hi]

theorem nu_zero {W L : Type} (c : W → L) {s : Set L} (h : (c ⁻¹' s).Countable) : nu c s = 0 :=
  if_pos h

theorem nu_one {W L : Type} (c : W → L) {s : Set L} (h : ¬ (c ⁻¹' s).Countable) : nu c s = 1 :=
  if_neg h

theorem meas_of_countable {W L : Type} (c : W → L) {s : Set L} (h : (c ⁻¹' s).Countable) :
    MeasurableSet[(nu c).caratheodory] s := by
  rw [OuterMeasure.isCaratheodory_iff_le]
  intro t
  rw [nu_zero c (h.mono (preimage_mono inter_subset_right)), zero_add]
  exact (nu c).mono sdiff_subset

theorem meas_of_cocountable {W L : Type} (c : W → L) {s : Set L} (h : (c ⁻¹' s)ᶜ.Countable) :
    MeasurableSet[(nu c).caratheodory] s := by
  have := meas_of_countable c (s := sᶜ) (by rwa [preimage_compl])
  exact (@MeasurableSet.compl_iff _ _ (nu c).caratheodory).1 this

theorem counter (W : Type) [LinearOrder W] [Uncountable W] (hW : Cardinal.mk W ≤ Cardinal.continuum)
    (hI : ∀ a : W, (Iic a).Countable) :
    ¬ (type_of% @OMA.S_mo_298194_c2.main) := by
  intro H
  let c : W → coco W := fun a => ⟨Iio a, Or.inl ((hI a).mono Iio_subset_Iic_self)⟩
  have hc : Monotone c := fun a b h => Iio_subset_Iio h
  have hci : Function.Injective c := fun a b h => Iio_injective (congrArg Subtype.val h)
  let _ : MeasurableSpace (coco W) := (nu c).caratheodory
  let P : Measure (coco W) := (nu c).toMeasure le_rfl
  have hP : ∀ s, MeasurableSet s → P s = nu c s := fun s hs => toMeasure_apply _ _ hs
  have : IsProbabilityMeasure P := ⟨by
    rw [hP _ MeasurableSet.univ, nu_one]
    rw [preimage_univ]
    exact not_countable_univ⟩
  -- lower sets of `W` are countable or everything
  have hlow : ∀ s : Set (coco W), IsLowerSet s → MeasurableSet s := by
    intro s hs
    by_cases h : ∃ a, c a ∉ s
    · obtain ⟨a, ha⟩ := h
      refine meas_of_countable c ((hI a).mono fun b hb => ?_)
      by_contra hab
      exact ha (hs (hc (le_of_not_ge hab)) hb)
    · push Not at h
      refine meas_of_cocountable c ?_
      have : c ⁻¹' s = univ := eq_univ_of_forall h
      simp [this]
  have hup : ∀ s : Set (coco W), IsUpperSet s → MeasurableSet s := fun s hs =>
    MeasurableSet.compl_iff.1 (hlow _ hs.compl)
  have hlub : IsLUB (JI (coco W)) ⊤ := by
    refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
    change univ ⊆ (b : Set W)
    intro x _
    have hmem : (⟨{x}, Or.inl (countable_singleton x)⟩ : coco W) ∈ JI (coco W) := by
      intro a b ha hb hab
      have h' : (a : Set W) ∪ b = {x} := congrArg Subtype.val hab
      have ha' : (a : Set W) = ∅ := by
        rcases subset_singleton_iff_eq.1 (h' ▸ subset_union_left : (a : Set W) ⊆ {x}) with h | h
        · exact h
        · exact absurd (Subtype.ext h) ha
      rw [ha', empty_union] at h'
      exact hb (Subtype.ext h')
    exact (hb hmem : ({x} : Set W) ⊆ b) rfl
  have hsing : ∀ a : coco W, P {a} = 0 := by
    intro a
    have hcount : (c ⁻¹' {a}).Countable :=
      (subsingleton_singleton.preimage hci).countable
    rw [hP _ (meas_of_countable c hcount), nu_zero c hcount]
  obtain ⟨g, hg, hlt⟩ := H (coco W) P (card_coco W hW) hlub (fun I => hlow _ I.lower)
    (fun F => hup _ fun _ _ h ha => Order.PFilter.mem_of_le h ha) hsing
  -- `g` has at most one element
  have hsub : ∃ x, (g : Set W) ⊆ {x} := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w⟩ : Nonempty W := inferInstance
    obtain ⟨x, hx, -⟩ := not_subset.1 (hcon w)
    obtain ⟨y, hy, hyx⟩ := not_subset.1 (hcon x)
    have h1 : (g : Set W) \ {x} ∈ coco W := by
      rcases g.2 with h | h
      · exact Or.inl (h.mono sdiff_subset)
      · refine Or.inr ((h.union (countable_singleton x)).mono ?_)
        intro z hz
        by_cases hzx : z = x
        · exact Or.inr hzx
        · exact Or.inl fun hzg => hz ⟨hzg, hzx⟩
    refine hg ⟨{x}, Or.inl (countable_singleton x)⟩ ⟨_, h1⟩ ?_ ?_ ?_
    · intro h
      have h' : ({x} : Set W) = g := congrArg Subtype.val h
      exact hyx (h' ▸ hy)
    · intro h
      have h' : (g : Set W) \ {x} = g := congrArg Subtype.val h
      have : x ∈ (g : Set W) \ {x} := by rw [h']; exact hx
      exact this.2 rfl
    · apply Subtype.ext
      change {x} ∪ (g : Set W) \ {x} = g
      exact union_sdiff_cancel (singleton_subset_iff.2 hx)
  obtain ⟨x, hx⟩ := hsub
  rw [hP _ (hup _ (isUpperSet_Ici g)), nu_one] at hlt
  · exact lt_irrefl _ hlt
  · intro hcount
    refine not_countable_univ (α := W) (((hI x).union hcount).mono ?_)
    intro z _
    rcases le_or_gt z x with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      change (g : Set W) ⊆ Iio z
      exact hx.trans (singleton_subset_iff.2 h)

end OMA.P_mo_298194_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298194_c2.main) := by
  have hc : Cardinal.mk (Cardinal.aleph 1).ord.ToType = Cardinal.aleph 1 := by simp
  haveI : Uncountable (Cardinal.aleph 1).ord.ToType := by
    rw [← Cardinal.aleph0_lt_mk_iff, hc]
    exact Cardinal.aleph0_lt_aleph_one
  refine OMA.P_mo_298194_c2.counter (Cardinal.aleph 1).ord.ToType
    (hc.le.trans Cardinal.aleph_one_le_continuum) fun a => ?_
  have h : (Set.Iio a).Countable := by
    rw [Cardinal.countable_iff_lt_aleph_one]
    have := Cardinal.mk_Iio_lt a (by simp)
    rwa [hc] at this
  rw [← Set.Iio_insert]
  exact h.insert a
