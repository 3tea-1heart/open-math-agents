import OMAStatements.S_mo_316655_c2

namespace OMA.P_mo_316655_c2

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite OMA.S_mo_316655_c2

universe u

lemma subsing (X : LocallyRingedSpace.{u}) (U : Opens X) (h : U = ⊥) :
    Subsingleton (X.presheaf.obj (op U)) :=
  CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty h)

lemma mapmap (X : LocallyRingedSpace.{u}) {U V W : (Opens X)ᵒᵖ} (a : U ⟶ V) (b : V ⟶ W)
    (q : X.presheaf.obj U) :
    X.presheaf.map b (X.presheaf.map a q) = X.presheaf.map (a ≫ b) q := by
  rw [Functor.map_comp]
  rfl

lemma locSurj {X Z : LocallyRingedSpace.{u}} (i : X ⟶ Z) (hi : Topology.IsClosedEmbedding i.base)
    (hs : ∀ x : X, Function.Surjective (i.stalkMap x)) :
    TopCat.Presheaf.IsLocallySurjective i.c := by
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U t z hz
  by_cases hzi : z ∈ Set.range i.base
  · obtain ⟨x, rfl⟩ := hzi
    obtain ⟨a, ha⟩ := hs x (X.presheaf.germ ((Opens.map i.base).obj U) x hz t)
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq Z.presheaf a
    rw [LocallyRingedSpace.stalkMap_germ_apply] at ha
    obtain ⟨N, hxN, iU, iV, hN⟩ := TopCat.Presheaf.germ_eq X.presheaf x _ _ _ _ ha
    obtain ⟨N', hN'o, hN'⟩ := hi.isInducing.isOpen_iff.1 N.isOpen
    let M : Opens Z := ⟨N', hN'o⟩ ⊓ V ⊓ U
    have hMN : (Opens.map i.base).obj M ≤ N := by
      intro y hy
      have : y ∈ i.base ⁻¹' N' := hy.1.1
      rw [hN'] at this
      exact this
    have hMV : M ≤ V := fun y hy => hy.1.2
    refine ⟨M, fun y hy => hy.2, ⟨Z.presheaf.map (homOfLE hMV).op s, ?_⟩, ⟨⟨?_, hxV⟩, hz⟩⟩
    · have h1 := congrArg (X.presheaf.map (homOfLE hMN).op) hN
      have h2 := NatTrans.naturality_apply i.c (homOfLE hMV).op s
      refine h2.trans ?_
      rw [mapmap, mapmap] at h1
      exact h1
    · have : x ∈ i.base ⁻¹' N' := by rw [hN']; exact hxN
      exact this
  · let M : Opens Z := U ⊓ ⟨(Set.range i.base)ᶜ, hi.isClosed_range.isOpen_compl⟩
    have hM : (Opens.map i.base).obj M = ⊥ := by
      ext y
      constructor
      · intro hy
        exact (hy.2 ⟨y, rfl⟩).elim
      · intro hy
        exact hy.elim
    have := subsing X _ hM
    exact ⟨M, fun y hy => hy.1, ⟨0, this.elim _ _⟩, ⟨hz, hzi⟩⟩

lemma part1 (X Y : LocallyRingedSpace.{u}) (f : X ⟶ Y) (hf : IsRImmersion f) :
    (∃ (Z : LocallyRingedSpace.{u}) (i : X ⟶ Z) (j : Z ⟶ Y),
        IsClosedImm i ∧ LocallyRingedSpace.IsOpenImmersion j ∧ i ≫ j = f) ↔
      IsLocallyClosed (Set.range f.base) := by
  constructor
  · rintro ⟨Z, i, j, hi, hj, rfl⟩
    have hjo : Topology.IsOpenEmbedding j.base := hj.base_open
    have : Set.range (i ≫ j).base = j.base '' Set.range i.base := by
      ext y
      simp [LocallyRingedSpace.comp_base]
    rw [this]
    exact hi.1.isClosed_range.isLocallyClosed.image hjo.isInducing
      hjo.isOpen_range.isLocallyClosed
  · rintro ⟨U, C, hU, hC, hUC⟩
    let U' : Opens Y := ⟨U, hU⟩
    let j := Y.ofRestrict U'.isOpenEmbedding
    have hj : LocallyRingedSpace.IsOpenImmersion j := inferInstance
    have hjr : Set.range j.base = U := Subtype.range_coe
    have hr : Set.range f.base ⊆ Set.range j.base := by
      rw [hjr, hUC]; exact Set.inter_subset_left
    let i := LocallyRingedSpace.IsOpenImmersion.lift j f hr
    have hij : i ≫ j = f := LocallyRingedSpace.IsOpenImmersion.lift_fac j f hr
    have hb : ∀ x, j.base (i.base x) = f.base x := by
      intro x; rw [← hij]; rfl
    have hemb : Topology.IsEmbedding i.base := by
      refine Topology.IsEmbedding.of_comp i.base.hom.continuous j.base.hom.continuous ?_
      have hc : (j.base : _ → _) ∘ (i.base : _ → _) = (f.base : _ → _) := funext hb
      exact hc ▸ hf.1
    have hcl : Topology.IsClosedEmbedding i.base := by
      refine ⟨hemb, ?_⟩
      have : Set.range i.base = j.base ⁻¹' C := by
        ext z
        constructor
        · rintro ⟨x, rfl⟩
          change j.base (i.base x) ∈ C
          rw [hb]
          have : f.base x ∈ U ∩ C := hUC ▸ ⟨x, rfl⟩
          exact this.2
        · intro hz
          have h1 : j.base z ∈ U := hjr ▸ ⟨z, rfl⟩
          have : j.base z ∈ Set.range f.base := by rw [hUC]; exact ⟨h1, hz⟩
          obtain ⟨x, hx⟩ := this
          refine ⟨x, ?_⟩
          rw [← hb] at hx
          exact hj.base_open.injective hx
      rw [this]
      exact hC.preimage j.base.hom.continuous
    refine ⟨_, i, j, ⟨hcl, locSurj i hcl ?_⟩, hj, hij⟩
    intro x
    have h := hf.2 x
    rw [← hij, LocallyRingedSpace.stalkMap_comp] at h
    intro a
    obtain ⟨b, hb⟩ := h a
    exact ⟨_, hb⟩

lemma key {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) (x : X)
    (hx : ∀ U : Opens Y, f.base x ∈ U → U = ⊤)
    (hinj : Function.Injective (f.c.app (op ⊤))) (z : Y) (hz : z ∉ Set.range f.base)
    (H : ∃ (Z : LocallyRingedSpace.{u}) (i : X ⟶ Z) (j : Z ⟶ Y),
        IsStacksClosedImm i ∧ LocallyRingedSpace.IsOpenImmersion j ∧ i ≫ j = f) : False := by
  obtain ⟨Z, i, j, ⟨hi, hk⟩, hj, rfl⟩ := H
  obtain ⟨U, hU, G, hG, hgen⟩ := hk (i.base x)
  have hW : (LocallyRingedSpace.IsOpenImmersion.opensFunctor j).obj U = ⊤ :=
    hx _ ⟨i.base x, hU, rfl⟩
  have hinj' : ∀ W : Opens Y, W = ⊤ → Function.Injective ((i ≫ j).c.app (op W)) := by
    rintro _ rfl
    exact hinj
  have hG0 : ∀ s ∈ G, s = 0 := by
    intro s hs
    have ha : LocallyRingedSpace.IsOpenImmersion.invApp j U s = 0 := by
      apply hinj' _ hW
      rw [map_zero, LocallyRingedSpace.comp_c_app]
      have h := congr($(LocallyRingedSpace.IsOpenImmersion.invApp_app j U) s)
      refine (congrArg (i.c.app _) h).trans ?_
      refine (NatTrans.naturality_apply i.c _ s).trans ?_
      rw [hG s hs]
      exact map_zero _
    have hiso : IsIso (LocallyRingedSpace.IsOpenImmersion.invApp j U) := inferInstance
    exact (ConcreteCategory.bijective_of_isIso
      (LocallyRingedSpace.IsOpenImmersion.invApp j U)).1 (ha.trans (map_zero _).symm)
  obtain ⟨w, hwU, hw⟩ : z ∈ (LocallyRingedSpace.IsOpenImmersion.opensFunctor j).obj U := by
    rw [hW]; trivial
  have hwi : w ∉ Set.range i.base := by
    rintro ⟨x', rfl⟩
    exact hz ⟨x', hw⟩
  let M : Opens Z := ⟨(Set.range i.base)ᶜ, hi.1.isClosed_range.isOpen_compl⟩
  have hM : (Opens.map i.base).obj M = ⊥ := by
    ext y
    constructor
    · intro hy
      exact (hy ⟨y, rfl⟩).elim
    · intro hy
      exact hy.elim
  have hsub := subsing X _ hM
  have h1 := hgen w hwU M hwi 1 (hsub.elim _ _)
  have h2 : Ideal.span (Z.presheaf.germ U w hwU '' G) = ⊥ := by
    rw [Ideal.span_eq_bot]
    rintro _ ⟨s, hs, rfl⟩
    rw [hG0 s hs, map_zero]
  rw [h2, map_one, Ideal.mem_bot] at h1
  have := Z.isLocalRing w
  exact one_ne_zero h1

lemma germ_bij (X : LocallyRingedSpace.{u}) [Subsingleton X] (x : X) :
    Function.Bijective (X.presheaf.germ ⊤ x trivial) := by
  have htop : ∀ U : Opens X, x ∈ U → U = ⊤ := by
    intro U hU
    ext y
    simp [Subsingleton.elim y x, hU]
  constructor
  · intro a b hab
    obtain ⟨N, hxN, iU, iV, hN⟩ := TopCat.Presheaf.germ_eq X.presheaf x _ _ _ _ hab
    obtain rfl := htop N hxN
    have h1 : iU = 𝟙 _ := Subsingleton.elim _ _
    have h2 : iV = 𝟙 _ := Subsingleton.elim _ _
    rw [h1, h2] at hN
    simpa using hN
  · intro a
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf a
    obtain rfl := htop V hxV
    exact ⟨s, rfl⟩

lemma part2 (X : LocallyRingedSpace.{u}) [Subsingleton X] (x : X)
    (r : LocallyRingedSpace.Γ.obj (op X)) (hr : ¬ IsUnit r) (hr' : ¬ IsNilpotent r)
    (H : ∀ (X Y : LocallyRingedSpace.{u}) (f : X ⟶ Y), IsRImmersion f →
      ((∃ (Z : LocallyRingedSpace.{u}) (i : X ⟶ Z) (j : Z ⟶ Y),
          IsStacksClosedImm i ∧ LocallyRingedSpace.IsOpenImmersion j ∧ i ≫ j = f) ↔
        IsLocallyClosed (Set.range f.base))) : False := by
  have hsub : Subsingleton X.toPresheafedSpace := ‹Subsingleton X›
  have hbij : Function.Bijective (X.presheaf.Γgerm x) := germ_bij X x
  let e : LocallyRingedSpace.Γ.obj (op X) ≃+* X.presheaf.stalk x :=
    RingEquiv.ofBijective (X.presheaf.Γgerm x).hom hbij
  have hloc : IsLocalRing (LocallyRingedSpace.Γ.obj (op X)) := by
    have := X.isLocalRing x
    exact e.symm.isLocalRing
  let f := X.toΓSpec
  have hmem : ∀ a : LocallyRingedSpace.Γ.obj (op X), a ∈ (X.toΓSpecFun x).asIdeal ↔ ¬ IsUnit a := by
    intro a
    have h := LocallyRingedSpace.notMem_prime_iff_unit_in_stalk X a x
    have h2 : IsUnit (X.presheaf.Γgerm x a) ↔ IsUnit a := MulEquiv.isUnit_map e
    rw [h2] at h
    tauto
  have hmax : X.toΓSpecFun x = IsLocalRing.closedPoint (LocallyRingedSpace.Γ.obj (op X)) := by
    ext a
    refine (hmem a).trans ?_
    exact (IsLocalRing.mem_maximalIdeal a).symm
  have hfx : f.base x = IsLocalRing.closedPoint (LocallyRingedSpace.Γ.obj (op X)) := hmax
  have hrange : Set.range f.base = {IsLocalRing.closedPoint (LocallyRingedSpace.Γ.obj (op X))} := by
    ext y
    constructor
    · rintro ⟨x', rfl⟩
      rw [Subsingleton.elim x' x]
      exact hfx
    · rintro rfl
      exact ⟨x, hfx⟩
  have hcl : IsClosed (Set.range f.base) := by
    rw [hrange]
    exact IsLocalRing.isClosed_singleton_closedPoint _
  have hR : IsRImmersion f := by
    refine ⟨Topology.IsEmbedding.of_subsingleton _, ?_⟩
    intro x' a
    obtain rfl := Subsingleton.elim x x'
    obtain ⟨b, rfl⟩ := hbij.2 a
    refine ⟨StructureSheaf.toStalk _ _ b, ?_⟩
    exact congr($(X.toStalk_stalkMap_toΓSpec x) b)
  obtain ⟨z, hz⟩ : ∃ z : PrimeSpectrum (LocallyRingedSpace.Γ.obj (op X)), r ∉ z.asIdeal := by
    by_contra hcon
    push Not at hcon
    apply hr'
    rw [← PrimeSpectrum.basicOpen_eq_bot_iff]
    ext z
    exact ⟨fun h => (h (hcon z)).elim, fun h => h.elim⟩
  refine key f x ?_ ?_ z ?_ ((H _ _ f hR).2 hcl.isLocallyClosed)
  · intro U hU
    rw [hfx] at hU
    exact (IsLocalRing.closed_point_mem_iff (U := U)).1 hU
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨b, hb⟩ := StructureSheaf.algebraMap_obj_top_bijective.2 a
    have h1 := LocallyRingedSpace.stalkMap_germ_apply f ⊤ x trivial a
    have h2 : f.stalkMap x (StructureSheaf.toStalk _ _ b) = X.presheaf.Γgerm x b :=
      congr($(X.toStalk_stalkMap_toΓSpec x) b)
    have h3 : X.presheaf.Γgerm x b = 0 := by
      refine h2.symm.trans (Eq.trans ?_ (h1.trans ((congrArg _ ha).trans (map_zero _))))
      refine congrArg (f.stalkMap x) ?_
      rw [← hb]
      exact (StructureSheaf.algebraMap_germ_apply _ _ _ b).symm
    have h4 : b = 0 := hbij.1 (h3.trans (map_zero _).symm)
    rw [← hb, h4]
    exact map_zero _
  · rw [hrange]
    rintro rfl
    exact hz ((IsLocalRing.mem_maximalIdeal r).2 hr)

/-- The one-point locally ringed space with a given local ring. -/
noncomputable def pt (R : CommRingCat.{u}) [IsLocalRing R] : LocallyRingedSpace.{u} :=
  letI : (U : Opens (TopCat.of PUnit.{u+1})) → Decidable (PUnit.unit ∈ U) :=
    fun _ => Classical.dec _
  { carrier := TopCat.of PUnit.{u+1}
    presheaf := skyscraperPresheaf (X := TopCat.of PUnit.{u+1}) PUnit.unit R
    IsSheaf := (skyscraperSheaf (X := TopCat.of PUnit.{u+1}) PUnit.unit R).property
    isLocalRing := fun x =>
      (skyscraperPresheafStalkOfSpecializes (X := TopCat.of PUnit.{u+1}) PUnit.unit R
        (y := x) specializes_rfl).commRingCatIsoToRingEquiv.symm.isLocalRing }

noncomputable def ptIso (R : CommRingCat.{u}) [IsLocalRing R] :
    (pt R).presheaf.obj (op ⊤) ≅ R :=
  eqToIso (if_pos trivial)

end OMA.P_mo_316655_c2

theorem OMA.solution : type_of% @OMA.S_mo_316655_c2.main := by
  refine ⟨OMA.P_mo_316655_c2.part1, fun H => ?_⟩
  let R := CommRingCat.of (PowerSeries (ULift.{_, 0} ℚ))
  let e := (OMA.P_mo_316655_c2.ptIso R).commRingCatIsoToRingEquiv
  have : Subsingleton (OMA.P_mo_316655_c2.pt R) := inferInstanceAs (Subsingleton PUnit)
  refine OMA.P_mo_316655_c2.part2 (OMA.P_mo_316655_c2.pt R) PUnit.unit
    (e.symm (PowerSeries.X : PowerSeries (ULift ℚ))) ?_ ?_ H
  · intro h
    exact PowerSeries.X_prime.not_isUnit ((MulEquiv.isUnit_map e.symm).1 h)
  · intro h
    have h2 : IsNilpotent (PowerSeries.X : PowerSeries (ULift.{_, 0} ℚ)) :=
      e.apply_symm_apply (PowerSeries.X : PowerSeries (ULift.{_, 0} ℚ)) ▸ h.map e
    exact PowerSeries.X_ne_zero h2.eq_zero
