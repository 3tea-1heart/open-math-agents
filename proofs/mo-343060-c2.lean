import OMAStatements.S_mo_343060_c2

namespace OMA.P_mo_343060_c2
open OMA.S_mo_343060_c2
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u

noncomputable def comorph {T C : Scheme.{u}} (g : T ⟶ C) :
    structureModule C ⟶ (Scheme.Modules.pushforward g).obj (structureModule T) :=
  SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom

lemma comorph_app {T C : Scheme.{u}} (g : T ⟶ C) (U : C.Opens) (x : Γ(C, U)) :
    ((comorph g).app U).hom x = (g.app U).hom x := rfl

variable {S C : Scheme.{u}} {E : S.Modules} (f : C ⟶ S)
    (t : (Scheme.Modules.pullback f).obj E ⟶ structureModule C)

lemma adj_apply (U : S.Opens) (e : Γ(E, U)) :
    adjointMap f t U e = (t.app (f ⁻¹ᵁ U)).hom
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app U).hom e) := by
  change ((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ t).app U).hom e) = _
  rw [Adjunction.homEquiv_unit]
  rfl

lemma comp_comorph_eq_zero {T : Scheme.{u}} (g : T ⟶ C)
    (h : ∀ (U : S.Opens) (e : Γ(E, U)), (g.app (f ⁻¹ᵁ U)).hom (adjointMap f t U e) = 0) :
    t ≫ comorph g = 0 := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  rw [Adjunction.homEquiv_unit (f := 0), Functor.map_zero, comp_zero]
  ext U e
  exact h U e

lemma app_eq_zero {T : Scheme.{u}} (g : T ⟶ C) (h : t ≫ comorph g = 0) (V : C.Opens)
    (x : Γ((Scheme.Modules.pullback f).obj E, V)) : (g.app V).hom ((t.app V).hom x) = 0 := by
  have := congr(($h).app V)
  exact congr(($this).hom x)

lemma adjointMap_map {U V : S.Opens} (h : V ≤ U) (e : Γ(E, U)) :
    adjointMap f t V (E.presheaf.map (homOfLE h).op e) =
      C.presheaf.map (homOfLE (f.preimage_mono h)).op (adjointMap f t U e) := by
  exact congr(($((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ t).mapPresheaf).naturality
    (homOfLE h).op)).hom e)

lemma surjectiveAt_iff {M : C.Modules} (t : M ⟶ structureModule C) (c : C) :
    SurjectiveAt t c ↔ ∃ (U : C.Opens) (_ : c ∈ U) (x : Γ(M, U)),
      (t.app U).hom x = (1 : Γ(C, U)) := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h ((structureModule C).presheaf.germ ⊤ c trivial (1 : Γ(C, ⊤)))
    obtain ⟨U, hU, x, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ y
    erw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hy
    obtain ⟨W, hW, i, j, hij⟩ := TopCat.Presheaf.germ_eq _ _ _ _ _ _ hy
    refine ⟨W, hW, M.presheaf.map i.op x, ?_⟩
    have h1 := congr(($(t.mapPresheaf.naturality i.op)).hom x)
    refine h1.trans (hij.trans ?_)
    exact map_one (C.presheaf.map j.op).hom
  · rintro ⟨U, hU, x, hx⟩ y
    obtain ⟨V, hV, b, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ y
    let b' : Γ(C, U ⊓ V) := C.presheaf.map (homOfLE inf_le_right).op b
    let x' : Γ(M, U ⊓ V) := M.presheaf.map (homOfLE inf_le_left).op x
    refine ⟨M.presheaf.germ (U ⊓ V) c ⟨hU, hV⟩ (b' • x'), ?_⟩
    erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    have h1 : (t.app (U ⊓ V)).hom x' = (1 : Γ(C, U ⊓ V)) := by
      have h1 := congr(($(t.mapPresheaf.naturality (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)).hom x)
      refine h1.trans ?_
      refine Eq.trans (congrArg (fun z => (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom z) hx) ?_
      exact map_one (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom
    have h2 : (t.app (U ⊓ V)).hom (b' • x') = (b' : Γ(C, U ⊓ V)) := by
      refine (Scheme.Modules.Hom.app_smul t b' x').trans ?_
      refine (congrArg (fun z => b' • z) h1).trans ?_
      exact mul_one b'
    refine Eq.trans (congrArg _ h2) ?_
    exact TopCat.Presheaf.germ_res_apply (structureModule C).presheaf
      (homOfLE (inf_le_right : U ⊓ V ≤ V)) c ⟨hU, hV⟩ b

lemma not_surjectiveAt_zero (i : S ⟶ C) (hi : IsZeroSection f t i) (s : S) :
    ¬ SurjectiveAt t (i s) := by
  rw [surjectiveAt_iff]
  rintro ⟨U, hU, x, hx⟩
  have h0 := app_eq_zero f t i (comp_comorph_eq_zero f t i hi.kills) U x
  rw [hx, map_one] at h0
  have : Nontrivial Γ(S, i ⁻¹ᵁ U) := by
    have : Nonempty (i ⁻¹ᵁ U) := ⟨⟨s, hU⟩⟩
    infer_instance
  exact one_ne_zero h0

lemma surj_of_mem_basicOpen {M : C.Modules} (t : M ⟶ structureModule C) (c : C)
    (U : C.Opens) (x : Γ(M, U)) (v : Γ(C, U)) (hv : (t.app U).hom x = v)
    (hc : c ∈ C.basicOpen v) : SurjectiveAt t c := by
  rw [surjectiveAt_iff]
  obtain ⟨w0, hw⟩ := (RingedSpace.isUnit_res_basicOpen C.toRingedSpace v).exists_left_inv
  let w : Γ(C, C.basicOpen v) := w0
  refine ⟨C.basicOpen v, hc, w • M.presheaf.map (homOfLE (C.basicOpen_le v)).op x, ?_⟩
  refine (Scheme.Modules.Hom.app_smul t w _).trans ?_
  have h1 := congr(($(t.mapPresheaf.naturality (homOfLE (C.basicOpen_le v)).op)).hom x)
  have h2 : (t.app (C.basicOpen v)).hom (M.presheaf.map (homOfLE (C.basicOpen_le v)).op x) =
      (C.presheaf.map (homOfLE (C.basicOpen_le v)).op).hom v := by
    refine h1.trans ?_
    exact congrArg (fun z => (C.presheaf.map (homOfLE (C.basicOpen_le v)).op).hom z) hv
  refine (congrArg (fun z => w • z) h2).trans ?_
  exact hw

/-- if `t` is not surjective at `c`, then `t` vanishes at the residue field -/
lemma residue_zero {M : C.Modules} (t : M ⟶ structureModule C) (c : C) (h : ¬ SurjectiveAt t c)
    (U : C.Opens) (x : Γ(M, U)) (v : Γ(C, U)) (hv : (t.app U).hom x = v) :
    ((C.fromSpecResidueField c).app U).hom v = 0 := by
  have hc : c ∉ C.basicOpen v := fun hc => h (surj_of_mem_basicOpen t c U x v hv hc)
  rw [← AlgebraicGeometry.basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen]
  ext p
  simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
  intro hp
  apply hc
  have hp' : C.fromSpecResidueField c p ∈ C.basicOpen v := hp
  rwa [Scheme.fromSpecResidueField_apply] at hp'

lemma comp_residue {M : C.Modules} (t : M ⟶ structureModule C) (c : C) (h : ¬ SurjectiveAt t c) :
    t ≫ comorph (C.fromSpecResidueField c) = 0 := by
  ext U x
  exact residue_zero t c h U x _ rfl

lemma nontrivial_stalk {M : C.Modules} (t : M ⟶ structureModule C) (c : C)
    (h : ¬ SurjectiveAt t c) : Nontrivial ((cokernel t).presheaf.stalk c) := by
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  let q : Γ(cokernel t, ⊤) := ((cokernel.π t).app ⊤).hom (1 : Γ(C, ⊤))
  have h0 : (cokernel t).presheaf.germ ⊤ c trivial q = (cokernel t).presheaf.germ ⊤ c trivial 0 :=
    Subsingleton.elim _ _
  obtain ⟨W, hW, i, j, hij⟩ := TopCat.Presheaf.germ_eq _ _ _ _ _ _ h0
  rw [map_zero] at hij
  have h1 : (cokernel t).presheaf.map i.op q = ((cokernel.π t).app W).hom (1 : Γ(C, W)) := by
    refine (congr(($((cokernel.π t).mapPresheaf.naturality i.op)).hom (1 : Γ(C, ⊤)))).symm.trans ?_
    exact congrArg (fun z => ((cokernel.π t).app W).hom z) (map_one (C.presheaf.map i.op).hom)
  have h2 : ((cokernel.π t).app W).hom (1 : Γ(C, W)) = 0 := h1.symm.trans hij
  have h3 := congr((($(cokernel.π_desc t _ (comp_residue t c h))).app W).hom (1 : Γ(C, W)))
  have h4 : ((C.fromSpecResidueField c).app W).hom (1 : Γ(C, W)) = 0 := by
    refine h3.symm.trans ?_
    refine (congrArg (fun z => ((cokernel.desc t _ (comp_residue t c h)).app W).hom z) h2).trans ?_
    exact map_zero _
  rw [map_one] at h4
  have : Nontrivial Γ(Spec (C.residueField c), (C.fromSpecResidueField c) ⁻¹ᵁ W) := by
    have : Nonempty ((C.fromSpecResidueField c) ⁻¹ᵁ W) := by
      obtain ⟨p⟩ : Nonempty (Spec (C.residueField c)) := inferInstance
      refine ⟨⟨p, ?_⟩⟩
      change C.fromSpecResidueField c p ∈ W
      rwa [Scheme.fromSpecResidueField_apply]
    infer_instance
  exact one_ne_zero h4

lemma subsingleton_stalk {M : C.Modules} (t : M ⟶ structureModule C) (c : C)
    (h : SurjectiveAt t c) : Subsingleton ((cokernel t).presheaf.stalk c) := by
  obtain ⟨U, hU, x, hx⟩ := (surjectiveAt_iff t c).1 h
  have hle : ∀ V : U.toScheme.Opens, U.ι ''ᵁ V ≤ U := fun V => by
    rintro _ ⟨y, _, rfl⟩; exact y.2
  have h0 : (Scheme.Modules.restrictFunctor U.ι).map (cokernel.π t) = 0 := by
    ext V b
    let b' : Γ(C, U.ι ''ᵁ V) := b
    have h1 : (t.app (U.ι ''ᵁ V)).hom (b' • M.presheaf.map (homOfLE (hle V)).op x) = b' := by
      refine (Scheme.Modules.Hom.app_smul t b' _).trans ?_
      have h1 := congr(($(t.mapPresheaf.naturality (homOfLE (hle V)).op)).hom x)
      have h2 : (t.app (U.ι ''ᵁ V)).hom (M.presheaf.map (homOfLE (hle V)).op x) =
          (1 : Γ(C, U.ι ''ᵁ V)) := by
        refine h1.trans ?_
        refine (congrArg (fun z => (C.presheaf.map (homOfLE (hle V)).op).hom z) hx).trans ?_
        exact map_one (C.presheaf.map (homOfLE (hle V)).op).hom
      refine (congrArg (fun z => b' • z) h2).trans ?_
      exact mul_one b'
    change ((cokernel.π t).app (U.ι ''ᵁ V)).hom b' = 0
    rw [← h1]
    exact congr((($(cokernel.condition t)).app (U.ι ''ᵁ V)).hom _)
  have h1 : 𝟙 ((Scheme.Modules.restrictFunctor U.ι).obj (cokernel t)) = 0 := by
    rw [← cancel_epi ((Scheme.Modules.restrictFunctor U.ι).map (cokernel.π t)), h0]
    simp
  have h2 : ∀ (V : U.toScheme.Opens) (z : Γ(cokernel t, U.ι ''ᵁ V)), z = 0 := fun V z =>
    congr((($h1).app V).hom z)
  refine ⟨fun a b => ?_⟩
  have key : ∀ a : (cokernel t).presheaf.stalk c, a = 0 := by
    intro a
    obtain ⟨V, hV, b, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ a
    have hle' : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) ≤ V := by
      rintro _ ⟨y, hy, rfl⟩; exact hy
    rw [← TopCat.Presheaf.germ_res_apply (cokernel t).presheaf (homOfLE hle') c ⟨⟨c, hU⟩, hV, rfl⟩ b]
    rw [h2 (U.ι ⁻¹ᵁ V) ((cokernel t).presheaf.map (homOfLE hle').op b), map_zero]
  rw [key a, key b]

lemma support_eq {M : C.Modules} (t : M ⟶ structureModule C) :
    support (cokernel t) = {c | SurjectiveAt t c}ᶜ := by
  ext c
  constructor
  · intro h h'
    have := subsingleton_stalk t c h'
    exact not_nontrivial_iff_subsingleton.2 this h
  · intro h
    exact nontrivial_stalk t c h

lemma appLE_eq_zero {T : Scheme.{u}} (a : T ⟶ C)
    (ha : ∀ (U : S.Opens) (e : Γ(E, U)), (a.app (f ⁻¹ᵁ U)).hom (adjointMap f t U e) = 0)
    (U : S.Opens) (V : T.Opens) (h : V ≤ a ⁻¹ᵁ f ⁻¹ᵁ U) (e : Γ(E, U)) :
    (a.appLE (f ⁻¹ᵁ U) V h).hom (adjointMap f t U e) = 0 := by
  rw [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply, ha, map_zero]

lemma ringHom_ext (hb : IsBundle E f t) (U : S.Opens) (hU : IsAffineOpen U) {A : Type u}
    [CommRing A] (g h : Γ(C, f ⁻¹ᵁ U) →+* A) (h1 : ∀ r, g ((f.app U).hom r) = h ((f.app U).hom r))
    (h2 : ∀ e, g (adjointMap f t U e) = h (adjointMap f t U e)) : g = h := by
  let := (f.app U).hom.toAlgebra
  ext y
  induction y using (hb.isSymmetricAlgebra U hU).induction with
  | algebraMap r => exact h1 r
  | ι x => exact h2 x
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

lemma hom_unique (hb : IsBundle E f t) {T : Scheme.{u}} (a b : T ⟶ C) (hab : a ≫ f = b ≫ f)
    (ha : ∀ (U : S.Opens) (e : Γ(E, U)), (a.app (f ⁻¹ᵁ U)).hom (adjointMap f t U e) = 0)
    (hb' : ∀ (U : S.Opens) (e : Γ(E, U)), (b.app (f ⁻¹ᵁ U)).hom (adjointMap f t U e) = 0) :
    a = b := by
  have := hb.isAffineHom
  refine Scheme.hom_ext_of_forall _ _ fun p => ?_
  obtain ⟨U, hU, hpU, -⟩ := exists_isAffineOpen_mem_and_subset (x := f (a p)) (U := ⊤) trivial
  have hpU' : f (b p) ∈ U := by
    have := congr($hab p)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at this
    rwa [← this]
  obtain ⟨V, hV, hpV, hVle⟩ := exists_isAffineOpen_mem_and_subset (x := p)
    (U := (a ⁻¹ᵁ f ⁻¹ᵁ U) ⊓ (b ⁻¹ᵁ f ⁻¹ᵁ U)) ⟨hpU, hpU'⟩
  have hVa : V ≤ a ⁻¹ᵁ f ⁻¹ᵁ U := fun x hx => (hVle hx).1
  have hVb : V ≤ b ⁻¹ᵁ f ⁻¹ᵁ U := fun x hx => (hVle hx).2
  have key : a.appLE (f ⁻¹ᵁ U) V hVa = b.appLE (f ⁻¹ᵁ U) V hVb := by
    apply CommRingCat.hom_ext
    apply ringHom_ext f t hb U hU
    · intro r
      have h1 : f.app U ≫ a.appLE (f ⁻¹ᵁ U) V hVa = f.app U ≫ b.appLE (f ⁻¹ᵁ U) V hVb := by
        refine (Scheme.Hom.comp_appLE a f U V hVa).symm.trans
          (Eq.trans ?_ (Scheme.Hom.comp_appLE b f U V hVb))
        simp only [hab]
      exact congr(($h1).hom r)
    · intro e
      rw [appLE_eq_zero f t a ha, appLE_eq_zero f t b hb']
  refine ⟨V, hpV, ?_⟩
  have h2 : hV.fromSpec ≫ a = hV.fromSpec ≫ b := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec a (hU.preimage f) hV hVa,
      ← IsAffineOpen.SpecMap_appLE_fromSpec b (hU.preimage f) hV hVb, key]
  rw [← hV.isoSpec_hom_fromSpec, Category.assoc, Category.assoc, h2]

lemma exists_retraction (hb : IsBundle E f t) (U : S.Opens) (hU : IsAffineOpen U) :
    ∃ ρ : Γ(C, f ⁻¹ᵁ U) ⟶ Γ(S, U), f.app U ≫ ρ = 𝟙 _ ∧ ∀ e, ρ.hom (adjointMap f t U e) = 0 := by
  let := (f.app U).hom.toAlgebra
  let g := (hb.isSymmetricAlgebra U hU).lift (0 : Γ(E, U) →ₗ[Γ(S, U)] Γ(S, U))
  refine ⟨CommRingCat.ofHom g.toRingHom, ?_, ?_⟩
  · ext r
    exact g.commutes r
  · intro e
    exact (hb.isSymmetricAlgebra U hU).lift_eq _ e

lemma exists_zeroSection (hb : IsBundle E f t) : ∃ i : S ⟶ C, IsZeroSection f t i := by
  have := hb.isAffineHom
  choose ρ h1 h2 using exists_retraction f t hb
  have hcompat : ∀ (U V : S.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U),
      C.presheaf.map (homOfLE (f.preimage_mono h)).op ≫ ρ V hV =
        ρ U hU ≫ S.presheaf.map (homOfLE h).op := by
    intro U V hU hV h
    apply CommRingCat.hom_ext
    apply ringHom_ext f t hb U hU
    · intro r
      have h3 : f.app U ≫ C.presheaf.map (homOfLE (f.preimage_mono h)).op ≫ ρ V hV =
          f.app U ≫ ρ U hU ≫ S.presheaf.map (homOfLE h).op := by
        rw [reassoc_of% (h1 U hU)]
        have := f.naturality (homOfLE h).op
        rw [← Category.assoc]
        refine (congrArg (· ≫ ρ V hV) this.symm).trans ?_
        rw [Category.assoc, h1, Category.comp_id]
      exact congr(($h3).hom r)
    · intro e
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply, h2,
        map_zero]
      rw [← adjointMap_map f t h e, h2]
  let c : Cocone (Scheme.AffineZariskiSite.toOpensFunctor S ⋙ S.presheaf.rightOp ⋙ Scheme.Spec) :=
    { pt := C
      ι := { app := fun U => Spec.map (ρ U.1 U.2) ≫ (U.2.preimage f).fromSpec
             naturality := by
              intro V U h
              have hVU : V.1 ≤ U.1 := Scheme.AffineZariskiSite.toOpens_mono h.le
              have h3 := hcompat U.1 V.1 U.2 V.2 hVU
              change Spec.map (S.presheaf.map (homOfLE hVU).op) ≫ Spec.map (ρ U.1 U.2) ≫
                (U.2.preimage f).fromSpec = (Spec.map (ρ V.1 V.2) ≫ (V.2.preimage f).fromSpec) ≫ 𝟙 _
              rw [← Spec.map_comp_assoc, ← h3, Spec.map_comp_assoc, Category.comp_id,
                (U.2.preimage f).map_fromSpec (V.2.preimage f)] } }
  let i : S ⟶ C := (Scheme.AffineZariskiSite.isColimitCocone S).desc c
  have hi : ∀ (U : S.Opens) (hU : IsAffineOpen U),
      hU.fromSpec ≫ i = Spec.map (ρ U hU) ≫ (hU.preimage f).fromSpec := fun U hU =>
    (Scheme.AffineZariskiSite.isColimitCocone S).fac c ⟨U, hU⟩
  have hif : i ≫ f = 𝟙 S := by
    refine (Scheme.AffineZariskiSite.isColimitCocone S).hom_ext fun U => ?_
    change U.2.fromSpec ≫ i ≫ f = U.2.fromSpec ≫ 𝟙 S
    rw [← Category.assoc, hi, Category.assoc,
      ← IsAffineOpen.SpecMap_appLE_fromSpec f U.2 (U.2.preimage f) le_rfl, ← Spec.map_comp_assoc,
      Scheme.Hom.appLE_eq_app, h1, Spec.map_id, Category.id_comp, Category.comp_id]
  have hle : ∀ V : S.Opens, V ≤ i ⁻¹ᵁ f ⁻¹ᵁ V := by
    intro V
    rw [← Scheme.Hom.comp_preimage, hif]
    exact le_rfl
  have hρ : ∀ (V : S.Opens) (hV : IsAffineOpen V), i.appLE (f ⁻¹ᵁ V) V (hle V) = ρ V hV := by
    intro V hV
    apply Spec.map_injective
    rw [← cancel_mono (hV.preimage f).fromSpec, ← hi,
      IsAffineOpen.SpecMap_appLE_fromSpec i (hV.preimage f) hV]
  refine ⟨i, hif, fun U e => ?_⟩
  apply TopCat.Presheaf.section_ext S.sheaf
  intro x hx
  have hx' : x ∈ U := by
    have : (i ≫ f) x ∈ U := hx
    rwa [hif] at this
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx'
  have hVU' : V ≤ i ⁻¹ᵁ f ⁻¹ᵁ U := (hle V).trans (i.preimage_mono (f.preimage_mono hVU))
  have h5 : (S.presheaf.map (homOfLE hVU').op).hom ((i.app (f ⁻¹ᵁ U)).hom (adjointMap f t U e)) = 0 := by
    change (i.appLE (f ⁻¹ᵁ U) V hVU').hom _ = 0
    have h6 : C.presheaf.map (homOfLE (f.preimage_mono hVU)).op ≫ i.appLE (f ⁻¹ᵁ V) V (hle V) =
        i.appLE (f ⁻¹ᵁ U) V hVU' := Scheme.Hom.map_appLE _ _ _
    rw [← h6, hρ V hV, CommRingCat.hom_comp, RingHom.comp_apply, ← adjointMap_map f t hVU e, h2]
  change (S.presheaf.germ _ x hx).hom _ = (S.presheaf.germ _ x hx).hom 0
  rw [← TopCat.Presheaf.germ_res S.presheaf (homOfLE hVU') x hxV]
  rw [CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply, h5, map_zero, map_zero, map_zero]

lemma range_eq (hb : IsBundle E f t) (i : S ⟶ C) (hi : IsZeroSection f t i) :
    (Set.range i)ᶜ = {c | SurjectiveAt t c} := by
  ext c
  constructor
  · intro hc
    by_contra h
    apply hc
    let g := C.fromSpecResidueField c
    have h1 : g = g ≫ f ≫ i := by
      apply hom_unique f t hb
      · rw [Category.assoc, Category.assoc, hi.comp_eq_id, Category.comp_id]
      · intro U e
        exact residue_zero t c h _ _ _ (adj_apply f t U e).symm
      · intro U e
        rw [← Category.assoc]
        have h3 := Scheme.Hom.comp_app (g ≫ f) i (f ⁻¹ᵁ U)
        refine (congr(($h3).hom (adjointMap f t U e))).trans ?_
        refine (congrArg (fun z => ((g ≫ f).app (i ⁻¹ᵁ f ⁻¹ᵁ U)).hom z) (hi.kills U e)).trans ?_
        exact map_zero _
    obtain ⟨p⟩ : Nonempty (Spec (C.residueField c)) := inferInstance
    refine ⟨f (g p), ?_⟩
    have h2 := congr($h1 p)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h2
    rw [← h2]
    exact Scheme.fromSpecResidueField_apply _ _
  · rintro h ⟨s, rfl⟩
    exact not_surjectiveAt_zero f t i hi s h

section algebra
variable {R R' M M' : Type u} [CommRing R] [CommRing R'] [AddCommGroup M] [AddCommGroup M']
  [Module R M] [Module R' M'] (σ : R →+* R') (g : M →+ M') (hg : ∀ a m, g (a • m) = σ a • g m)

lemma sym_ringHom_ext {A : Type*} [CommRing A] {φ ψ : SymmetricAlgebra R M →+* A}
    (h1 : ∀ r, φ (algebraMap R _ r) = ψ (algebraMap R _ r))
    (h2 : ∀ m, φ (SymmetricAlgebra.ι R M m) = ψ (SymmetricAlgebra.ι R M m)) : φ = ψ := by
  refine RingHom.ext fun y => ?_
  induction y using SymmetricAlgebra.induction with
  | algebraMap r => exact h1 r
  | ι x => exact h2 x
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- the map of symmetric algebras induced by a semilinear map -/
noncomputable def symMap : SymmetricAlgebra R M →+* SymmetricAlgebra R' M' :=
  letI : Algebra R (SymmetricAlgebra R' M') := ((algebraMap R' _).comp σ).toAlgebra
  (SymmetricAlgebra.lift (R := R) (A := SymmetricAlgebra R' M')
    { toFun := fun m => SymmetricAlgebra.ι R' M' (g m)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun a m => by
        rw [hg, map_smul, Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
        rfl }).toRingHom

lemma symMap_algebraMap (a : R) :
    symMap σ g hg (algebraMap R _ a) = algebraMap R' _ (σ a) := by
  let : Algebra R (SymmetricAlgebra R' M') := ((algebraMap R' _).comp σ).toAlgebra
  exact AlgHom.commutes (SymmetricAlgebra.lift (R := R) (A := SymmetricAlgebra R' M') _) a

lemma symMap_ι (m : M) :
    symMap σ g hg (SymmetricAlgebra.ι R M m) = SymmetricAlgebra.ι R' M' (g m) := by
  let : Algebra R (SymmetricAlgebra R' M') := ((algebraMap R' _).comp σ).toAlgebra
  exact SymmetricAlgebra.lift_ι_apply (R := R) (A := SymmetricAlgebra R' M') _ m

lemma sym_loc (r : R) (hloc : letI := σ.toAlgebra; IsLocalization.Away r R')
    (hs : ∀ m' : M', ∃ (n : ℕ) (m : M), σ r ^ n • m' = g m)
    (hi : ∀ m : M, g m = 0 → ∃ n : ℕ, r ^ n • m = 0) :
    letI := (symMap σ g hg).toAlgebra
    IsLocalization.Away (algebraMap R (SymmetricAlgebra R M) r) (SymmetricAlgebra R' M') := by
  let := σ.toAlgebra
  have hloc' : IsLocalization.Away r R' := hloc
  let : Module R M' := Module.compHom M' σ
  have : IsScalarTower R R' M' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let gl : M →ₗ[R] M' := { toFun := g, map_add' := map_add g, map_smul' := hg }
  have hpow : ∀ (n : ℕ) (m' : M'), r ^ n • m' = σ r ^ n • m' := fun n m' => by
    rw [← map_pow]; rfl
  have hunit : IsUnit (σ r) := IsLocalization.Away.algebraMap_isUnit (S := R') r
  have hgl : IsLocalizedModule (.powers r) gl := by
    constructor
    · rintro ⟨_, n, rfl⟩
      rw [Module.End.isUnit_iff]
      have h1 := hunit.pow n
      constructor
      · intro a b hab
        have hab' : σ r ^ n • a = σ r ^ n • b := by
          rw [← hpow, ← hpow]; exact hab
        exact h1.smul_left_cancel.1 hab'
      · intro b
        obtain ⟨v, hv⟩ := h1
        refine ⟨(↑v⁻¹ : R') • b, ?_⟩
        change r ^ n • ((↑v⁻¹ : R') • b) = b
        rw [hpow, ← hv, smul_smul, Units.mul_inv, one_smul]
    · intro y
      obtain ⟨n, m, h⟩ := hs y
      exact ⟨(m, ⟨r ^ n, n, rfl⟩), (hpow n y).trans h⟩
    · intro a b hab
      have h0 : g (a - b) = 0 := by rw [map_sub, sub_eq_zero]; exact hab
      obtain ⟨n, hn⟩ := hi _ h0
      refine ⟨⟨r ^ n, n, rfl⟩, ?_⟩
      rw [smul_sub, sub_eq_zero] at hn
      exact hn
  let φ := symMap σ g hg
  let := φ.toAlgebra
  let L := Localization.Away (algebraMap R (SymmetricAlgebra R M) r)
  have hL : IsUnit (algebraMap R L r) := by
    rw [IsScalarTower.algebraMap_apply R (SymmetricAlgebra R M) L]
    exact IsLocalization.Away.algebraMap_isUnit _
  let ψ0 : R' →+* L := IsLocalization.Away.lift (S := R') r (g := algebraMap R L) hL
  have hψ0 : ∀ a, ψ0 (σ a) = algebraMap R L a := fun a => IsLocalization.Away.lift_eq r hL a
  let : Algebra R' L := ψ0.toAlgebra
  have : IsScalarTower R R' L := .of_algebraMap_eq fun a => (hψ0 a).symm
  let ℓ0 : M →ₗ[R] L :=
    (IsScalarTower.toAlgHom R (SymmetricAlgebra R M) L).toLinearMap ∘ₗ SymmetricAlgebra.ι R M
  have hU : ∀ x : Submonoid.powers r, IsUnit (algebraMap R (Module.End R L) x) := by
    rintro ⟨_, n, rfl⟩
    have h2 : IsUnit (algebraMap R L (r ^ n)) := by rw [map_pow]; exact hL.pow n
    rw [Module.End.isUnit_iff]
    have h3 := IsUnit.isUnit_iff_mulLeft_bijective.1 h2
    convert h3 using 1
    ext x
    exact Algebra.smul_def (r ^ n) x
  let ℓ : M' →ₗ[R] L := IsLocalizedModule.lift (.powers r) gl ℓ0 hU
  have hℓ : ∀ m, ℓ (g m) = algebraMap _ L (SymmetricAlgebra.ι R M m) := fun m =>
    IsLocalizedModule.lift_apply (.powers r) gl ℓ0 hU m
  let ℓ' : M' →ₗ[R'] L := LinearMap.extendScalarsOfIsLocalization (.powers r) R' ℓ
  let ψ : SymmetricAlgebra R' M' →+* L := (SymmetricAlgebra.lift ℓ').toRingHom
  have hψ : ψ.comp φ = algebraMap _ L := by
    apply sym_ringHom_ext
    · intro a
      rw [RingHom.comp_apply, symMap_algebraMap]
      refine (AlgHom.commutes (SymmetricAlgebra.lift ℓ') (σ a)).trans ?_
      refine (hψ0 a).trans ?_
      exact IsScalarTower.algebraMap_apply R (SymmetricAlgebra R M) L a
    · intro m
      rw [RingHom.comp_apply, symMap_ι]
      refine (SymmetricAlgebra.lift_ι_apply (f := ℓ') (g m)).trans ?_
      exact hℓ m
  have hsurj : ∀ z : SymmetricAlgebra R' M', ∃ (n : ℕ) (x : SymmetricAlgebra R M),
      z * φ (algebraMap R _ r ^ n) = φ x := by
    intro z
    have hφr : ∀ n : ℕ, φ (algebraMap R _ r ^ n) = algebraMap R' _ (σ r ^ n) := fun n => by
      rw [map_pow, symMap_algebraMap, map_pow]
    induction z using SymmetricAlgebra.induction with
    | algebraMap a =>
      obtain ⟨n, b, h⟩ := IsLocalization.Away.surj r a
      refine ⟨n, algebraMap R _ b, ?_⟩
      rw [hφr, symMap_algebraMap, ← map_mul]
      exact congrArg _ h
    | ι m' =>
      obtain ⟨n, m, h⟩ := hs m'
      refine ⟨n, SymmetricAlgebra.ι R M m, ?_⟩
      rw [hφr, symMap_ι, ← h, map_smul, Algebra.smul_def, mul_comm]
    | mul a b ha hb =>
      obtain ⟨n, x, h⟩ := ha
      obtain ⟨k, y, h'⟩ := hb
      refine ⟨n + k, x * y, ?_⟩
      rw [pow_add, map_mul, map_mul, ← h, ← h']; ring
    | add a b ha hb =>
      obtain ⟨n, x, h⟩ := ha
      obtain ⟨k, y, h'⟩ := hb
      refine ⟨n + k, x * algebraMap R _ r ^ k + y * algebraMap R _ r ^ n, ?_⟩
      rw [pow_add, map_mul, map_add, map_mul, map_mul, ← h, ← h']; ring
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (φ (algebraMap R _ r ^ n))
    rw [map_pow, symMap_algebraMap]
    exact (hunit.map _).pow n
  · intro z
    obtain ⟨n, x, h⟩ := hsurj z
    exact ⟨(x, ⟨_, n, rfl⟩), h⟩
  · intro x y hxy
    have h1 : algebraMap _ L x = algebraMap _ L y := by
      rw [← hψ, RingHom.comp_apply, RingHom.comp_apply]
      exact congrArg ψ hxy
    exact IsLocalization.exists_of_eq (M := .powers (algebraMap R (SymmetricAlgebra R M) r)) h1
end algebra
section qc
variable {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U)

lemma image_le (W : (Spec Γ(S, U)).Opens) : hU.fromSpec ''ᵁ W ≤ U := by
  refine (Scheme.Hom.image_le_opensRange _ _).trans ?_
  rw [hU.opensRange_fromSpec]

lemma qc_scalar (W : (Spec Γ(S, U)).Opens) :
    (Scheme.ΓSpecIso Γ(S, U)).inv ≫ (Spec Γ(S, U)).presheaf.map W.leTop.op ≫
      (hU.fromSpec.appIso W).inv = S.presheaf.map (homOfLE (image_le hU W)).op := by
  rw [← Category.assoc, Iso.comp_inv_eq, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE,
    Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  rfl

variable (E : S.Modules)

lemma qc_smul (W : (Spec Γ(S, U)).Opens) (r : Γ(S, U)) (n : ℕ)
    (x : Γ((Scheme.Modules.restrictFunctor hU.fromSpec).obj E, W)) (y : Γ(E, hU.fromSpec ''ᵁ W))
    (hxy : y = x) :
    r ^ n • x = ((S.presheaf.map (homOfLE (image_le hU W)).op).hom r ^ n • y :
      Γ(E, hU.fromSpec ''ᵁ W)) := by
  subst hxy
  rw [← map_pow, ← qc_scalar hU W]
  rfl

include hU in
lemma qc_loc [E.IsQuasicoherent] (r : Γ(S, U)) :
    (∀ m' : Γ(E, S.basicOpen r), ∃ (n : ℕ) (m : Γ(E, U)),
      (S.presheaf.map (homOfLE (S.basicOpen_le r)).op).hom r ^ n • m' =
        (E.presheaf.map (homOfLE (S.basicOpen_le r)).op).hom m) ∧
    ∀ m : Γ(E, U), (E.presheaf.map (homOfLE (S.basicOpen_le r)).op).hom m = 0 →
      ∃ n : ℕ, r ^ n • m = 0 := by
  let N := (Scheme.Modules.restrictFunctor hU.fromSpec).obj E
  have hN : N.IsQuasicoherent := inferInstance
  have hloc := (isIso_fromTildeΓ_iff_isLocalizing N).1 inferInstance r
  obtain ⟨W, hW⟩ : ∃ W : (Spec Γ(S, U)).Opens, W = PrimeSpectrum.basicOpen r := ⟨_, rfl⟩
  have hs : ∀ y : Γ(N, W), ∃ (n : ℕ) (x : Γ(N, ⊤)),
      r ^ n • y = (N.presheaf.map W.leTop.op).hom x := by
    subst hW
    intro y
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, h⟩ := hloc.surj (y := y)
    exact ⟨n, x, h⟩
  have hi : ∀ x : Γ(N, ⊤), (N.presheaf.map W.leTop.op).hom x = 0 → ∃ n : ℕ, r ^ n • x = 0 := by
    subst hW
    intro x hx
    obtain ⟨⟨_, n, rfl⟩, h⟩ := hloc.exists_of_eq (x₁ := x) (x₂ := (0 : Γ(N, ⊤)))
      (hx.trans (map_zero _).symm)
    have h' : r ^ n • x = r ^ n • (0 : Γ(N, ⊤)) := h
    exact ⟨n, by rw [h', smul_zero]⟩
  have hT : hU.fromSpec ''ᵁ ⊤ = U := by
    rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]
  have hD : hU.fromSpec ''ᵁ W = S.basicOpen r := by
    rw [hW]; exact hU.fromSpec_image_basicOpen r
  have comp : ∀ (A B C : S.Opens) (h1 : B ≤ A) (h2 : C ≤ B) (x : Γ(E, A)),
      (E.presheaf.map (homOfLE h2).op).hom ((E.presheaf.map (homOfLE h1).op).hom x) =
        (E.presheaf.map (homOfLE (h2.trans h1)).op).hom x := by
    intro A B C h1 h2 x
    rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp]
    rfl
  have compS : ∀ (A B C : S.Opens) (h1 : B ≤ A) (h2 : C ≤ B) (x : Γ(S, A)),
      (S.presheaf.map (homOfLE h2).op).hom ((S.presheaf.map (homOfLE h1).op).hom x) =
        (S.presheaf.map (homOfLE (h2.trans h1)).op).hom x := by
    intro A B C h1 h2 x
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have ids : ∀ (A : S.Opens) (h : A ≤ A) (x : Γ(E, A)), (E.presheaf.map (homOfLE h).op).hom x = x := by
    intro A h x
    have : (homOfLE h).op = 𝟙 _ := rfl
    rw [this, CategoryTheory.Functor.map_id]; rfl
  have idsS : ∀ (A : S.Opens) (h : A ≤ A) (x : Γ(S, A)), (S.presheaf.map (homOfLE h).op).hom x = x := by
    intro A h x
    have : (homOfLE h).op = 𝟙 _ := rfl
    rw [this, CategoryTheory.Functor.map_id]; rfl
  have hDT : hU.fromSpec ''ᵁ W ≤ hU.fromSpec ''ᵁ ⊤ := Scheme.Hom.image_mono _ le_top
  constructor
  · intro m'
    let m1' : Γ(E, hU.fromSpec ''ᵁ W) := (E.presheaf.map (homOfLE hD.le).op).hom m'
    obtain ⟨n, m1, h⟩ := hs m1'
    let m2 : Γ(E, hU.fromSpec ''ᵁ ⊤) := m1
    refine ⟨n, (E.presheaf.map (homOfLE hT.ge).op).hom m2, ?_⟩
    have h' : ((S.presheaf.map (homOfLE (image_le hU W)).op).hom r ^ n • m1' :
        Γ(E, hU.fromSpec ''ᵁ W)) = (E.presheaf.map (homOfLE hDT).op).hom m2 :=
      (qc_smul hU E _ r n m1' m1' rfl).symm.trans h
    have h2 := congrArg (E.presheaf.map (homOfLE hD.ge).op).hom h'
    rw [comp] at h2 ⊢
    refine Eq.trans ?_ h2
    refine Eq.trans ?_ (Scheme.Modules.map_smul E (homOfLE hD.ge) _ m1').symm
    refine congrArg₂ (· • ·) ?_ ?_
    · refine Eq.trans ?_ (map_pow (S.presheaf.map (homOfLE hD.ge).op).hom _ n).symm
      rw [compS]
    · exact ((comp _ _ _ hD.le hD.ge m').trans (ids _ _ m')).symm
  · intro m hm
    let m2 : Γ(E, hU.fromSpec ''ᵁ ⊤) := (E.presheaf.map (homOfLE hT.le).op).hom m
    have h0 : (E.presheaf.map (homOfLE hDT).op).hom m2 = 0 := by
      rw [comp, ← comp _ _ _ (S.basicOpen_le r) hD.le, hm, map_zero]
    obtain ⟨n, h⟩ := hi m2 h0
    refine ⟨n, ?_⟩
    have h' : ((S.presheaf.map (homOfLE (image_le hU ⊤)).op).hom r ^ n • m2 :
        Γ(E, hU.fromSpec ''ᵁ ⊤)) = 0 :=
      (qc_smul hU E _ r n m2 m2 rfl).symm.trans h
    have h2 := congrArg (E.presheaf.map (homOfLE hT.ge).op).hom h'
    rw [map_zero] at h2
    refine Eq.trans ?_ h2
    refine Eq.trans ?_ (Scheme.Modules.map_smul E (homOfLE hT.ge) _ m2).symm
    refine congrArg₂ (· • ·) ?_ ?_
    · refine Eq.trans ?_ (map_pow (S.presheaf.map (homOfLE hT.ge).op).hom _ n).symm
      rw [compS, idsS]
    · exact ((comp _ _ _ hT.le hT.ge m).trans (ids _ _ m)).symm
end qc
section glue
open Scheme.AffineZariskiSite
variable {S : Scheme.{u}} (E : S.Modules)

/-- restriction of sections of the symmetric algebra -/
noncomputable def symRes {U V : S.Opens} (h : V ≤ U) :
    SymmetricAlgebra Γ(S, U) Γ(E, U) →+* SymmetricAlgebra Γ(S, V) Γ(E, V) :=
  symMap (S.presheaf.map (homOfLE h).op).hom (E.presheaf.map (homOfLE h).op).hom
    (fun a m => Scheme.Modules.map_smul E (homOfLE h) a m)

lemma symRes_algebraMap {U V : S.Opens} (h : V ≤ U) (a : Γ(S, U)) :
    symRes E h (algebraMap _ _ a) = algebraMap _ _ ((S.presheaf.map (homOfLE h).op).hom a) :=
  symMap_algebraMap _ _ _ a

lemma symRes_ι {U V : S.Opens} (h : V ≤ U) (m : Γ(E, U)) :
    symRes E h (SymmetricAlgebra.ι _ _ m) =
      SymmetricAlgebra.ι _ _ ((E.presheaf.map (homOfLE h).op).hom m) :=
  symMap_ι _ _ _ m

/-- the presheaf of symmetric algebras on the affine opens -/
noncomputable def symF : S.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of (SymmetricAlgebra Γ(S, U.unop.1) Γ(E, U.unop.1))
  map {U V} h := CommRingCat.ofHom (symRes E (toOpens_mono h.unop.le))
  map_id U := by
    apply CommRingCat.hom_ext
    apply sym_ringHom_ext
    · intro r
      refine (symRes_algebraMap E _ r).trans ?_
      have : (S.presheaf.map (homOfLE (le_refl U.unop.1)).op).hom r = r :=
        congr(($(S.presheaf.map_id (op U.unop.1))).hom r)
      exact congrArg _ this
    · intro r
      refine (symRes_ι E _ r).trans ?_
      have : (E.presheaf.map (homOfLE (le_refl U.unop.1)).op).hom r = r :=
        congr(($(E.presheaf.map_id (op U.unop.1))).hom r)
      exact congrArg _ this
  map_comp {U V W} h k := by
    have hV := toOpens_mono h.unop.le
    have hW := toOpens_mono k.unop.le
    apply CommRingCat.hom_ext
    apply sym_ringHom_ext
    · intro r
      refine (symRes_algebraMap E _ r).trans ?_
      refine Eq.trans ?_ (congrArg (symRes E hW) (symRes_algebraMap E hV r)).symm
      refine Eq.trans ?_ (symRes_algebraMap E hW _).symm
      exact congrArg _ congr(($(S.presheaf.map_comp (homOfLE hV).op (homOfLE hW).op)).hom r)
    · intro r
      refine (symRes_ι E _ r).trans ?_
      refine Eq.trans ?_ (congrArg (symRes E hW) (symRes_ι E hV r)).symm
      refine Eq.trans ?_ (symRes_ι E hW _).symm
      exact congrArg _ congr(($(E.presheaf.map_comp (homOfLE hV).op (homOfLE hW).op)).hom r)

noncomputable def symα : (toOpensFunctor S).op ⋙ S.presheaf ⟶ symF E where
  app U := CommRingCat.ofHom (algebraMap Γ(S, U.unop.1) (SymmetricAlgebra Γ(S, U.unop.1) Γ(E, U.unop.1)))
  naturality {U V} h := by
    apply CommRingCat.hom_ext
    ext r
    exact (symRes_algebraMap E (toOpens_mono h.unop.le) r).symm

lemma coeq [E.IsQuasicoherent] : (symα E).Coequifibered := by
  refine coequifibered_iff_forall_isLocalizationAway.mpr fun U r => ?_
  have h := qc_loc U.2 E r
  exact sym_loc (S.presheaf.map (homOfLE (S.basicOpen_le r)).op).hom
    (E.presheaf.map (homOfLE (S.basicOpen_le r)).op).hom
    (fun a m => Scheme.Modules.map_smul E (homOfLE (S.basicOpen_le r)) a m) r
    (U.2.isLocalization_basicOpen r) h.1 h.2

lemma aux0 {U : S.Opens} (hU : IsAffineOpen U) {A : CommRingCat.{u}} (a : Γ(S, U) ⟶ A)
    (g : Spec A ⟶ S) (hg : g = Spec.map a ≫ hU.fromSpec) (h : ⊤ ≤ g ⁻¹ᵁ U) :
    g.appLE U ⊤ h = a ≫ (Scheme.ΓSpecIso A).inv := by
  subst hg
  have h' : ⊤ ≤ Spec.map a ⁻¹ᵁ hU.fromSpec ⁻¹ᵁ U := h
  rw [Scheme.Hom.comp_appLE, hU.fromSpec_app_self, Category.assoc, Scheme.ΓSpecIso_inv_naturality]
  refine congrArg (fun z => (Scheme.ΓSpecIso Γ(S, U)).inv ≫ z) ?_
  exact (Scheme.Hom.map_appLE (Spec.map a) h' _).trans (Scheme.Hom.appLE_eq_app _)

lemma aux1 {C : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U) {A : CommRingCat.{u}}
    (a : Γ(S, U) ⟶ A) (j : Spec A ⟶ C) (f : C ⟶ S) (hjf : j ≫ f = Spec.map a ≫ hU.fromSpec)
    (hT : ⊤ ≤ j ⁻¹ᵁ f ⁻¹ᵁ U) :
    f.app U ≫ j.appLE (f ⁻¹ᵁ U) ⊤ hT ≫ (Scheme.ΓSpecIso A).hom = a := by
  rw [← Category.assoc, ← Iso.eq_comp_inv]
  exact (Scheme.Hom.comp_appLE j f U ⊤ hT).symm.trans (aux0 hU a (j ≫ f) hjf hT)

lemma aux2 {C : Scheme.{u}} {A B : CommRingCat.{u}} (a : A ⟶ B) (j : Spec A ⟶ C) (j' : Spec B ⟶ C)
    (hj : Spec.map a ≫ j = j') {U V : C.Opens} (h : V ≤ U) (hT : ⊤ ≤ j ⁻¹ᵁ U) (hT' : ⊤ ≤ j' ⁻¹ᵁ V) :
    C.presheaf.map (homOfLE h).op ≫ j'.appLE V ⊤ hT' ≫ (Scheme.ΓSpecIso B).hom =
      (j.appLE U ⊤ hT ≫ (Scheme.ΓSpecIso A).hom) ≫ a := by
  subst hj
  rw [Category.assoc, ← Scheme.ΓSpecIso_naturality, ← Category.assoc, ← Category.assoc,
    Scheme.Hom.map_appLE]
  congr 1

lemma exists_data [E.IsQuasicoherent] : ∃ (C : Scheme.{u}) (f : C ⟶ S) (_ : IsAffineHom f)
    (κ : ∀ U : S.AffineZariskiSite, Γ(C, f ⁻¹ᵁ U.1) ≅ (symF E).obj (op U)),
    (∀ U, f.app U.1 ≫ (κ U).hom = (symα E).app (op U)) ∧
    ∀ (U V : S.AffineZariskiSite) (h : V ≤ U),
      C.presheaf.map (homOfLE (f.preimage_mono (toOpens_mono h))).op ≫ (κ V).hom =
        (κ U).hom ≫ (symF E).map (homOfLE h).op := by
  let D := relativeGluingData (coeq E)
  have : (D.functor ⋙ Scheme.forget).IsLocallyDirected :=
    Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..
  let C := D.glued
  let f : C ⟶ S := D.toBase
  let j : ∀ U : S.AffineZariskiSite, Spec ((symF E).obj (op U)) ⟶ C := fun U => colimit.ι D.functor U
  have hj : ∀ U, IsOpenImmersion (j U) := fun U => D.cover.map_prop U
  have hjf : ∀ U, j U ≫ f = Spec.map ((symα E).app (op U)) ≫ U.2.fromSpec := by
    intro U
    refine (D.ι_toBase U).trans ?_
    have h : D.natTrans.app U = Spec.map ((symα E).app (op U)) ≫ U.2.isoSpec.inv := rfl
    exact (congrArg (· ≫ U.1.ι) h).trans (Category.assoc _ _ _)
  have hr : ∀ U : S.AffineZariskiSite, f ⁻¹ᵁ U.1 = (j U).opensRange := by
    intro U
    have := D.toBase_preimage_eq_opensRange_ι U
    refine Eq.trans ?_ this
    congr 1
    exact (Scheme.Opens.opensRange_ι U.1).symm
  have hjm : ∀ (U V : S.AffineZariskiSite) (h : V ≤ U),
      Spec.map ((symF E).map (homOfLE h).op) ≫ j U = j V := fun U V h =>
    colimit.w D.functor (homOfLE h)
  have hT : ∀ U : S.AffineZariskiSite, ⊤ ≤ j U ⁻¹ᵁ f ⁻¹ᵁ U.1 := by
    intro U
    rw [hr U, Scheme.Hom.preimage_opensRange]
  let k : ∀ U : S.AffineZariskiSite, Γ(C, f ⁻¹ᵁ U.1) ⟶ (symF E).obj (op U) := fun U =>
    (j U).appLE (f ⁻¹ᵁ U.1) ⊤ (hT U) ≫ (Scheme.ΓSpecIso _).hom
  have hk : ∀ U, IsIso (k U) := by
    intro U
    have h1 : IsIso ((j U).app (f ⁻¹ᵁ U.1)) := (j U).isIso_app _ (hr U).le
    have h2 : IsIso (homOfLE (hT U)) := ⟨homOfLE le_top, rfl, rfl⟩
    have h3 : IsIso ((j U).appLE (f ⁻¹ᵁ U.1) ⊤ (hT U)) := by
      rw [Scheme.Hom.appLE]; infer_instance
    infer_instance
  refine ⟨C, f, ?_, fun U => @asIso _ _ _ _ (k U) (hk U), ?_, ?_⟩
  · apply isAffineHom_of_forall_exists_isAffineOpen
    intro x
    obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    refine ⟨U, hx, hU, ?_⟩
    have h3 := hj ⟨U, hU⟩
    have h4 := isAffineOpen_opensRange (j ⟨U, hU⟩)
    rw [← hr ⟨U, hU⟩] at h4
    exact h4
  · intro U
    exact aux1 U.2 _ (j U) f (hjf U) (hT U)
  · intro U V h
    exact aux2 _ (j U) (j V) (hjm U V h) _ (hT U) (hT V)
end glue

section final
open Scheme.AffineZariskiSite
variable {S : Scheme.{u}} (E : S.Modules)

lemma exists_bundle [E.IsQuasicoherent] : ∃ (C : Scheme.{u}) (f : C ⟶ S)
    (t : (Scheme.Modules.pullback f).obj E ⟶ structureModule C), IsBundle E f t := by
  obtain ⟨C, f, hf, κ, h1, h2⟩ := exists_data E
  let P : S.Modules := (Scheme.Modules.pushforward f).obj (structureModule C)
  let P' : TopCat.Sheaf Ab S := ⟨P.presheaf, P.isSheaf⟩
  let b : ∀ U : S.AffineZariskiSite, Γ(E, U.1) →+ Γ(C, f ⁻¹ᵁ U.1) := fun U =>
    (κ U).inv.hom.toAddMonoidHom.comp (SymmetricAlgebra.ι Γ(S, U.1) Γ(E, U.1)).toAddMonoidHom
  have hb : ∀ U m, (κ U).hom.hom (b U m) = SymmetricAlgebra.ι Γ(S, U.1) Γ(E, U.1) m := fun U m =>
    congr(($((κ U).inv_hom_id)).hom (SymmetricAlgebra.ι Γ(S, U.1) Γ(E, U.1) m))
  have hinj : ∀ U, Function.Injective (κ U).hom.hom := fun U x y hxy => by
    have h3 : ∀ z, (κ U).inv.hom ((κ U).hom.hom z) = z := fun z =>
      congr(($((κ U).hom_inv_id)).hom z)
    rw [← h3 x, ← h3 y, hxy]
  have hbres : ∀ (U V : S.AffineZariskiSite) (h : V ≤ U) (m : Γ(E, U.1)),
      b V ((E.presheaf.map (homOfLE (toOpens_mono h)).op).hom m) =
        (C.presheaf.map (homOfLE (f.preimage_mono (toOpens_mono h))).op).hom (b U m) := by
    intro U V h m
    apply hinj
    rw [hb]
    have h3 := congr(($(h2 U V h)).hom (b U m))
    refine Eq.trans ?_ h3.symm
    refine Eq.trans ?_ (congrArg (symRes E (toOpens_mono h)) (hb U m)).symm
    exact (symRes_ι E (toOpens_mono h) m).symm
  have hbsmul : ∀ U (r : Γ(S, U.1)) m, b U (r • m) = (f.app U.1).hom r * b U m := by
    intro U r m
    apply hinj
    rw [hb, map_mul, hb, map_smul, Algebra.smul_def]
    exact congrArg (· * _) congr(($(h1 U)).hom r).symm
  let β : (toOpensFunctor S).op ⋙ E.presheaf ⟶ (toOpensFunctor S).op ⋙ P'.obj :=
    { app := fun U => AddCommGrpCat.ofHom (b U.unop)
      naturality := fun U V h => by
        ext m
        exact hbres U.unop V.unop h.unop.le m }
  let W : E.presheaf ⟶ P'.obj := Functor.IsCoverDense.restrictHomEquivHom (G := toOpensFunctor S) β
  let Wf : ∀ U : S.Opens, Γ(E, U) →+ Γ(C, f ⁻¹ᵁ U) := fun U => (W.app (op U)).hom
  have hW : ∀ (U : S.AffineZariskiSite) (m : Γ(E, U.1)), Wf U.1 m = b U m := by
    intro U m
    have h3 := (Functor.IsCoverDense.restrictHomEquivHom (G := toOpensFunctor S)
      (ℱ := E.presheaf) (ℱ' := P')).symm_apply_apply β
    exact congr((($h3).app (op U)).hom m)
  have hWres : ∀ (U V : S.Opens) (h : V ≤ U) (m : Γ(E, U)),
      (C.presheaf.map (homOfLE (f.preimage_mono h)).op).hom (Wf U m) =
        Wf V ((E.presheaf.map (homOfLE h).op).hom m) := by
    intro U V h m
    exact congr(($(W.naturality (homOfLE h).op)).hom m).symm
  have hWsmul : ∀ (U : S.Opens) (r : Γ(S, U)) (m : Γ(E, U)),
      Wf U (r • m) = (f.app U).hom r * Wf U m := by
    intro U r m
    apply TopCat.Presheaf.section_ext C.sheaf
    intro x hx
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := f x) (U := U) hx
    have hVU' : V ≤ U := hVU
    have h5 : (C.presheaf.map (homOfLE (f.preimage_mono hVU')).op).hom (Wf U (r • m)) =
        (C.presheaf.map (homOfLE (f.preimage_mono hVU')).op).hom
          ((f.app U).hom r * Wf U m) := by
      rw [map_mul, hWres U V hVU', hWres U V hVU']
      have h6 : (E.presheaf.map (homOfLE hVU').op).hom (r • m) =
          ((S.presheaf.map (homOfLE hVU').op).hom r • (E.presheaf.map (homOfLE hVU').op).hom m :
            Γ(E, V)) := Scheme.Modules.map_smul E (homOfLE hVU') r m
      rw [h6]
      refine ((hW ⟨V, hV⟩ _).trans (hbsmul ⟨V, hV⟩ _ _)).trans ?_
      refine congrArg₂ (fun y z => y * z) ?_ (hW ⟨V, hV⟩ _).symm
      exact congr(($(f.naturality (homOfLE hVU').op)).hom r)
    change (C.presheaf.germ _ x hx).hom _ = (C.presheaf.germ _ x hx).hom _
    rw [← TopCat.Presheaf.germ_res C.presheaf (homOfLE (f.preimage_mono hVU')) x hxV]
    exact congrArg (C.presheaf.germ _ x hxV).hom h5
  let w : E ⟶ P := ⟨PresheafOfModules.homMk W (fun U r m => hWsmul U.unop r m)⟩
  let t := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv E (structureModule C)).symm w
  have ht : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv E (structureModule C) t = w :=
    Equiv.apply_symm_apply _ _
  refine ⟨C, f, t, hf, fun U hU => ?_⟩
  let := (f.app U).hom.toAlgebra
  have hadj : ∀ m, adjointMap f t U m = b ⟨U, hU⟩ m := by
    intro m
    refine Eq.trans ?_ (hW ⟨U, hU⟩ m)
    exact congr((($ht).app U).hom m)
  let e : SymmetricAlgebra Γ(S, U) Γ(E, U) ≃ₐ[Γ(S, U)] Γ(C, f ⁻¹ᵁ U) :=
    AlgEquiv.ofRingEquiv (f := (κ ⟨U, hU⟩).symm.commRingCatIsoToRingEquiv) (fun r => by
      apply hinj ⟨U, hU⟩
      refine (congr(($((κ ⟨U, hU⟩).inv_hom_id)).hom (algebraMap Γ(S, U)
        (SymmetricAlgebra Γ(S, U) Γ(E, U)) r))).trans ?_
      exact congr(($(h1 ⟨U, hU⟩)).hom r).symm)
  refine IsSymmetricAlgebra.of_equiv e ?_
  ext m
  exact (hadj m).symm
end final

end OMA.P_mo_343060_c2

open OMA.S_mo_343060_c2 OMA.P_mo_343060_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_343060_c2.main := by
  intro S E hE
  refine ⟨exists_bundle E, fun C f t hb => ⟨?_, fun i hi => ?_⟩⟩
  · obtain ⟨i, hi⟩ := exists_zeroSection f t hb
    exact ⟨i, hi, fun i' hi' => hom_unique f t hb i' i
      (hi'.comp_eq_id.trans hi.comp_eq_id.symm) hi'.kills hi.kills⟩
  · have h := range_eq f t hb i hi
    refine ⟨h, ?_⟩
    rw [support_eq, ← h, compl_compl]
