import OMAStatements.S_mo_40717

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CochainComplex HomComplex
open OMA.S_mo_40717

namespace OMA.P_mo_40717

universe u v w

/-! Part 1: Extension by zero along an open immersion -/

section TruncPre

variable {X : Scheme.{u}}

/-- Zero module over a ring in universe `u`. -/
abbrev zeroMod (R : RingCat.{u}) : ModuleCat.{u} R := ModuleCat.of R PUnit.{u + 1}

lemma isZero_zeroMod (R : RingCat.{u}) : IsZero (zeroMod R) :=
  IsZero.of_iso (isZero_zero _)
    { hom := 0
      inv := 0
      hom_inv_id := by ext
      inv_hom_id := by apply IsZero.eq_of_src (isZero_zero _) }

open Classical in
/-- Truncate a presheaf of modules to a downward-closed family of opens. -/
noncomputable def truncPreObj (S : X.Opens → Prop)
    (hS : ∀ {U V : X.Opens}, U ≤ V → S V → S U)
    (P : PresheafOfModules.{u} X.ringCatSheaf.obj) :
    PresheafOfModules.{u} X.ringCatSheaf.obj where
  obj W := if S W.unop then P.obj W else zeroMod _
  map {W₁ W₂} f :=
    if h₁ : S W₁.unop then
      (eqToIso (show (if S W₁.unop then P.obj W₁ else zeroMod _) = P.obj W₁ from if_pos h₁)).hom ≫
        P.map f ≫
        (ModuleCat.restrictScalars _).map
          (eqToIso (show (if S W₂.unop then P.obj W₂ else zeroMod _) = P.obj W₂ from
            if_pos (hS (leOfHom f.unop) h₁))).inv
    else 0
  map_id W := by
    by_cases h : S W.unop
    · have e : (if S W.unop then P.obj W else zeroMod _) = P.obj W := if_pos h
      simp only [dif_pos h, P.map_id]
      ext x
      change (eqToIso e).inv ((eqToIso e).hom x) = x
      exact CategoryTheory.congr_fun (Iso.hom_inv_id (eqToIso e)) x
    · have e : (if S W.unop then P.obj W else zeroMod _) = zeroMod _ := if_neg h
      simp only [dif_neg h]
      apply IsZero.eq_of_src
      exact (isZero_zeroMod _).of_iso (eqToIso e)
  map_comp {W₁ W₂ W₃} f g := by
    by_cases h₁ : S W₁.unop
    · have h₂ : S W₂.unop := hS (leOfHom f.unop) h₁
      have h₃ : S W₃.unop := hS (leOfHom g.unop) h₂
      have e₁ : (if S W₁.unop then P.obj W₁ else zeroMod _) = P.obj W₁ := if_pos h₁
      have e₂ : (if S W₂.unop then P.obj W₂ else zeroMod _) = P.obj W₂ := if_pos h₂
      have e₃ : (if S W₃.unop then P.obj W₃ else zeroMod _) = P.obj W₃ := if_pos h₃
      simp only [dif_pos h₁, dif_pos h₂]
      ext x
      have hcomp := PresheafOfModules.map_comp_apply P f g ((eqToIso e₁).hom x)
      have hmid : (eqToIso e₂).hom ((eqToIso e₂).inv (P.map f ((eqToIso e₁).hom x))) =
          P.map f ((eqToIso e₁).hom x) :=
        CategoryTheory.congr_fun (Iso.inv_hom_id (eqToIso e₂)) _
      change (eqToIso e₃).inv (P.map (f ≫ g) ((eqToIso e₁).hom x)) =
        (eqToIso e₃).inv (P.map g ((eqToIso e₂).hom ((eqToIso e₂).inv (P.map f ((eqToIso e₁).hom x)))))
      rw [hmid, hcomp]
    · have e₁ : (if S W₁.unop then P.obj W₁ else zeroMod _) = zeroMod _ := if_neg h₁
      simp only [dif_neg h₁]
      apply IsZero.eq_of_src
      exact (isZero_zeroMod _).of_iso (eqToIso e₁)

open Classical in
noncomputable def truncPreIsoPos (S : X.Opens → Prop)
    (hS : ∀ {U V : X.Opens}, U ≤ V → S V → S U)
    (P : PresheafOfModules.{u} X.ringCatSheaf.obj) (W : X.Opensᵒᵖ) (h : S W.unop) :
    (truncPreObj S hS P).obj W ≅ P.obj W :=
  eqToIso (if_pos h)

open Classical in
noncomputable def truncPreIsoNeg (S : X.Opens → Prop)
    (hS : ∀ {U V : X.Opens}, U ≤ V → S V → S U)
    (P : PresheafOfModules.{u} X.ringCatSheaf.obj) (W : X.Opensᵒᵖ) (h : ¬ S W.unop) :
    (truncPreObj S hS P).obj W ≅ zeroMod (X.ringCatSheaf.obj.obj W) :=
  eqToIso (if_neg h)

open Classical in
/-- Functorial truncation of a presheaf of modules to a downward-closed family of opens. -/
noncomputable def truncPre (S : X.Opens → Prop)
    (hS : ∀ {U V : X.Opens}, U ≤ V → S V → S U) :
    PresheafOfModules.{u} X.ringCatSheaf.obj ⥤ PresheafOfModules.{u} X.ringCatSheaf.obj where
  obj := truncPreObj S hS
  map {P Q} φ :=
    { app := fun W =>
        if h : S W.unop then
          (truncPreIsoPos S hS P W h).hom ≫ φ.app W ≫ (truncPreIsoPos S hS Q W h).inv
        else 0
      naturality := fun {W₁ W₂} f => by
        by_cases h₁ : S W₁.unop
        · have h₂ : S W₂.unop := hS (leOfHom f.unop) h₁
          have eP₁ : (if S W₁.unop then P.obj W₁ else zeroMod _) = P.obj W₁ := if_pos h₁
          have eP₂ : (if S W₂.unop then P.obj W₂ else zeroMod _) = P.obj W₂ := if_pos h₂
          have eQ₁ : (if S W₁.unop then Q.obj W₁ else zeroMod _) = Q.obj W₁ := if_pos h₁
          have eQ₂ : (if S W₂.unop then Q.obj W₂ else zeroMod _) = Q.obj W₂ := if_pos h₂
          dsimp only [truncPreObj, truncPreIsoPos]
          erw [dif_pos h₁, dif_pos h₁, dif_pos h₁, dif_pos h₂]
          ext x
          have hnat : φ.app W₂ (P.map f ((eqToIso eP₁).hom x)) =
              Q.map f (φ.app W₁ ((eqToIso eP₁).hom x)) :=
            CategoryTheory.congr_fun (φ.naturality f) ((eqToIso eP₁).hom x)
          have hmidP : (eqToIso eP₂).hom ((eqToIso eP₂).inv (P.map f ((eqToIso eP₁).hom x))) =
              P.map f ((eqToIso eP₁).hom x) :=
            CategoryTheory.congr_fun (Iso.inv_hom_id (eqToIso eP₂)) _
          have hmidQ : (eqToIso eQ₁).hom ((eqToIso eQ₁).inv (φ.app W₁ ((eqToIso eP₁).hom x))) =
              φ.app W₁ ((eqToIso eP₁).hom x) :=
            CategoryTheory.congr_fun (Iso.inv_hom_id (eqToIso eQ₁)) _
          change (eqToIso eQ₂).inv (φ.app W₂ ((eqToIso eP₂).hom ((eqToIso eP₂).inv (P.map f ((eqToIso eP₁).hom x))))) =
            (eqToIso eQ₂).inv (Q.map f ((eqToIso eQ₁).hom ((eqToIso eQ₁).inv (φ.app W₁ ((eqToIso eP₁).hom x)))))
          rw [hmidP, hmidQ, hnat]
        · simp only [dif_neg h₁]
          apply IsZero.eq_of_src
          exact (isZero_zeroMod _).of_iso (truncPreIsoNeg S hS P W₁ h₁) }
  map_id P := by
    apply PresheafOfModules.hom_ext
    intro W
    by_cases h : S W.unop
    · dsimp [truncPreIsoPos]
      simp [dif_pos h]
    · dsimp
      simp only [dif_neg h]
      apply IsZero.eq_of_src
      exact (isZero_zeroMod _).of_iso (truncPreIsoNeg S hS P W h)
  map_comp {P Q R} φ ψ := by
    apply PresheafOfModules.hom_ext
    intro W
    by_cases h : S W.unop
    · dsimp [truncPreIsoPos]
      simp [dif_pos h, Category.assoc]
    · dsimp
      simp only [dif_neg h]
      apply IsZero.eq_of_src
      exact (isZero_zeroMod _).of_iso (truncPreIsoNeg S hS P W h)

lemma truncPre_preservesFiniteLimits (S : X.Opens → Prop)
    (hS : ∀ {U V : X.Opens}, U ≤ V → S V → S U) :
    PreservesFiniteLimits (truncPre S hS) := by
  classical
  constructor
  intro J _ _
  constructor
  intro K
  constructor
  intro c hc
  refine ⟨PresheafOfModules.evaluationJointlyReflectsLimits _ _ fun W => ?_⟩
  by_cases h : S W.unop
  · have e : truncPre S hS ⋙ PresheafOfModules.evaluation X.ringCatSheaf.obj W ≅
        PresheafOfModules.evaluation X.ringCatSheaf.obj W :=
      NatIso.ofComponents (fun P => truncPreIsoPos S hS P W h) (fun {P Q} φ => by
        change (if h' : S W.unop then
          (truncPreIsoPos S hS P W h').hom ≫ φ.app W ≫ (truncPreIsoPos S hS Q W h').inv else 0) ≫
          (truncPreIsoPos S hS Q W h).hom = (truncPreIsoPos S hS P W h).hom ≫ φ.app W
        rw [dif_pos h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    haveI : PreservesLimitsOfShape J
        (truncPre S hS ⋙ PresheafOfModules.evaluation X.ringCatSheaf.obj W) :=
      preservesLimitsOfShape_of_natIso e.symm
    exact isLimitOfPreserves
      (truncPre S hS ⋙ PresheafOfModules.evaluation X.ringCatSheaf.obj W) hc
  · have e : truncPre S hS ⋙ PresheafOfModules.evaluation X.ringCatSheaf.obj W ≅
        (Functor.const (PresheafOfModules.{u} X.ringCatSheaf.obj)).obj
          (zeroMod (X.ringCatSheaf.obj.obj W)) :=
      NatIso.ofComponents (fun P => truncPreIsoNeg S hS P W h) (fun {P Q} φ => by
        apply IsZero.eq_of_src
        exact (isZero_zeroMod _).of_iso (truncPreIsoNeg S hS P W h))
    haveI : PreservesLimitsOfShape J
        ((Functor.const (PresheafOfModules.{u} X.ringCatSheaf.obj)).obj
          (zeroMod (X.ringCatSheaf.obj.obj W))) :=
      ⟨fun {F} => ⟨fun {c'} _ => ⟨{
        lift := fun _ => 0
        fac := fun _ _ => (isZero_zeroMod _).eq_of_tgt _ _
        uniq := fun _ _ _ => (isZero_zeroMod _).eq_of_tgt _ _ }⟩⟩⟩
    haveI : PreservesLimitsOfShape J
        (truncPre S hS ⋙ PresheafOfModules.evaluation X.ringCatSheaf.obj W) :=
      preservesLimitsOfShape_of_natIso e.symm
    exact isLimitOfPreserves
      (truncPre S hS ⋙ PresheafOfModules.evaluation X.ringCatSheaf.obj W) hc

lemma presheafOfModules_mono_of_app_mono {R : X.Opensᵒᵖ ⥤ RingCat.{u}}
    {P Q : PresheafOfModules.{u} R} (φ : P ⟶ Q) (h : ∀ W, Mono (φ.app W)) : Mono φ := by
  constructor
  intro T f g hfg
  apply PresheafOfModules.hom_ext
  intro W
  have hW : f.app W ≫ φ.app W = g.app W ≫ φ.app W := congrArg (fun ψ => ψ.app W) hfg
  exact (cancel_mono (φ.app W)).1 hW

end TruncPre

section ExtByZero

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

/-- Downward-closed predicate of opens contained in the image of `j`. -/
abbrev opensRangePred : X.Opens → Prop := fun W => W ≤ j.opensRange

lemma opensRangePred_anti {U V : X.Opens} (hle : U ≤ V) (hV : opensRangePred j V) :
    opensRangePred j U := le_trans hle hV

/-- Presheaf-level extension by zero along an open immersion. -/
noncomputable def extByZeroPre : Y.Modules ⥤ PresheafOfModules.{u} X.ringCatSheaf.obj :=
  Scheme.Modules.pushforward j ⋙ SheafOfModules.forget _ ⋙
    truncPre (opensRangePred j) (opensRangePred_anti j)

/-- Extension by zero along an open immersion. -/
noncomputable def extByZero : Y.Modules ⥤ X.Modules :=
  extByZeroPre j ⋙ PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)

lemma extByZeroPre_preservesFiniteLimits : PreservesFiniteLimits (extByZeroPre j) := by
  haveI h1 : PreservesFiniteLimits (truncPre (opensRangePred j) (opensRangePred_anti j)) :=
    truncPre_preservesFiniteLimits (X := X) (opensRangePred j) (opensRangePred_anti j)
  haveI h2 : PreservesFiniteLimits (SheafOfModules.forget X.ringCatSheaf ⋙
      truncPre (opensRangePred j) (opensRangePred_anti j)) :=
    comp_preservesFiniteLimits (SheafOfModules.forget X.ringCatSheaf)
      (truncPre (opensRangePred j) (opensRangePred_anti j))
  exact @comp_preservesFiniteLimits _ _ _ _ _ _
    (Scheme.Modules.pushforward j)
    (SheafOfModules.forget X.ringCatSheaf ⋙
      truncPre (opensRangePred j) (opensRangePred_anti j))
    inferInstance h2

lemma extByZero_preservesFiniteLimits : PreservesFiniteLimits (extByZero j) := by
  haveI : PreservesFiniteLimits (extByZeroPre j) := extByZeroPre_preservesFiniteLimits j
  exact comp_preservesFiniteLimits (extByZeroPre j)
    (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj))

lemma image_le_opensRange (V : Y.Opens) : j ''ᵁ V ≤ j.opensRange := by
  rintro _ ⟨y, _, rfl⟩
  exact ⟨y, rfl⟩

lemma image_preimage_eq_of_le_opensRange {W : X.Opens} (hW : W ≤ j.opensRange) :
    j ''ᵁ (j ⁻¹ᵁ W) = W := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    obtain ⟨y, rfl⟩ := hW hx
    exact ⟨y, hx, rfl⟩

/-- Component map of `extByZeroPreHomEquiv.invFun` on opens `W ≤ j.opensRange`. -/
noncomputable def extByZeroInvApp (M : Y.Modules) (N : X.Modules)
    (ψ : M ⟶ (Scheme.Modules.restrictFunctor j).obj N) (W : X.Opensᵒᵖ)
    (hW : opensRangePred j W.unop) :
    ((Scheme.Modules.pushforward j).obj M).val.obj W ⟶ N.val.obj W :=
  let hEq : j ''ᵁ (j ⁻¹ᵁ W.unop) = W.unop := image_preimage_eq_of_le_opensRange j hW
  ModuleCat.ofHom (X := ((Scheme.Modules.pushforward j).obj M).val.obj W) (Y := N.val.obj W)
    { toFun := fun x =>
        N.val.map (eqToHom hEq.symm).op (ψ.val.app (op (j ⁻¹ᵁ W.unop)) x)
      map_add' := fun x y => by
        let x' : M.val.obj (op (j ⁻¹ᵁ W.unop)) := x
        let y' : M.val.obj (op (j ⁻¹ᵁ W.unop)) := y
        change N.val.map (eqToHom hEq.symm).op (ψ.val.app (op (j ⁻¹ᵁ W.unop)) (x' + y')) =
          N.val.map (eqToHom hEq.symm).op (ψ.val.app (op (j ⁻¹ᵁ W.unop)) x') +
          N.val.map (eqToHom hEq.symm).op (ψ.val.app (op (j ⁻¹ᵁ W.unop)) y')
        erw [map_add, map_add]
      map_smul' := fun a x => by
        let x' : M.val.obj (op (j ⁻¹ᵁ W.unop)) := x
        let a' : Y.ringCatSheaf.obj.obj (op (j ⁻¹ᵁ W.unop)) := j.app W.unop a
        have hsmul := (ψ.val.app (op (j ⁻¹ᵁ W.unop))).hom.map_smul a' x'
        change N.val.map (eqToHom hEq.symm).op
            (ψ.val.app (op (j ⁻¹ᵁ W.unop)) (a' • x')) =
          a • N.val.map (eqToHom hEq.symm).op (ψ.val.app (op (j ⁻¹ᵁ W.unop)) x')
        rw [hsmul]
        have hring : X.presheaf.map (eqToHom hEq.symm).op
            ((j.appIso (j ⁻¹ᵁ W.unop)).inv (j.app W.unop a)) = a := by
          have h3 : (j.app W.unop ≫ (j.appIso (j ⁻¹ᵁ W.unop)).inv) ≫
              X.presheaf.map (eqToHom hEq.symm).op = 𝟙 _ := by
            have : j.app W.unop = X.presheaf.map (eqToHom hEq).op ≫
                (j.appIso (j ⁻¹ᵁ W.unop)).hom := by
              rw [Scheme.Hom.appIso_hom, reassoc_of% (j.naturality (eqToHom hEq).op),
                ← CategoryTheory.Functor.map_comp]
              change j.app W.unop = j.app W.unop ≫ Y.presheaf.map (𝟙 _)
              rw [CategoryTheory.Functor.map_id, Category.comp_id]
            rw [this, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
              ← CategoryTheory.Functor.map_comp]
            simp
          exact ConcreteCategory.congr_hom h3 a
        let b : X.ringCatSheaf.obj.obj (op (j ''ᵁ (j ⁻¹ᵁ W.unop))) :=
          (j.appIso (j ⁻¹ᵁ W.unop)).inv (j.app W.unop a)
        let y' : N.val.obj (op (j ''ᵁ (j ⁻¹ᵁ W.unop))) := ψ.val.app (op (j ⁻¹ᵁ W.unop)) x'
        have hms := N.val.map_smul (eqToHom hEq.symm).op b y'
        change N.val.map (eqToHom hEq.symm).op (b • y') =
          a • N.val.map (eqToHom hEq.symm).op y'
        erw [hms, hring] }

set_option maxHeartbeats 400000 in
open Classical in
/-- Presheaf-level Hom equivalence `extByZeroPre j M ⟶ N.val` ≃ `M ⟶ N.restrict j`. -/
noncomputable def extByZeroPreHomEquiv (M : Y.Modules) (N : X.Modules) :
    ((extByZeroPre j).obj M ⟶ N.val) ≃ (M ⟶ (Scheme.Modules.restrictFunctor j).obj N) where
  toFun φ :=
    (SheafOfModules.fullyFaithfulForget _).preimage
      { app := fun V =>
          ((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv.val.app V ≫
            (ModuleCat.restrictScalars (j.appIso V.unop).inv.hom).map
              ((truncPreIsoPos (opensRangePred j) (opensRangePred_anti j)
                ((Scheme.Modules.pushforward j).obj M).val (op (j ''ᵁ V.unop))
                (image_le_opensRange j V.unop)).inv ≫ φ.app (op (j ''ᵁ V.unop)))
        naturality := fun {V₁ V₂} f => by
          have h₁ := image_le_opensRange j V₁.unop
          have h₂ := image_le_opensRange j V₂.unop
          let e₁ := truncPreIsoPos (opensRangePred j) (opensRangePred_anti j)
            ((Scheme.Modules.pushforward j).obj M).val (op (j ''ᵁ V₁.unop)) h₁
          let e₂ := truncPreIsoPos (opensRangePred j) (opensRangePred_anti j)
            ((Scheme.Modules.pushforward j).obj M).val (op (j ''ᵁ V₂.unop)) h₂
          ext x
          have hnatc := PresheafOfModules.naturality_apply
            ((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv.val f x
          have hnatφ := PresheafOfModules.naturality_apply φ (j.opensFunctor.map f.unop).op
            (e₁.inv (((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv.val.app V₁ x))
          dsimp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
          change _ = N.val.map (j.opensFunctor.map f.unop).op _
          erw [← hnatφ]
          change _ = φ.app (op (j ''ᵁ V₂.unop))
            ((truncPreObj (opensRangePred j) (opensRangePred_anti j)
              ((Scheme.Modules.pushforward j).obj M).val).map ((Scheme.Hom.opensFunctor j).map f.unop).op
              (e₁.inv (((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv.val.app V₁ x)))
          dsimp only [truncPreObj]
          rw [dif_pos h₁]
          change _ = φ.app (op (j ''ᵁ V₂.unop))
            (e₂.inv (((Scheme.Modules.pushforward j).obj M).val.map (j.opensFunctor.map f.unop).op
              (e₁.hom (e₁.inv (((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv.val.app V₁ x)))))
          have hinv : e₁.hom (e₁.inv (((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv.val.app V₁ x)) =
              ((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv.val.app V₁ x :=
            CategoryTheory.congr_fun (Iso.inv_hom_id e₁) _
          rw [hinv]
          change φ.app (op (j ''ᵁ V₂.unop))
              (e₂.inv (((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv.val.app V₂ (M.val.map f x))) =
            φ.app (op (j ''ᵁ V₂.unop))
              (e₂.inv (((Scheme.Modules.restrictFunctor j).obj ((Scheme.Modules.pushforward j).obj M)).val.map f
                (((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv.val.app V₁ x)))
          exact congrArg (fun z => φ.app (op (j ''ᵁ V₂.unop)) (e₂.inv z)) hnatc }
  invFun ψ :=
    { app := fun W =>
        if hW : opensRangePred j W.unop then
          (truncPreIsoPos (opensRangePred j) (opensRangePred_anti j)
            ((Scheme.Modules.pushforward j).obj M).val W hW).hom ≫
          extByZeroInvApp j M N ψ W hW
        else 0
      naturality := fun {W₁ W₂} f => by
        by_cases h₁ : opensRangePred j W₁.unop
        · have h₂ : opensRangePred j W₂.unop := opensRangePred_anti j (leOfHom f.unop) h₁
          let e₁ := truncPreIsoPos (opensRangePred j) (opensRangePred_anti j)
            ((Scheme.Modules.pushforward j).obj M).val W₁ h₁
          let e₂ := truncPreIsoPos (opensRangePred j) (opensRangePred_anti j)
            ((Scheme.Modules.pushforward j).obj M).val W₂ h₂
          rw [dif_pos h₁, dif_pos h₂]
          change ((truncPreObj (opensRangePred j) (opensRangePred_anti j)
            ((Scheme.Modules.pushforward j).obj M).val).map f) ≫ _ = _
          dsimp only [truncPreObj]
          rw [dif_pos h₁]
          ext x
          have hnatψ := PresheafOfModules.naturality_apply ψ.val
            ((TopologicalSpace.Opens.map j.base).map f.unop).op (e₁.hom x)
          have hinv : e₂.hom (e₂.inv (M.val.map ((TopologicalSpace.Opens.map j.base).map f.unop).op (e₁.hom x))) =
              M.val.map ((TopologicalSpace.Opens.map j.base).map f.unop).op (e₁.hom x) :=
            CategoryTheory.congr_fun (Iso.inv_hom_id e₂) _
          change N.val.map (eqToHom (image_preimage_eq_of_le_opensRange j h₂).symm).op
              (ψ.val.app (op (j ⁻¹ᵁ W₂.unop)) (e₂.hom (e₂.inv
                (M.val.map ((TopologicalSpace.Opens.map j.base).map f.unop).op (e₁.hom x))))) =
            N.val.map f (N.val.map (eqToHom (image_preimage_eq_of_le_opensRange j h₁).symm).op
              (ψ.val.app (op (j ⁻¹ᵁ W₁.unop)) (e₁.hom x)))
          rw [hinv, hnatψ]
          erw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]
          rfl
        · simp only [dif_neg h₁]
          apply IsZero.eq_of_src
          exact (isZero_zeroMod _).of_iso
            (truncPreIsoNeg (opensRangePred j) (opensRangePred_anti j)
              ((Scheme.Modules.pushforward j).obj M).val W₁ h₁) }
  left_inv φ := by
    apply PresheafOfModules.hom_ext
    intro W
    by_cases hW : opensRangePred j W.unop
    · change (if hW' : opensRangePred j W.unop then
        (truncPreIsoPos (opensRangePred j) (opensRangePred_anti j)
          ((Scheme.Modules.pushforward j).obj M).val W hW').hom ≫
        extByZeroInvApp j M N _ W hW' else 0) = φ.app W
      rw [dif_pos hW]
      ext x
      have hEq := image_preimage_eq_of_le_opensRange j hW
      have hV := image_le_opensRange j (j ⁻¹ᵁ W.unop)
      let eW := truncPreIsoPos (opensRangePred j) (opensRangePred_anti j)
        ((Scheme.Modules.pushforward j).obj M).val W hW
      let eV := truncPreIsoPos (opensRangePred j) (opensRangePred_anti j)
        ((Scheme.Modules.pushforward j).obj M).val (op (j ''ᵁ (j ⁻¹ᵁ W.unop))) hV
      have hnatφ := PresheafOfModules.naturality_apply φ (eqToHom hEq.symm).op
        (eV.inv (((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv.val.app (op (j ⁻¹ᵁ W.unop))
          (eW.hom x)))
      dsimp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
        ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
      change N.val.map (eqToHom hEq.symm).op
        (φ.app (op (j ''ᵁ (j ⁻¹ᵁ W.unop))) (eV.inv
          (((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv.val.app (op (j ⁻¹ᵁ W.unop))
            (eW.hom x)))) = φ.app W x
      erw [← hnatφ]
      congr 1
      change (truncPreObj (opensRangePred j) (opensRangePred_anti j)
        ((Scheme.Modules.pushforward j).obj M).val).map (eqToHom hEq.symm).op
        (eV.inv (((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv.val.app (op (j ⁻¹ᵁ W.unop))
          (eW.hom x))) = x
      dsimp only [truncPreObj]
      rw [dif_pos hV]
      let y : ((Scheme.Modules.pushforward j).obj M).val.obj (op (j ''ᵁ (j ⁻¹ᵁ W.unop))) :=
        ((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv.val.app (op (j ⁻¹ᵁ W.unop))
          (eW.hom x)
      have hinv1 : eV.hom (eV.inv y) = y := CategoryTheory.congr_fun (Iso.inv_hom_id eV) y
      change eW.inv (((Scheme.Modules.pushforward j).obj M).val.map (eqToHom hEq.symm).op
        (eV.hom (eV.inv y))) = x
      rw [hinv1]
      have hc : ((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).hom.val.app (op (j ⁻¹ᵁ W.unop))
          (((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv.val.app (op (j ⁻¹ᵁ W.unop))
            (eW.hom x)) = eW.hom x :=
        CategoryTheory.congr_fun
          (congrArg (fun ψ : M ⟶ M => ψ.val.app (op (j ⁻¹ᵁ W.unop)))
            ((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv_hom_id) (eW.hom x)
      have hmap : ((Scheme.Modules.pushforward j).obj M).val.map (eqToHom hEq.symm).op
          (((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv.val.app (op (j ⁻¹ᵁ W.unop))
            (eW.hom x)) = eW.hom x := by
        exact hc
      exact (congrArg (fun z => eW.inv z) hmap).trans
        (CategoryTheory.congr_fun (Iso.hom_inv_id eW) x)
    · apply IsZero.eq_of_src
      exact (isZero_zeroMod _).of_iso
        (truncPreIsoNeg (opensRangePred j) (opensRangePred_anti j)
          ((Scheme.Modules.pushforward j).obj M).val W hW)
  right_inv ψ := by
    apply (SheafOfModules.fullyFaithfulForget _).map_injective
    apply PresheafOfModules.hom_ext
    intro V
    have hV := image_le_opensRange j V.unop
    have hd : (if hW : opensRangePred j (j ''ᵁ V.unop) then
            (truncPreIsoPos (opensRangePred j) (opensRangePred_anti j)
              ((Scheme.Modules.pushforward j).obj M).val (op (j ''ᵁ V.unop)) hW).hom ≫
            extByZeroInvApp j M N ψ (op (j ''ᵁ V.unop)) hW
          else (0 : ((extByZeroPre j).obj M).obj (op (j ''ᵁ V.unop)) ⟶
            N.val.obj (op (j ''ᵁ V.unop)))) =
        (truncPreIsoPos (opensRangePred j) (opensRangePred_anti j)
              ((Scheme.Modules.pushforward j).obj M).val (op (j ''ᵁ V.unop)) hV).hom ≫
            extByZeroInvApp j M N ψ (op (j ''ᵁ V.unop)) hV := dif_pos hV
    ext x
    have hEq := image_preimage_eq_of_le_opensRange j hV
    let eV := truncPreIsoPos (opensRangePred j) (opensRangePred_anti j)
      ((Scheme.Modules.pushforward j).obj M).val (op (j ''ᵁ V.unop)) hV
    let y : ((Scheme.Modules.pushforward j).obj M).val.obj (op (j ''ᵁ V.unop)) :=
      ((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv.val.app V x
    refine (CategoryTheory.congr_fun hd (eV.inv y)).trans ?_
    change N.presheaf.map (eqToHom hEq.symm).op
      (ψ.val.app (op (j ⁻¹ᵁ (j ''ᵁ V.unop))) (eV.hom (eV.inv y))) = ψ.val.app V x
    have hinv : eV.hom (eV.inv y) = y := CategoryTheory.congr_fun (Iso.inv_hom_id eV) y
    rw [hinv]
    have hnat := PresheafOfModules.naturality_apply ψ.val
      (eqToHom (j.preimage_image_eq V.unop).symm).op
      (((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv.val.app V x)
    have hc : M.presheaf.map (eqToHom (j.preimage_image_eq V.unop).symm).op
        (((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv.val.app V x) = x := by
      have := CategoryTheory.congr_fun
        (congrArg (fun φ : M ⟶ M => φ.val.app V)
          ((Scheme.Modules.restrictFunctorAdjCounitIso j).app M).inv_hom_id) x
      exact this
    exact hnat.symm.trans (congrArg (fun z => ψ.val.app V z) hc)

lemma extByZeroPreHomEquiv_symm_app (M : Y.Modules) (N : X.Modules)
    (ψ : M ⟶ (Scheme.Modules.restrictFunctor j).obj N) (W : X.Opensᵒᵖ)
    (hW : opensRangePred j W.unop) :
    ((extByZeroPreHomEquiv j M N).symm ψ).app W =
      (truncPreIsoPos (opensRangePred j) (opensRangePred_anti j)
        ((Scheme.Modules.pushforward j).obj M).val W hW).hom ≫ extByZeroInvApp j M N ψ W hW :=
  dif_pos hW

lemma extByZeroPre_map_app {M₁ M₂ : Y.Modules} (f : M₁ ⟶ M₂) (W : X.Opensᵒᵖ)
    (hW : opensRangePred j W.unop) :
    ((extByZeroPre j).map f).app W =
      (truncPreIsoPos (opensRangePred j) (opensRangePred_anti j)
        ((Scheme.Modules.pushforward j).obj M₁).val W hW).hom ≫
        ((Scheme.Modules.pushforward j).map f).val.app W ≫
      (truncPreIsoPos (opensRangePred j) (opensRangePred_anti j)
        ((Scheme.Modules.pushforward j).obj M₂).val W hW).inv :=
  dif_pos hW

/-- Adjunction `extByZero j ⊣ restrictFunctor j`. -/
noncomputable def extByZeroAdj : extByZero j ⊣ Scheme.Modules.restrictFunctor j :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N =>
        ((PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).homEquiv
          ((extByZeroPre j).obj M) N).trans (extByZeroPreHomEquiv j M N)
      homEquiv_naturality_left_symm := fun {M₁ M₂ N} f g => by
        let sadj := PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
        apply (sadj.homEquiv ((extByZeroPre j).obj M₁) N).injective
        change (sadj.homEquiv _ N) ((sadj.homEquiv _ N).symm ((extByZeroPreHomEquiv j M₁ N).symm (f ≫ g))) =
          (sadj.homEquiv _ N) ((PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).map
            ((extByZeroPre j).map f) ≫ (sadj.homEquiv _ N).symm ((extByZeroPreHomEquiv j M₂ N).symm g))
        erw [Equiv.apply_symm_apply]
        have hnat := sadj.homEquiv_naturality_left
          ((extByZeroPre j).map f)
          ((sadj.homEquiv ((extByZeroPre j).obj M₂) N).symm ((extByZeroPreHomEquiv j M₂ N).symm g))
        erw [hnat, Equiv.apply_symm_apply]
        classical
        apply PresheafOfModules.hom_ext
        intro W
        by_cases hW : opensRangePred j W.unop
        · ext x
          let eW1 := truncPreIsoPos (opensRangePred j) (opensRangePred_anti j)
            ((Scheme.Modules.pushforward j).obj M₁).val W hW
          let eW2 := truncPreIsoPos (opensRangePred j) (opensRangePred_anti j)
            ((Scheme.Modules.pushforward j).obj M₂).val W hW
          let y : ((Scheme.Modules.pushforward j).obj M₂).val.obj W :=
            ((Scheme.Modules.pushforward j).map f).val.app W (eW1.hom x)
          have hinv : eW2.hom (eW2.inv y) = y := CategoryTheory.congr_fun (Iso.inv_hom_id eW2) y
          have h1 := CategoryTheory.congr_fun (extByZeroPreHomEquiv_symm_app j M₁ N (f ≫ g) W hW) x
          have h2 := CategoryTheory.congr_fun (extByZeroPre_map_app j f W hW) x
          have h3 := CategoryTheory.congr_fun (extByZeroPreHomEquiv_symm_app j M₂ N g W hW) (eW2.inv y)
          refine h1.trans (Eq.trans ?_ ((congrArg
            (fun z => ((extByZeroPreHomEquiv j M₂ N).symm g).app W z) h2).trans
              (h3.trans (congrArg (fun z => extByZeroInvApp j M₂ N g W hW z) hinv))).symm)
          rfl
        · apply IsZero.eq_of_src
          exact (isZero_zeroMod _).of_iso
            (truncPreIsoNeg (opensRangePred j) (opensRangePred_anti j)
              ((Scheme.Modules.pushforward j).obj M₁).val W hW)
      homEquiv_naturality_right := fun {M N₁ N₂} f g => by
        let sadj := PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
        change (extByZeroPreHomEquiv j M N₂) ((sadj.homEquiv _ N₂) (f ≫ g)) =
          (extByZeroPreHomEquiv j M N₁) ((sadj.homEquiv _ N₁) f) ≫ (Scheme.Modules.restrictFunctor j).map g
        erw [sadj.homEquiv_naturality_right]
        apply (SheafOfModules.fullyFaithfulForget _).map_injective
        apply PresheafOfModules.hom_ext
        intro V
        ext x
        dsimp [extByZeroPreHomEquiv, SheafOfModules.fullyFaithfulForget,
          Functor.FullyFaithful.map_preimage]
        rfl }

lemma extByZero_preservesHomology :
    letI : (extByZero j).IsLeftAdjoint := (extByZeroAdj j).isLeftAdjoint
    (extByZero j).PreservesHomology := by
  haveI := extByZero_preservesFiniteLimits j
  haveI : (extByZero j).IsLeftAdjoint := (extByZeroAdj j).isLeftAdjoint
  infer_instance

/-- The counit `extByZero j (M|_Y) ⟶ M` is a monomorphism. -/
lemma mono_extByZeroAdj_counit_app (M : X.Modules) :
    Mono ((extByZeroAdj j).counit.app M) := by
  let ψ : (extByZeroPre j).obj ((Scheme.Modules.restrictFunctor j).obj M) ⟶ M.val :=
    (extByZeroPreHomEquiv j ((Scheme.Modules.restrictFunctor j).obj M) M).symm (𝟙 _)
  have hψ_mono : Mono ψ := by
    apply presheafOfModules_mono_of_app_mono
    intro W
    classical
    by_cases hW : opensRangePred j W.unop
    · have hEq := image_preimage_eq_of_le_opensRange j hW
      let eW := truncPreIsoPos (opensRangePred j) (opensRangePred_anti j)
        ((Scheme.Modules.pushforward j).obj ((Scheme.Modules.restrictFunctor j).obj M)).val W hW
      rw [ModuleCat.mono_iff_injective]
      intro x y hxy
      have hs := extByZeroPreHomEquiv_symm_app j ((Scheme.Modules.restrictFunctor j).obj M) M (𝟙 _) W hW
      have hinj : Function.Injective (M.presheaf.map (eqToHom hEq.symm).op) := by
        have : IsIso (M.presheaf.map (eqToHom hEq.symm).op) := inferInstance
        exact (ConcreteCategory.bijective_of_isIso _).1
      have h1 : eW.hom x = eW.hom y := hinj
        ((CategoryTheory.congr_fun hs x).symm.trans (hxy.trans (CategoryTheory.congr_fun hs y)))
      exact (ConcreteCategory.bijective_of_isIso eW.hom).1 h1
    · have h0 : IsZero (((extByZeroPre j).obj ((Scheme.Modules.restrictFunctor j).obj M)).obj W) :=
        (isZero_zeroMod _).of_iso
          (truncPreIsoNeg (opensRangePred j) (opensRangePred_anti j)
            ((Scheme.Modules.pushforward j).obj ((Scheme.Modules.restrictFunctor j).obj M)).val W hW)
      constructor
      intro T a b _
      exact h0.eq_of_tgt a b
  have hcou : (extByZeroAdj j).counit.app M =
      (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).map ψ ≫
        (PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).counit.app M := by
    let sadj := PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
    have hR : (sadj.homEquiv ((extByZeroPre j).obj ((Scheme.Modules.restrictFunctor j).obj M)) M).symm ψ =
        (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).map ψ ≫
          sadj.counit.app M :=
      sadj.homEquiv_symm_apply _ _ ψ
    rw [← hR]
    apply (sadj.homEquiv ((extByZeroPre j).obj ((Scheme.Modules.restrictFunctor j).obj M)) M).injective
    have hc : (extByZeroAdj j).homEquiv ((Scheme.Modules.restrictFunctor j).obj M) M
        ((extByZeroAdj j).counit.app M) = 𝟙 _ := by
      rw [Adjunction.homEquiv_unit]
      exact (extByZeroAdj j).right_triangle_components M
    have hc' : (extByZeroPreHomEquiv j ((Scheme.Modules.restrictFunctor j).obj M) M)
        ((sadj.homEquiv _ M) ((extByZeroAdj j).counit.app M)) = 𝟙 _ := hc
    have hL : (sadj.homEquiv ((extByZeroPre j).obj ((Scheme.Modules.restrictFunctor j).obj M)) M)
        ((extByZeroAdj j).counit.app M) = ψ :=
      (extByZeroPreHomEquiv j _ M).injective (by rw [hc', Equiv.apply_symm_apply])
    rw [hL]
    exact (Equiv.apply_symm_apply _ _).symm
  rw [hcou]
  have h1_mono : Mono ((PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).map ψ) :=
    CategoryTheory.Functor.map_mono _ ψ
  haveI : IsIso ((SheafOfModules.toSheaf (R := X.ringCatSheaf)).map
      ((PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).counit.app M)) := by
    erw [PresheafOfModules.toSheaf_map_sheafificationAdjunction_counit_app]
    exact NatIso.isIso_app_of_isIso
      (CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology ↥X) AddCommGrpCat).counit
      ((SheafOfModules.toSheaf (R := X.ringCatSheaf)).obj M)
  have h2_iso : IsIso ((PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).counit.app M) :=
    isIso_of_reflects_iso _ (SheafOfModules.toSheaf (R := X.ringCatSheaf))
  refine ⟨fun {Z} u v huv => ?_⟩
  have huv' := congrArg (· ≫ @inv _ _ _ _ _ h2_iso) huv
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    @IsIso.hom_inv_id _ _ _ _ _ h2_iso, Category.comp_id] at huv'
  exact h1_mono.right_cancellation u v huv'

/-- Restriction along an open immersion preserves injective objects. -/
lemma restrictFunctor_preservesInjective (I : X.Modules) [Injective I] :
    Injective ((Scheme.Modules.restrictFunctor j).obj I) := by
  haveI := extByZero_preservesFiniteLimits j
  exact (extByZeroAdj j).map_injective I inferInstance

/-- For an injective `I`, restriction `Hom(M, I) → Hom(M|_Y, I|_Y)` is surjective. -/
lemma restrictFunctor_hom_surjective_of_injective (M I : X.Modules) [Injective I]
    (g : (Scheme.Modules.restrictFunctor j).obj M ⟶ (Scheme.Modules.restrictFunctor j).obj I) :
    ∃ f : M ⟶ I, (Scheme.Modules.restrictFunctor j).map f = g := by
  haveI := mono_extByZeroAdj_counit_app j M
  let g' : (extByZero j).obj ((Scheme.Modules.restrictFunctor j).obj M) ⟶ I :=
    ((extByZeroAdj j).homEquiv _ _).symm g
  refine ⟨Injective.factorThru g' ((extByZeroAdj j).counit.app M), ?_⟩
  apply ((extByZeroAdj j).homEquiv _ _).symm.injective
  rw [(extByZeroAdj j).homEquiv_symm_apply]
  change (Scheme.Modules.restrictFunctor j ⋙ extByZero j).map
      (Injective.factorThru g' ((extByZeroAdj j).counit.app M)) ≫
      (extByZeroAdj j).counit.app I = g'
  rw [(extByZeroAdj j).counit.naturality]
  change (extByZeroAdj j).counit.app M ≫ Injective.factorThru g' ((extByZeroAdj j).counit.app M) = g'
  exact Injective.comp_factorThru g' ((extByZeroAdj j).counit.app M)

end ExtByZero

/-! Part 2: Exactness of restriction, K-injectivity under adjunctions, and `RestrictionPreserves` -/

section ExactAndKInjective

/-- If `L ⊣ R` is an adjunction of additive functors between abelian categories and `L` preserves
homology, then `R` preserves K-injective complexes. -/
lemma isKInjective_of_rightAdjoint {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] [Abelian 𝒜] [Abelian ℬ]
    {L : ℬ ⥤ 𝒜} {R : 𝒜 ⥤ ℬ} (adj : L ⊣ R) [L.Additive] [R.Additive] [L.PreservesHomology]
    (K : CochainComplex 𝒜 ℤ) [K.IsKInjective] :
    CochainComplex.IsKInjective ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  constructor
  intro Z f hZ
  have hLZ : ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj Z).Acyclic := by
    intro n
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    have hZn : IsZero (Z.homology n) := (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hZ n)
    have e : (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj Z).sc n).homology ≅
        L.obj ((Z.sc n).homology) :=
      (Z.sc n).mapHomologyIso L
    exact (L.map_isZero hZn).of_iso e
  let f' : (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj Z ⟶ K :=
    { f := fun n => (adj.homEquiv (Z.X n) (K.X n)).symm (f.f n)
      comm' := fun i j _ => by
        apply (adj.homEquiv (Z.X i) (K.X j)).injective
        change (adj.homEquiv (Z.X i) (K.X j))
            ((adj.homEquiv (Z.X i) (K.X i)).symm (f.f i) ≫ K.d i j) =
          (adj.homEquiv (Z.X i) (K.X j))
            (L.map (Z.d i j) ≫ (adj.homEquiv (Z.X j) (K.X j)).symm (f.f j))
        rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
        erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact f.comm i j }
  obtain ⟨h⟩ := CochainComplex.IsKInjective.nonempty_homotopy_zero f' hLZ
  have hzero : ∀ {X Y}, (adj.homEquiv X Y) 0 = 0 := fun {X Y} => by
    rw [adj.homEquiv_unit, R.map_zero, comp_zero]
  have hadd : ∀ {X Y} (a b : L.obj X ⟶ Y),
      (adj.homEquiv X Y) (a + b) = adj.homEquiv X Y a + adj.homEquiv X Y b := fun a b => by
    rw [adj.homEquiv_unit, adj.homEquiv_unit, adj.homEquiv_unit, R.map_add, Preadditive.comp_add]
  refine ⟨⟨fun i j => adj.homEquiv (Z.X i) (K.X j) (h.hom i j), fun i j hij => ?_, fun i => ?_⟩⟩
  · change adj.homEquiv (Z.X i) (K.X j) (h.hom i j) = 0
    rw [h.zero i j hij]
    exact hzero
  · simp only [HomologicalComplex.zero_f_apply, add_zero]
    have hc := h.comm i
    simp only [HomologicalComplex.zero_f_apply, add_zero] at hc
    rw [← Equiv.apply_symm_apply (adj.homEquiv (Z.X i) (K.X i)) (f.f i)]
    change (adj.homEquiv (Z.X i) (K.X i)) (f'.f i) = _
    rw [hc]
    have hrel1 : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
    have hrel2 : (ComplexShape.up ℤ).Rel (i - 1) i := by change (i - 1) + 1 = i; omega
    erw [dNext_eq _ hrel1, prevD_eq _ hrel2, dNext_eq _ hrel1, prevD_eq _ hrel2]
    let t1 : L.obj (Z.X i) ⟶ K.X i := L.map (Z.d i (i + 1)) ≫ h.hom (i + 1) i
    let t2 : L.obj (Z.X i) ⟶ K.X i := h.hom i (i - 1) ≫ K.d (i - 1) i
    change (adj.homEquiv (Z.X i) (K.X i)) (t1 + t2) =
      Z.d i (i + 1) ≫ adj.homEquiv (Z.X (i + 1)) (K.X i) (h.hom (i + 1) i) +
      adj.homEquiv (Z.X i) (K.X (i - 1)) (h.hom i (i - 1)) ≫ R.map (K.d (i - 1) i)
    rw [hadd]
    dsimp only [t1, t2]
    erw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]

lemma restrictFunctor_preservesFiniteLimits {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] :
    PreservesFiniteLimits (Scheme.Modules.restrictFunctor j) := by
  haveI : (Scheme.Modules.restrictFunctor j).IsRightAdjoint := (extByZeroAdj j).isRightAdjoint
  infer_instance

lemma restrictFunctor_preservesHomology {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctor j).PreservesHomology := by
  haveI := restrictFunctor_preservesFiniteLimits j
  infer_instance

lemma restrictFunctor_preservesKInjective {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (K : CochainComplex X.Modules ℤ) [K.IsKInjective] :
    CochainComplex.IsKInjective
      (((Scheme.Modules.restrictFunctor j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  haveI : (extByZero j).IsLeftAdjoint := (extByZeroAdj j).isLeftAdjoint
  haveI := extByZero_preservesFiniteLimits j
  haveI := extByZero_preservesHomology j
  haveI : PreservesBinaryBiproducts (extByZero j) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts (extByZero j)
  haveI : (extByZero j).Additive := Functor.additive_of_preservesBinaryBiproducts _
  exact isKInjective_of_rightAdjoint (extByZeroAdj j) K

lemma pushforward_preservesInjective {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (I : Y.Modules) [Injective I] :
    Injective ((Scheme.Modules.pushforward j).obj I) := by
  haveI := restrictFunctor_preservesFiniteLimits j
  exact (Scheme.Modules.restrictAdjunction j).map_injective I inferInstance

lemma pushforward_preservesKInjective {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (K : CochainComplex Y.Modules ℤ) [K.IsKInjective] :
    CochainComplex.IsKInjective
      (((Scheme.Modules.pushforward j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  haveI := restrictFunctor_preservesHomology j
  exact isKInjective_of_rightAdjoint (Scheme.Modules.restrictAdjunction j) K

/-- Homology of a restricted complex is isomorphic to the restriction of the homology. -/
noncomputable def restrictHomologyIso {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (K : CochainComplex X.Modules ℤ) (n : ℤ) :
    (((Scheme.Modules.restrictFunctor j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology n ≅
      (Scheme.Modules.restrictFunctor j).obj (K.homology n) := by
  haveI := restrictFunctor_preservesHomology j
  exact (K.sc n).mapHomologyIso (Scheme.Modules.restrictFunctor j)

/-- Quasicoherence is closed under isomorphisms. -/
lemma isQuasicoherent_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    [hM : M.IsQuasicoherent] : N.IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e hM

/-- Proof of `RestrictionPreserves`. -/
lemma restrictionPreserves : RestrictionPreserves.{u} := by
  intro X Y j _ K ⟨hInj, hKInj, hQcoh, a, b, hBdd⟩
  refine ⟨fun n => ?_, ?_, fun n => ?_, a, b, fun n hn => ?_⟩
  · haveI := hInj n
    exact restrictFunctor_preservesInjective j (K.X n)
  · exact restrictFunctor_preservesKInjective j K
  · haveI := hQcoh n
    haveI : ((Scheme.Modules.restrictFunctor j).obj (K.homology n)).IsQuasicoherent :=
      inferInstance
    exact isQuasicoherent_of_iso (restrictHomologyIso j K n).symm
  · exact ((Scheme.Modules.restrictFunctor j).map_isZero (hBdd n hn)).of_iso (restrictHomologyIso j K n)

end ExactAndKInjective

/-! Part 3: Sheaf gluing for morphisms and cochains on a 2-open cover `U ⊔ V = ⊤` -/

section SheafGluing

variable {X : Scheme.{u}} {U V : X.Opens}

lemma hom_eq_zero_of_restrict_eq_zero (hUV : U ⊔ V = ⊤) {M N : X.Modules} (f : M ⟶ N)
    (hU : (Scheme.Modules.restrictFunctor U.ι).map f = 0)
    (hV : (Scheme.Modules.restrictFunctor V.ι).map f = 0) : f = 0 := by
  apply (SheafOfModules.fullyFaithfulForget _).map_injective
  apply PresheafOfModules.hom_ext
  intro W
  ext x
  have hcov : W.unop ≤ (W.unop ⊓ U) ⊔ (W.unop ⊓ V) := by
    rw [← inf_sup_left, hUV, inf_top_eq]
  apply TopCat.Sheaf.eq_of_locally_eq₂ ⟨N.presheaf, N.isSheaf⟩
    (homOfLE (inf_le_left : W.unop ⊓ U ≤ W.unop))
    (homOfLE (inf_le_left : W.unop ⊓ V ≤ W.unop)) hcov
  · have hWU : W.unop ⊓ U = U.ι ''ᵁ (U.ι ⁻¹ᵁ W.unop) := by
      ext z
      constructor
      · rintro ⟨hzW, hzU⟩; exact ⟨⟨z, hzU⟩, hzW, rfl⟩
      · rintro ⟨⟨z, hzU⟩, hzW, rfl⟩; exact ⟨hzW, hzU⟩
    have hfU : ∀ y, f.val.app (op (U.ι ''ᵁ (U.ι ⁻¹ᵁ W.unop))) y = 0 := fun y => by
      have := congrArg (fun φ : (Scheme.Modules.restrictFunctor U.ι).obj M ⟶ _ =>
        φ.val.app (op (U.ι ⁻¹ᵁ W.unop)) y) hU
      exact this
    have hnat := PresheafOfModules.naturality_apply f.val
      (homOfLE (inf_le_left : W.unop ⊓ U ≤ W.unop)).op x
    change N.val.map (homOfLE (inf_le_left : W.unop ⊓ U ≤ W.unop)).op (f.val.app (op W.unop) x) =
      N.presheaf.map (homOfLE (inf_le_left : W.unop ⊓ U ≤ W.unop)).op 0
    erw [map_zero, ← hnat]
    have h2 := PresheafOfModules.naturality_apply f.val (eqToHom hWU).op
      (M.presheaf.map (homOfLE (show U.ι ''ᵁ (U.ι ⁻¹ᵁ W.unop) ≤ W.unop by
        rw [← hWU]; exact inf_le_left)).op x)
    have h3 : f.val.app (op (W.unop ⊓ U)) (M.presheaf.map (homOfLE inf_le_left).op x) =
        N.presheaf.map (eqToHom hWU).op
          (f.val.app (op (U.ι ''ᵁ (U.ι ⁻¹ᵁ W.unop)))
            (M.presheaf.map (homOfLE (by rw [← hWU]; exact inf_le_left)).op x)) := by
      erw [← h2, ← PresheafOfModules.map_comp_apply]
      rfl
    erw [h3, hfU, map_zero]
  · have hWV : W.unop ⊓ V = V.ι ''ᵁ (V.ι ⁻¹ᵁ W.unop) := by
      ext z
      constructor
      · rintro ⟨hzW, hzV⟩; exact ⟨⟨z, hzV⟩, hzW, rfl⟩
      · rintro ⟨⟨z, hzV⟩, hzW, rfl⟩; exact ⟨hzW, hzV⟩
    have hfV : ∀ y, f.val.app (op (V.ι ''ᵁ (V.ι ⁻¹ᵁ W.unop))) y = 0 := fun y => by
      have := congrArg (fun φ : (Scheme.Modules.restrictFunctor V.ι).obj M ⟶ _ =>
        φ.val.app (op (V.ι ⁻¹ᵁ W.unop)) y) hV
      exact this
    have hnat := PresheafOfModules.naturality_apply f.val
      (homOfLE (inf_le_left : W.unop ⊓ V ≤ W.unop)).op x
    change N.val.map (homOfLE (inf_le_left : W.unop ⊓ V ≤ W.unop)).op (f.val.app (op W.unop) x) =
      N.presheaf.map (homOfLE (inf_le_left : W.unop ⊓ V ≤ W.unop)).op 0
    erw [map_zero, ← hnat]
    have h2 := PresheafOfModules.naturality_apply f.val (eqToHom hWV).op
      (M.presheaf.map (homOfLE (show V.ι ''ᵁ (V.ι ⁻¹ᵁ W.unop) ≤ W.unop by
        rw [← hWV]; exact inf_le_left)).op x)
    have h3 : f.val.app (op (W.unop ⊓ V)) (M.presheaf.map (homOfLE inf_le_left).op x) =
        N.presheaf.map (eqToHom hWV).op
          (f.val.app (op (V.ι ''ᵁ (V.ι ⁻¹ᵁ W.unop)))
            (M.presheaf.map (homOfLE (by rw [← hWV]; exact inf_le_left)).op x)) := by
      erw [← h2, ← PresheafOfModules.map_comp_apply]
      rfl
    erw [h3, hfV, map_zero]

set_option maxHeartbeats 400000 in
lemma hom_glue (hUV : U ⊔ V = ⊤) {M N : X.Modules}
    (fU : (Scheme.Modules.restrictFunctor U.ι).obj M ⟶ (Scheme.Modules.restrictFunctor U.ι).obj N)
    (fV : (Scheme.Modules.restrictFunctor V.ι).obj M ⟶ (Scheme.Modules.restrictFunctor V.ι).obj N)
    (hcompat : (resResIso X U V).hom.app M ≫
        (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_right : U ⊓ V ≤ V))).map fV =
      (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U))).map fU ≫
        (resResIso X U V).hom.app N) :
    ∃ f : M ⟶ N,
      (Scheme.Modules.restrictFunctor U.ι).map f = fU ∧
      (Scheme.Modules.restrictFunctor V.ι).map f = fV := by
  let iU := X.homOfLE (inf_le_left : U ⊓ V ≤ U)
  let iV := X.homOfLE (inf_le_right : U ⊓ V ≤ V)
  have hiU_img : ∀ W : ((U ⊓ V : X.Opens) : Scheme.{u}).Opens,
      U.ι ''ᵁ (iU ''ᵁ W) = (U ⊓ V).ι ''ᵁ W := fun W => by
    simp only [← Scheme.Hom.comp_image, iU, Scheme.homOfLE_ι]
  have hiV_img : ∀ W : ((U ⊓ V : X.Opens) : Scheme.{u}).Opens,
      V.ι ''ᵁ (iV ''ᵁ W) = (U ⊓ V).ι ''ᵁ W := fun W => by
    simp only [← Scheme.Hom.comp_image, iV, Scheme.homOfLE_ι]
  have hiUV_img : ∀ W : ((U ⊓ V : X.Opens) : Scheme.{u}).Opens,
      U.ι ''ᵁ (iU ''ᵁ W) = V.ι ''ᵁ (iV ''ᵁ W) := fun W => by
    rw [hiU_img W, hiV_img W]
  have hcomp_app : ∀ (W : ((U ⊓ V : X.Opens) : Scheme.{u}).Opens) (y : Γ(M, (U ⊓ V).ι ''ᵁ W)),
      fU.val.app (op (iU ''ᵁ W)) (M.presheaf.map (eqToHom (hiU_img W)).op y) =
      N.presheaf.map (eqToHom (hiUV_img W)).op
        (fV.val.app (op (iV ''ᵁ W)) (M.presheaf.map (eqToHom (hiV_img W)).op y)) := by
    intro W y
    have h1 := congrArg (fun φ : ((Scheme.Modules.restrictFunctor U.ι ⋙
        Scheme.Modules.restrictFunctor iU).obj M) ⟶ _ =>
      φ.val.app (op W) (M.presheaf.map (eqToHom (hiU_img W)).op y)) hcompat
    have hres : ∀ (P : X.Modules) (z : Γ(P, U.ι ''ᵁ (iU ''ᵁ W))),
        ((resResIso X U V).hom.app P).val.app (op W) z =
          P.presheaf.map (eqToHom (hiUV_img W).symm).op z := fun P z => by
      dsimp [resResIso, Scheme.Modules.restrictFunctorComp, Scheme.Modules.restrictFunctorCongr]
      erw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]
      rfl
    change fV.val.app (op (iV ''ᵁ W)) (((resResIso X U V).hom.app M).val.app (op W)
        (M.presheaf.map (eqToHom (hiU_img W)).op y)) =
      ((resResIso X U V).hom.app N).val.app (op W)
        (fU.val.app (op (iU ''ᵁ W)) (M.presheaf.map (eqToHom (hiU_img W)).op y)) at h1
    erw [hres M, hres N] at h1
    have h2 : M.presheaf.map (eqToHom (hiUV_img W).symm).op
        (M.presheaf.map (eqToHom (hiU_img W)).op y) =
        M.presheaf.map (eqToHom (hiV_img W)).op y := by
      erw [← PresheafOfModules.map_comp_apply]; rfl
    erw [h2] at h1
    have h3 := congrArg (N.presheaf.map (eqToHom (hiUV_img W)).op) h1
    change N.presheaf.map (eqToHom (hiUV_img W)).op
        (fV.val.app (op (iV ''ᵁ W)) (M.presheaf.map (eqToHom (hiV_img W)).op y)) =
      N.presheaf.map (eqToHom (hiUV_img W)).op
        (N.presheaf.map (eqToHom (hiUV_img W).symm).op
          (fU.val.app (op (iU ''ᵁ W)) (M.presheaf.map (eqToHom (hiU_img W)).op y))) at h3
    erw [← PresheafOfModules.map_comp_apply] at h3
    change _ = N.presheaf.map (𝟙 _) _ at h3
    rw [CategoryTheory.Functor.map_id] at h3
    exact h3.symm
  have hglue_pt : ∀ (W : X.Opens) (x : Γ(M, W)),
      ∃! s : Γ(N, W),
        N.presheaf.map (homOfLE (show U.ι ''ᵁ (U.ι ⁻¹ᵁ W) ≤ W by
          rintro _ ⟨y, hy, rfl⟩; exact hy)).op s =
          fU.val.app (op (U.ι ⁻¹ᵁ W))
            (M.presheaf.map (homOfLE (show U.ι ''ᵁ (U.ι ⁻¹ᵁ W) ≤ W by
              rintro _ ⟨y, hy, rfl⟩; exact hy)).op x) ∧
        N.presheaf.map (homOfLE (show V.ι ''ᵁ (V.ι ⁻¹ᵁ W) ≤ W by
          rintro _ ⟨y, hy, rfl⟩; exact hy)).op s =
          fV.val.app (op (V.ι ⁻¹ᵁ W))
            (M.presheaf.map (homOfLE (show V.ι ''ᵁ (V.ι ⁻¹ᵁ W) ≤ W by
              rintro _ ⟨y, hy, rfl⟩; exact hy)).op x) := by
    intro W x
    let U₁ : Bool → X.Opens := fun b => if b then U.ι ''ᵁ (U.ι ⁻¹ᵁ W) else V.ι ''ᵁ (V.ι ⁻¹ᵁ W)
    have hle : ∀ b, U₁ b ≤ W := by
      rintro (_ | _) _ ⟨y, hy, rfl⟩ <;> exact hy
    have hcov : W ≤ iSup U₁ := by
      intro z hz
      have hz' : z ∈ U ⊔ V := by rw [hUV]; trivial
      rcases hz' with hzU | hzV
      · exact TopologicalSpace.Opens.mem_iSup.2 ⟨true, ⟨⟨z, hzU⟩, hz, rfl⟩⟩
      · exact TopologicalSpace.Opens.mem_iSup.2 ⟨false, ⟨⟨z, hzV⟩, hz, rfl⟩⟩
    have hiU_le : iU ''ᵁ ((U ⊓ V).ι ⁻¹ᵁ W) ≤ U.ι ⁻¹ᵁ W := by
      intro y hy
      have hy' : U.ι y ∈ U.ι ''ᵁ (iU ''ᵁ ((U ⊓ V).ι ⁻¹ᵁ W)) := ⟨y, hy, rfl⟩
      rw [hiU_img] at hy'
      rcases hy' with ⟨z, hzW, hzy⟩
      simpa [← hzy] using hzW
    have hiV_le : iV ''ᵁ ((U ⊓ V).ι ⁻¹ᵁ W) ≤ V.ι ⁻¹ᵁ W := by
      intro y hy
      have hy' : V.ι y ∈ V.ι ''ᵁ (iV ''ᵁ ((U ⊓ V).ι ⁻¹ᵁ W)) := ⟨y, hy, rfl⟩
      rw [hiV_img] at hy'
      rcases hy' with ⟨z, hzW, hzy⟩
      simpa [← hzy] using hzW
    let sf : ∀ b, Γ(N, U₁ b) := fun b =>
      match b with
      | true => fU.val.app (op (U.ι ⁻¹ᵁ W)) (M.presheaf.map (homOfLE (hle true)).op x)
      | false => fV.val.app (op (V.ι ⁻¹ᵁ W)) (M.presheaf.map (homOfLE (hle false)).op x)
    have hsf : TopCat.Presheaf.IsCompatible N.presheaf U₁ sf := by
      intro b₁ b₂
      cases b₁ <;> cases b₂
      · rfl
      · have hEq : U₁ false ⊓ U₁ true = (U ⊓ V).ι ''ᵁ ((U ⊓ V).ι ⁻¹ᵁ W) := by
          ext z
          constructor
          · rintro ⟨⟨⟨z, hzV⟩, hzW, rfl⟩, ⟨⟨z', hzU⟩, _, hzz⟩⟩
            cases hzz
            exact ⟨⟨z, hzU, hzV⟩, hzW, rfl⟩
          · rintro ⟨⟨z, hzU, hzV⟩, hzW, rfl⟩
            exact ⟨⟨⟨z, hzV⟩, hzW, rfl⟩, ⟨⟨z, hzU⟩, hzW, rfl⟩⟩
        have hnatU := PresheafOfModules.naturality_apply fU.val (homOfLE hiU_le).op
          (M.presheaf.map (homOfLE (hle true)).op x)
        have hnatV := PresheafOfModules.naturality_apply fV.val (homOfLE hiV_le).op
          (M.presheaf.map (homOfLE (hle false)).op x)
        have hcomp := hcomp_app ((U ⊓ V).ι ⁻¹ᵁ W)
          (M.presheaf.map (homOfLE (by rw [← hEq]; exact le_trans inf_le_left (hle false))).op x)
        dsimp [sf]
        have hEqU : U₁ false ⊓ U₁ true = U.ι ''ᵁ (iU ''ᵁ ((U ⊓ V).ι ⁻¹ᵁ W)) :=
          hEq.trans (hiU_img _).symm
        have hEqV : U₁ false ⊓ U₁ true = V.ι ''ᵁ (iV ''ᵁ ((U ⊓ V).ι ⁻¹ᵁ W)) :=
          hEq.trans (hiV_img _).symm
        have hU' : N.presheaf.map (homOfLE inf_le_right).op
            (fU.val.app (op (U.ι ⁻¹ᵁ W)) (M.presheaf.map (homOfLE (hle true)).op x)) =
            N.presheaf.map (eqToHom hEqU).op
              (fU.val.app (op (iU ''ᵁ ((U ⊓ V).ι ⁻¹ᵁ W)))
                (M.presheaf.map (eqToHom (hiU_img _)).op
                  (M.presheaf.map (homOfLE (by rw [← hEq]; exact le_trans inf_le_left (hle false))).op x))) := by
          have h1 : N.presheaf.map (homOfLE inf_le_right).op
              (fU.val.app (op (U.ι ⁻¹ᵁ W)) (M.presheaf.map (homOfLE (hle true)).op x)) =
              N.presheaf.map (eqToHom hEqU).op
                (N.presheaf.map (U.ι.opensFunctor.map (homOfLE hiU_le)).op
                  (fU.val.app (op (U.ι ⁻¹ᵁ W)) (M.presheaf.map (homOfLE (hle true)).op x))) := by
            erw [← PresheafOfModules.map_comp_apply]; rfl
          rw [h1]
          change N.presheaf.map (eqToHom hEqU).op
            (((Scheme.Modules.restrictFunctor U.ι).obj N).val.map (homOfLE hiU_le).op
              (fU.val.app (op (U.ι ⁻¹ᵁ W)) (M.presheaf.map (homOfLE (hle true)).op x))) = _
          erw [← hnatU]
          congr 2
          change M.presheaf.map _ (M.presheaf.map _ x) = M.presheaf.map _ (M.presheaf.map _ x)
          erw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]; rfl
        have hV' : N.presheaf.map (homOfLE inf_le_left).op
            (fV.val.app (op (V.ι ⁻¹ᵁ W)) (M.presheaf.map (homOfLE (hle false)).op x)) =
            N.presheaf.map (eqToHom hEqV).op
              (fV.val.app (op (iV ''ᵁ ((U ⊓ V).ι ⁻¹ᵁ W)))
                (M.presheaf.map (eqToHom (hiV_img _)).op
                  (M.presheaf.map (homOfLE (by rw [← hEq]; exact le_trans inf_le_left (hle false))).op x))) := by
          have h1 : N.presheaf.map (homOfLE inf_le_left).op
              (fV.val.app (op (V.ι ⁻¹ᵁ W)) (M.presheaf.map (homOfLE (hle false)).op x)) =
              N.presheaf.map (eqToHom hEqV).op
                (N.presheaf.map (V.ι.opensFunctor.map (homOfLE hiV_le)).op
                  (fV.val.app (op (V.ι ⁻¹ᵁ W)) (M.presheaf.map (homOfLE (hle false)).op x))) := by
            erw [← PresheafOfModules.map_comp_apply]; rfl
          rw [h1]
          change N.presheaf.map (eqToHom hEqV).op
            (((Scheme.Modules.restrictFunctor V.ι).obj N).val.map (homOfLE hiV_le).op
              (fV.val.app (op (V.ι ⁻¹ᵁ W)) (M.presheaf.map (homOfLE (hle false)).op x))) = _
          erw [← hnatV]
          congr 2
          change M.presheaf.map _ (M.presheaf.map _ x) = M.presheaf.map _ (M.presheaf.map _ x)
          erw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]; rfl
        erw [hU', hV', hcomp]
        symm
        change N.val.map (eqToHom hEqU).op (N.val.map (eqToHom (hiUV_img _)).op _) =
          N.val.map (eqToHom hEqV).op _
        erw [← PresheafOfModules.map_comp_apply]
        rfl
      · have hEq : U₁ true ⊓ U₁ false = (U ⊓ V).ι ''ᵁ ((U ⊓ V).ι ⁻¹ᵁ W) := by
          ext z
          constructor
          · rintro ⟨⟨⟨z, hzU⟩, hzW, rfl⟩, ⟨⟨z', hzV⟩, _, hzz⟩⟩
            cases hzz
            exact ⟨⟨z, hzU, hzV⟩, hzW, rfl⟩
          · rintro ⟨⟨z, hzU, hzV⟩, hzW, rfl⟩
            exact ⟨⟨⟨z, hzU⟩, hzW, rfl⟩, ⟨⟨z, hzV⟩, hzW, rfl⟩⟩
        have hnatU := PresheafOfModules.naturality_apply fU.val (homOfLE hiU_le).op
          (M.presheaf.map (homOfLE (hle true)).op x)
        have hnatV := PresheafOfModules.naturality_apply fV.val (homOfLE hiV_le).op
          (M.presheaf.map (homOfLE (hle false)).op x)
        have hcomp := hcomp_app ((U ⊓ V).ι ⁻¹ᵁ W)
          (M.presheaf.map (homOfLE (by rw [← hEq]; exact le_trans inf_le_left (hle true))).op x)
        dsimp [sf]
        have hEqU : U₁ true ⊓ U₁ false = U.ι ''ᵁ (iU ''ᵁ ((U ⊓ V).ι ⁻¹ᵁ W)) :=
          hEq.trans (hiU_img _).symm
        have hEqV : U₁ true ⊓ U₁ false = V.ι ''ᵁ (iV ''ᵁ ((U ⊓ V).ι ⁻¹ᵁ W)) :=
          hEq.trans (hiV_img _).symm
        have hU' : N.presheaf.map (homOfLE inf_le_left).op
            (fU.val.app (op (U.ι ⁻¹ᵁ W)) (M.presheaf.map (homOfLE (hle true)).op x)) =
            N.presheaf.map (eqToHom hEqU).op
              (fU.val.app (op (iU ''ᵁ ((U ⊓ V).ι ⁻¹ᵁ W)))
                (M.presheaf.map (eqToHom (hiU_img _)).op
                  (M.presheaf.map (homOfLE (by rw [← hEq]; exact le_trans inf_le_left (hle true))).op x))) := by
          have h1 : N.presheaf.map (homOfLE inf_le_left).op
              (fU.val.app (op (U.ι ⁻¹ᵁ W)) (M.presheaf.map (homOfLE (hle true)).op x)) =
              N.presheaf.map (eqToHom hEqU).op
                (N.presheaf.map (U.ι.opensFunctor.map (homOfLE hiU_le)).op
                  (fU.val.app (op (U.ι ⁻¹ᵁ W)) (M.presheaf.map (homOfLE (hle true)).op x))) := by
            erw [← PresheafOfModules.map_comp_apply]; rfl
          rw [h1]
          change N.presheaf.map (eqToHom hEqU).op
            (((Scheme.Modules.restrictFunctor U.ι).obj N).val.map (homOfLE hiU_le).op
              (fU.val.app (op (U.ι ⁻¹ᵁ W)) (M.presheaf.map (homOfLE (hle true)).op x))) = _
          erw [← hnatU]
          congr 2
          change M.presheaf.map _ (M.presheaf.map _ x) = M.presheaf.map _ (M.presheaf.map _ x)
          erw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]; rfl
        have hV' : N.presheaf.map (homOfLE inf_le_right).op
            (fV.val.app (op (V.ι ⁻¹ᵁ W)) (M.presheaf.map (homOfLE (hle false)).op x)) =
            N.presheaf.map (eqToHom hEqV).op
              (fV.val.app (op (iV ''ᵁ ((U ⊓ V).ι ⁻¹ᵁ W)))
                (M.presheaf.map (eqToHom (hiV_img _)).op
                  (M.presheaf.map (homOfLE (by rw [← hEq]; exact le_trans inf_le_left (hle true))).op x))) := by
          have h1 : N.presheaf.map (homOfLE inf_le_right).op
              (fV.val.app (op (V.ι ⁻¹ᵁ W)) (M.presheaf.map (homOfLE (hle false)).op x)) =
              N.presheaf.map (eqToHom hEqV).op
                (N.presheaf.map (V.ι.opensFunctor.map (homOfLE hiV_le)).op
                  (fV.val.app (op (V.ι ⁻¹ᵁ W)) (M.presheaf.map (homOfLE (hle false)).op x))) := by
            erw [← PresheafOfModules.map_comp_apply]; rfl
          rw [h1]
          change N.presheaf.map (eqToHom hEqV).op
            (((Scheme.Modules.restrictFunctor V.ι).obj N).val.map (homOfLE hiV_le).op
              (fV.val.app (op (V.ι ⁻¹ᵁ W)) (M.presheaf.map (homOfLE (hle false)).op x))) = _
          erw [← hnatV]
          congr 2
          change M.presheaf.map _ (M.presheaf.map _ x) = M.presheaf.map _ (M.presheaf.map _ x)
          erw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]; rfl
        erw [hU', hV', hcomp]
        change N.val.map (eqToHom hEqU).op (N.val.map (eqToHom (hiUV_img _)).op _) =
          N.val.map (eqToHom hEqV).op _
        erw [← PresheafOfModules.map_comp_apply]
        rfl
      · rfl
    obtain ⟨gl, hgl, huniq⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨N.presheaf, N.isSheaf⟩
      U₁ W (fun b => homOfLE (hle b)) hcov sf hsf
    refine ⟨gl, ⟨hgl true, hgl false⟩, fun s ⟨hsU, hsV⟩ => huniq s ?_⟩
    rintro (_ | _)
    · exact hsV
    · exact hsU
  let fFun (W : X.Opens) (x : M.val.obj (op W)) : N.val.obj (op W) := (hglue_pt W x).choose
  have hfSpec (W : X.Opens) (x : M.val.obj (op W)) := (hglue_pt W x).choose_spec.1
  have hfUniq (W : X.Opens) (x : M.val.obj (op W)) := (hglue_pt W x).choose_spec.2
  let f : M ⟶ N := (SheafOfModules.fullyFaithfulForget _).preimage
    { app := fun W => ModuleCat.ofHom
        { toFun := fFun W.unop
          map_add' := fun x y => by
            refine (hfUniq W.unop (x + y) (fFun W.unop x + fFun W.unop y) ?_).symm
            constructor
            · erw [map_add, (hfSpec W.unop x).1, (hfSpec W.unop y).1, map_add, map_add]
              rfl
            · erw [map_add, (hfSpec W.unop x).2, (hfSpec W.unop y).2, map_add, map_add]
              rfl
          map_smul' := fun r x => by
            refine (hfUniq W.unop (r • x) (r • fFun W.unop x) ?_).symm
            constructor
            · have hleU : U.ι ''ᵁ (U.ι ⁻¹ᵁ W.unop) ≤ W.unop := by rintro _ ⟨y, hy, rfl⟩; exact hy
              have h1 := (hfSpec W.unop x).1
              have h2 := M.val.map_smul (homOfLE hleU).op r x
              have h3 := N.val.map_smul (homOfLE hleU).op r (fFun W.unop x)
              let r' : (U : Scheme.{u}).ringCatSheaf.obj.obj (op (U.ι ⁻¹ᵁ W.unop)) :=
                (U.ι.appIso (U.ι ⁻¹ᵁ W.unop)).hom (X.ringCatSheaf.obj.map (homOfLE hleU).op r)
              have hr' : (U.ι.appIso (U.ι ⁻¹ᵁ W.unop)).inv r' = X.ringCatSheaf.obj.map (homOfLE hleU).op r :=
                ConcreteCategory.congr_hom (Iso.hom_inv_id (U.ι.appIso (U.ι ⁻¹ᵁ W.unop))) _
              have hsmul := (fU.val.app (op (U.ι ⁻¹ᵁ W.unop))).hom.map_smul r'
                (M.val.map (homOfLE hleU).op x)
              let yN : N.val.obj (op (U.ι ''ᵁ (U.ι ⁻¹ᵁ W.unop))) :=
                fU.val.app (op (U.ι ⁻¹ᵁ W.unop)) (M.val.map (homOfLE hleU).op x)
              have hsmul' : fU.val.app (op (U.ι ⁻¹ᵁ W.unop))
                  ((X.ringCatSheaf.obj.map (homOfLE hleU).op r) • (M.val.map (homOfLE hleU).op x)) =
                (X.ringCatSheaf.obj.map (homOfLE hleU).op r) • yN := by
                rw [← hr']
                exact hsmul
              erw [h3, h1, h2, hsmul']
              rfl
            · have hleV : V.ι ''ᵁ (V.ι ⁻¹ᵁ W.unop) ≤ W.unop := by rintro _ ⟨y, hy, rfl⟩; exact hy
              have h1 := (hfSpec W.unop x).2
              have h2 := M.val.map_smul (homOfLE hleV).op r x
              have h3 := N.val.map_smul (homOfLE hleV).op r (fFun W.unop x)
              let r' : (V : Scheme.{u}).ringCatSheaf.obj.obj (op (V.ι ⁻¹ᵁ W.unop)) :=
                (V.ι.appIso (V.ι ⁻¹ᵁ W.unop)).hom (X.ringCatSheaf.obj.map (homOfLE hleV).op r)
              have hr' : (V.ι.appIso (V.ι ⁻¹ᵁ W.unop)).inv r' = X.ringCatSheaf.obj.map (homOfLE hleV).op r :=
                ConcreteCategory.congr_hom (Iso.hom_inv_id (V.ι.appIso (V.ι ⁻¹ᵁ W.unop))) _
              have hsmul := (fV.val.app (op (V.ι ⁻¹ᵁ W.unop))).hom.map_smul r'
                (M.val.map (homOfLE hleV).op x)
              let yN : N.val.obj (op (V.ι ''ᵁ (V.ι ⁻¹ᵁ W.unop))) :=
                fV.val.app (op (V.ι ⁻¹ᵁ W.unop)) (M.val.map (homOfLE hleV).op x)
              have hsmul' : fV.val.app (op (V.ι ⁻¹ᵁ W.unop))
                  ((X.ringCatSheaf.obj.map (homOfLE hleV).op r) • (M.val.map (homOfLE hleV).op x)) =
                (X.ringCatSheaf.obj.map (homOfLE hleV).op r) • yN := by
                rw [← hr']
                exact hsmul
              erw [h3, h1, h2, hsmul']
              rfl }
      naturality := fun {W₁ W₂} g => by
        ext x
        change fFun W₂.unop (M.presheaf.map g x) = N.presheaf.map g (fFun W₁.unop x)
        refine (hfUniq W₂.unop (M.presheaf.map g x) (N.presheaf.map g (fFun W₁.unop x)) ?_).symm
        constructor
        · have h1 := (hfSpec W₁.unop x).1
          have hnatU := PresheafOfModules.naturality_apply fU.val
            ((TopologicalSpace.Opens.map U.ι.base).map g.unop).op
            (M.presheaf.map (homOfLE (show U.ι ''ᵁ (U.ι ⁻¹ᵁ W₁.unop) ≤ W₁.unop by
              rintro _ ⟨y, hy, rfl⟩; exact hy)).op x)
          have h2 : N.presheaf.map (homOfLE (show U.ι ''ᵁ (U.ι ⁻¹ᵁ W₂.unop) ≤ W₂.unop by
              rintro _ ⟨y, hy, rfl⟩; exact hy)).op (N.presheaf.map g (fFun W₁.unop x)) =
              N.presheaf.map (U.ι.opensFunctor.map ((TopologicalSpace.Opens.map U.ι.base).map g.unop)).op
                (N.presheaf.map (homOfLE (show U.ι ''ᵁ (U.ι ⁻¹ᵁ W₁.unop) ≤ W₁.unop by
                  rintro _ ⟨y, hy, rfl⟩; exact hy)).op (fFun W₁.unop x)) := by
            erw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]; rfl
          rw [h2, h1]
          change ((Scheme.Modules.restrictFunctor U.ι).obj N).val.map _ _ = _
          erw [← hnatU]
          congr 1
          change M.presheaf.map _ (M.presheaf.map _ x) = M.presheaf.map _ (M.presheaf.map _ x)
          erw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]; rfl
        · have h1 := (hfSpec W₁.unop x).2
          have hnatV := PresheafOfModules.naturality_apply fV.val
            ((TopologicalSpace.Opens.map V.ι.base).map g.unop).op
            (M.presheaf.map (homOfLE (show V.ι ''ᵁ (V.ι ⁻¹ᵁ W₁.unop) ≤ W₁.unop by
              rintro _ ⟨y, hy, rfl⟩; exact hy)).op x)
          have h2 : N.presheaf.map (homOfLE (show V.ι ''ᵁ (V.ι ⁻¹ᵁ W₂.unop) ≤ W₂.unop by
              rintro _ ⟨y, hy, rfl⟩; exact hy)).op (N.presheaf.map g (fFun W₁.unop x)) =
              N.presheaf.map (V.ι.opensFunctor.map ((TopologicalSpace.Opens.map V.ι.base).map g.unop)).op
                (N.presheaf.map (homOfLE (show V.ι ''ᵁ (V.ι ⁻¹ᵁ W₁.unop) ≤ W₁.unop by
                  rintro _ ⟨y, hy, rfl⟩; exact hy)).op (fFun W₁.unop x)) := by
            erw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]; rfl
          rw [h2, h1]
          change ((Scheme.Modules.restrictFunctor V.ι).obj N).val.map _ _ = _
          erw [← hnatV]
          congr 1
          change M.presheaf.map _ (M.presheaf.map _ x) = M.presheaf.map _ (M.presheaf.map _ x)
          erw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]; rfl }
  refine ⟨f, ?_, ?_⟩
  · apply (SheafOfModules.fullyFaithfulForget _).map_injective
    apply PresheafOfModules.hom_ext
    intro W
    ext x
    have hEq : U.ι ''ᵁ (U.ι ⁻¹ᵁ (U.ι ''ᵁ W.unop)) = U.ι ''ᵁ W.unop :=
      image_preimage_eq_of_le_opensRange U.ι (image_le_opensRange U.ι W.unop)
    have h1 := (hfSpec (U.ι ''ᵁ W.unop) x).1
    have hnat := PresheafOfModules.naturality_apply fU.val
      (eqToHom (U.ι.preimage_image_eq W.unop)).op x
    have h2 : N.presheaf.map (eqToHom hEq.symm).op
        (N.presheaf.map (homOfLE (show U.ι ''ᵁ (U.ι ⁻¹ᵁ (U.ι ''ᵁ W.unop)) ≤ U.ι ''ᵁ W.unop by
          rw [hEq])).op (fFun (U.ι ''ᵁ W.unop) x)) = fFun (U.ι ''ᵁ W.unop) x := by
      erw [← PresheafOfModules.map_comp_apply]
      change N.presheaf.map (𝟙 _) (fFun (U.ι ''ᵁ W.unop) x) = _
      rw [CategoryTheory.Functor.map_id]; rfl
    change fFun (U.ι ''ᵁ W.unop) x = fU.val.app W x
    rw [← h2, h1]
    have h3 : M.presheaf.map (homOfLE (show U.ι ''ᵁ (U.ι ⁻¹ᵁ (U.ι ''ᵁ W.unop)) ≤ U.ι ''ᵁ W.unop by
        rw [hEq])).op x = ((Scheme.Modules.restrictFunctor U.ι).obj M).val.map
        (eqToHom (U.ι.preimage_image_eq W.unop)).op x := rfl
    rw [h3, hnat]
    change N.presheaf.map _ (N.presheaf.map _ (fU.val.app W x)) = _
    erw [← PresheafOfModules.map_comp_apply]
    change N.presheaf.map (𝟙 _) (fU.val.app W x) = _
    rw [CategoryTheory.Functor.map_id]; rfl
  · apply (SheafOfModules.fullyFaithfulForget _).map_injective
    apply PresheafOfModules.hom_ext
    intro W
    ext x
    have hEq : V.ι ''ᵁ (V.ι ⁻¹ᵁ (V.ι ''ᵁ W.unop)) = V.ι ''ᵁ W.unop :=
      image_preimage_eq_of_le_opensRange V.ι (image_le_opensRange V.ι W.unop)
    have h1 := (hfSpec (V.ι ''ᵁ W.unop) x).2
    have hnat := PresheafOfModules.naturality_apply fV.val
      (eqToHom (V.ι.preimage_image_eq W.unop)).op x
    have h2 : N.presheaf.map (eqToHom hEq.symm).op
        (N.presheaf.map (homOfLE (show V.ι ''ᵁ (V.ι ⁻¹ᵁ (V.ι ''ᵁ W.unop)) ≤ V.ι ''ᵁ W.unop by
          rw [hEq])).op (fFun (V.ι ''ᵁ W.unop) x)) = fFun (V.ι ''ᵁ W.unop) x := by
      erw [← PresheafOfModules.map_comp_apply]
      change N.presheaf.map (𝟙 _) (fFun (V.ι ''ᵁ W.unop) x) = _
      rw [CategoryTheory.Functor.map_id]; rfl
    change fFun (V.ι ''ᵁ W.unop) x = fV.val.app W x
    rw [← h2, h1]
    have h3 : M.presheaf.map (homOfLE (show V.ι ''ᵁ (V.ι ⁻¹ᵁ (V.ι ''ᵁ W.unop)) ≤ V.ι ''ᵁ W.unop by
        rw [hEq])).op x = ((Scheme.Modules.restrictFunctor V.ι).obj M).val.map
        (eqToHom (V.ι.preimage_image_eq W.unop)).op x := rfl
    rw [h3, hnat]
    change N.presheaf.map _ (N.presheaf.map _ (fV.val.app W x)) = _
    erw [← PresheafOfModules.map_comp_apply]
    change N.presheaf.map (𝟙 _) (fV.val.app W x) = _
    rw [CategoryTheory.Functor.map_id]; rfl

lemma cochain_eq_zero_of_restrict_eq_zero (hUV : U ⊔ V = ⊤) {K L : CochainComplex X.Modules ℤ} {n : ℤ}
    (f : Cochain K L n)
    (hU : f.map (Scheme.Modules.restrictFunctor U.ι) = 0)
    (hV : f.map (Scheme.Modules.restrictFunctor V.ι) = 0) : f = 0 := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.zero_v]
  apply hom_eq_zero_of_restrict_eq_zero hUV
  · have h1 := congrArg (fun c : Cochain _ _ n => c.v p q hpq) hU
    rw [Cochain.map_v, Cochain.zero_v] at h1
    exact h1
  · have h1 := congrArg (fun c : Cochain _ _ n => c.v p q hpq) hV
    rw [Cochain.map_v, Cochain.zero_v] at h1
    exact h1

lemma cochain_glue (hUV : U ⊔ V = ⊤) {K L : CochainComplex X.Modules ℤ} {n : ℤ}
    (fU : Cochain ((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex _ |>.obj K)
      ((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex _ |>.obj L) n)
    (fV : Cochain ((Scheme.Modules.restrictFunctor V.ι).mapHomologicalComplex _ |>.obj K)
      ((Scheme.Modules.restrictFunctor V.ι).mapHomologicalComplex _ |>.obj L) n)
    (hcompat :
      (Cochain.ofHom ((NatTrans.mapHomologicalComplex (resResIso X U V).hom _).app K)).comp
        (fV.map (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_right : U ⊓ V ≤ V)))) (zero_add n) =
      (fU.map (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U)))).comp
        (Cochain.ofHom ((NatTrans.mapHomologicalComplex (resResIso X U V).hom _).app L)) (add_zero n)) :
    ∃ f : Cochain K L n,
      f.map (Scheme.Modules.restrictFunctor U.ι) = fU ∧
      f.map (Scheme.Modules.restrictFunctor V.ι) = fV := by
  have hpt : ∀ (p q : ℤ) (hpq : p + n = q), ∃ g : K.X p ⟶ L.X q,
      (Scheme.Modules.restrictFunctor U.ι).map g = fU.v p q hpq ∧
      (Scheme.Modules.restrictFunctor V.ι).map g = fV.v p q hpq := by
    intro p q hpq
    apply hom_glue hUV (fU.v p q hpq) (fV.v p q hpq)
    have h1 := congrArg (fun c : Cochain _ _ n => c.v p q hpq) hcompat
    erw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
      Cochain.ofHom_v, Cochain.map_v, Cochain.map_v] at h1
    exact h1
  refine ⟨Cochain.mk (fun p q hpq => (hpt p q hpq).choose), ?_, ?_⟩
  · apply Cochain.ext; intro p q hpq
    rw [Cochain.map_v]; exact (hpt p q hpq).choose_spec.1
  · apply Cochain.ext; intro p q hpq
    rw [Cochain.map_v]; exact (hpt p q hpq).choose_spec.2

lemma cochain_restrict_surjective_of_injective {K L : CochainComplex X.Modules ℤ}
    (hL : ∀ m, Injective (L.X m)) (n : ℤ)
    (g : Cochain
      (((Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U))).mapHomologicalComplex _).obj
        (((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex _).obj K))
      (((Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U))).mapHomologicalComplex _).obj
        (((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex _).obj L)) n) :
    ∃ k : Cochain
      (((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex _).obj K)
      (((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex _).obj L) n,
      k.map (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U))) = g := by
  have hpt : ∀ (p q : ℤ) (hpq : p + n = q),
      ∃ f : ((Scheme.Modules.restrictFunctor U.ι).obj (K.X p)) ⟶
        ((Scheme.Modules.restrictFunctor U.ι).obj (L.X q)),
        (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U))).map f = g.v p q hpq := by
    intro p q hpq
    haveI := hL q
    haveI : Injective ((Scheme.Modules.restrictFunctor U.ι).obj (L.X q)) :=
      restrictFunctor_preservesInjective U.ι (L.X q)
    exact restrictFunctor_hom_surjective_of_injective (X.homOfLE (inf_le_left : U ⊓ V ≤ U))
      ((Scheme.Modules.restrictFunctor U.ι).obj (K.X p))
      ((Scheme.Modules.restrictFunctor U.ι).obj (L.X q))
      (g.v p q hpq)
  refine ⟨Cochain.mk (fun p q hpq => (hpt p q hpq).choose), ?_⟩
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.map_v]
  exact (hpt p q hpq).choose_spec

end SheafGluing

/-! Part 4: Fully faithfulness of `toHoPullback` -/

section FullyFaithful

variable {X : Scheme.{u}} {U V : X.Opens}

set_option maxHeartbeats 400000 in
lemma toHoPullback_hom_quasiIso (hUV : U ⊔ V = ⊤) (h : RestrictionPreserves.{u})
    (K L : (LbQcoh X).Obj) (n : ℤ) :
    let P := resDG h U.ι
    let Q := resDG h V.ι
    let F := resDG h (X.homOfLE (inf_le_left : U ⊓ V ≤ U))
    let G := resDG h (X.homOfLE (inf_le_right : U ⊓ V ≤ V))
    let θ : DGNatIso (P.comp F) (Q.comp G) :=
      complexDGNatIso (resResIso X U V) (h _ _ _) (h _ _ _) (h _ _ _) (h _ _ _)
    let Φ := toHoPullback P Q F G θ
    (∀ f : (LbQcoh X).Hom K L n, (LbQcoh X).d n (n + 1) rfl f = 0 →
      (∃ g : (hoPullback F G).Hom (Φ.obj K) (Φ.obj L) (n - 1),
        (hoPullback F G).d (n - 1) n (by omega) g = Φ.map n f) →
      ∃ g : (LbQcoh X).Hom K L (n - 1), (LbQcoh X).d (n - 1) n (by omega) g = f) ∧
    (∀ g : (hoPullback F G).Hom (Φ.obj K) (Φ.obj L) n,
      (hoPullback F G).d n (n + 1) rfl g = 0 →
      ∃ f : (LbQcoh X).Hom K L n, (LbQcoh X).d n (n + 1) rfl f = 0 ∧
        ∃ k : (hoPullback F G).Hom (Φ.obj K) (Φ.obj L) (n - 1),
          (hoPullback F G).d (n - 1) n (by omega) k = Φ.map n f - g) := by
  intro P Q F G θ Φ
  let C := LbQcoh ((U ⊓ V : X.Opens) : Scheme.{u})
  let θ' : DGNatIso (P.comp F) (Q.comp G) := θ
  constructor
  · intro f _ ⟨⟨u, v, h⟩, hg⟩
    change (LbQcoh U).Hom (P.obj K) (P.obj L) (n - 1) at u
    change (LbQcoh V).Hom (Q.obj K) (Q.obj L) (n - 1) at v
    change C.Hom ((P.comp F).obj K) ((Q.comp G).obj L) (n - 1 - 1) at h
    have hu : (LbQcoh U).d (n - 1) n (by omega) u = P.map n f := congrArg Prod.fst hg
    have hv : (LbQcoh V).d (n - 1) n (by omega) v = Q.map n f := congrArg (fun p => p.2.1) hg
    have hh : - C.d (n - 1 - 1) (n - 1) (by omega) h +
        (C.comp (zero_add (n - 1)) (θ'.hom K) (G.map (n - 1) v) -
          C.comp (add_zero (n - 1)) (F.map (n - 1) u) (θ'.hom L)) = 0 := by
      have h3 := congrArg (fun p => p.2.2) hg
      exact h3
    obtain ⟨k, hk⟩ := cochain_restrict_surjective_of_injective (U := U) (V := V) L.2.1 (n - 1 - 1)
      (C.comp (add_zero (n - 1 - 1)) h (θ'.inv L))
    change (LbQcoh U).Hom (P.obj K) (P.obj L) (n - 1 - 1) at k
    let u' : (LbQcoh U).Hom (P.obj K) (P.obj L) (n - 1) :=
      u + (LbQcoh U).d (n - 1 - 1) (n - 1) (by omega) k
    have hfk : C.comp (add_zero (n - 1 - 1)) (F.map (n - 1 - 1) k) (θ'.hom L) = h := by
      change C.comp (add_zero (n - 1 - 1)) (k.map (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U)))) (θ'.hom L) = h
      erw [hk]
      rw [C.assoc (add_zero (n - 1 - 1)) (add_zero 0)
        (add_zero (n - 1 - 1)) (add_zero (n - 1 - 1)),
        θ'.inv_hom L, C.comp_id]
    have hcompat : C.comp (zero_add (n - 1)) (θ'.hom K) (G.map (n - 1) v) =
        C.comp (add_zero (n - 1)) (F.map (n - 1) u') (θ'.hom L) := by
      have hdk : C.comp (add_zero (n - 1)) (F.map (n - 1) ((LbQcoh U).d (n - 1 - 1) (n - 1) (by omega) k)) (θ'.hom L) =
          C.d (n - 1 - 1) (n - 1) (by omega) h := by
        rw [F.map_d (n - 1 - 1) (n - 1) (by omega) k, ← hfk]
        have hd := C.d_comp (n := n - 1 - 1) (n' := n - 1) (p' := n - 1) (q' := 1) (add_zero (n - 1 - 1))
          (by omega) (by omega) (zero_add 1) (by omega) (by omega) (F.map (n - 1 - 1) k) (θ'.hom L)
        rw [θ'.d_hom L, map_zero, zero_add, Int.negOnePow_zero, one_smul] at hd
        exact hd.symm
      dsimp only [u']
      rw [map_add, map_add, AddMonoidHom.add_apply, hdk]
      have hsub : C.comp (zero_add (n - 1)) (θ'.hom K) (G.map (n - 1) v) -
          C.comp (add_zero (n - 1)) (F.map (n - 1) u) (θ'.hom L) =
          C.d (n - 1 - 1) (n - 1) (by omega) h := by
        rw [← sub_eq_zero,
          show (C.comp (zero_add (n - 1)) (θ'.hom K) (G.map (n - 1) v) -
            C.comp (add_zero (n - 1)) (F.map (n - 1) u) (θ'.hom L)) -
            C.d (n - 1 - 1) (n - 1) (by omega) h =
            - C.d (n - 1 - 1) (n - 1) (by omega) h +
              (C.comp (zero_add (n - 1)) (θ'.hom K) (G.map (n - 1) v) -
                C.comp (add_zero (n - 1)) (F.map (n - 1) u) (θ'.hom L)) by abel]
        exact hh
      calc C.comp (zero_add (n - 1)) (θ'.hom K) (G.map (n - 1) v)
          = C.comp (add_zero (n - 1)) (F.map (n - 1) u) (θ'.hom L) +
              (C.comp (zero_add (n - 1)) (θ'.hom K) (G.map (n - 1) v) -
                C.comp (add_zero (n - 1)) (F.map (n - 1) u) (θ'.hom L)) := by abel
        _ = C.comp (add_zero (n - 1)) (F.map (n - 1) u) (θ'.hom L) +
              C.d (n - 1 - 1) (n - 1) (by omega) h := by rw [hsub]
    obtain ⟨w, hwU, hwV⟩ := cochain_glue hUV u' v hcompat
    refine ⟨w, ?_⟩
    rw [← sub_eq_zero]
    apply cochain_eq_zero_of_restrict_eq_zero hUV
    · rw [Cochain.map_sub, sub_eq_zero]
      change P.map n ((LbQcoh X).d (n - 1) n (by omega) w) = P.map n f
      rw [P.map_d]
      change (LbQcoh U).d (n - 1) n (by omega) (w.map (Scheme.Modules.restrictFunctor U.ι)) = P.map n f
      rw [hwU]
      dsimp only [u']
      rw [map_add, (LbQcoh U).d_d (n - 1 - 1) (n - 1) n (by omega) (by omega) k, add_zero, hu]
    · rw [Cochain.map_sub, sub_eq_zero]
      change Q.map n ((LbQcoh X).d (n - 1) n (by omega) w) = Q.map n f
      rw [Q.map_d]
      change (LbQcoh V).d (n - 1) n (by omega) (w.map (Scheme.Modules.restrictFunctor V.ι)) = Q.map n f
      rw [hwV, hv]
  · rintro ⟨u, v, h⟩ hg
    change (LbQcoh U).Hom (P.obj K) (P.obj L) n at u
    change (LbQcoh V).Hom (Q.obj K) (Q.obj L) n at v
    change C.Hom ((P.comp F).obj K) ((Q.comp G).obj L) (n - 1) at h
    have hu : (LbQcoh U).d n (n + 1) rfl u = 0 := congrArg Prod.fst hg
    have hv : (LbQcoh V).d n (n + 1) rfl v = 0 := congrArg (fun p => p.2.1) hg
    have hh : - C.d (n - 1) n (by omega) h +
        (C.comp (zero_add n) (θ'.hom K) (G.map n v) -
          C.comp (add_zero n) (F.map n u) (θ'.hom L)) = 0 := by
      have h3 : - C.d (n - 1) (n + 1 - 1) (by omega) h +
          (C.comp (by omega : 0 + n = n + 1 - 1) (θ'.hom K) (G.map n v) -
            C.comp (by omega : n + 0 = n + 1 - 1) (F.map n u) (θ'.hom L)) = 0 :=
        congrArg (fun p => p.2.2) hg
      have hgen : ∀ (m : ℤ) (hm : n = m),
          - C.d (n - 1) m (by omega) h +
            (C.comp (by omega : 0 + n = m) (θ'.hom K) (G.map n v) -
              C.comp (by omega : n + 0 = m) (F.map n u) (θ'.hom L)) = 0 →
          - C.d (n - 1) n (by omega) h +
            (C.comp (zero_add n) (θ'.hom K) (G.map n v) -
              C.comp (add_zero n) (F.map n u) (θ'.hom L)) = 0 := by
        rintro _ rfl H; exact H
      exact hgen (n + 1 - 1) (add_sub_cancel_right n 1).symm h3
    obtain ⟨k, hk⟩ := cochain_restrict_surjective_of_injective (U := U) (V := V) L.2.1 (n - 1)
      (C.comp (add_zero (n - 1)) h (θ'.inv L))
    change (LbQcoh U).Hom (P.obj K) (P.obj L) (n - 1) at k
    have hfk : C.comp (add_zero (n - 1)) (F.map (n - 1) k) (θ'.hom L) = h := by
      change C.comp (add_zero (n - 1)) (k.map (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U)))) (θ'.hom L) = h
      erw [hk]
      rw [C.assoc (add_zero (n - 1)) (add_zero 0)
        (add_zero (n - 1)) (add_zero (n - 1)),
        θ'.inv_hom L, C.comp_id]
    let u' : (LbQcoh U).Hom (P.obj K) (P.obj L) n :=
      u + (LbQcoh U).d (n - 1) n (by omega) k
    have hcompat : C.comp (zero_add n) (θ'.hom K) (G.map n v) =
        C.comp (add_zero n) (F.map n u') (θ'.hom L) := by
      have hdk : C.comp (add_zero n) (F.map n ((LbQcoh U).d (n - 1) n (by omega) k)) (θ'.hom L) =
          C.d (n - 1) n (by omega) h := by
        rw [F.map_d (n - 1) n (by omega) k, ← hfk]
        have hd := C.d_comp (n := n - 1) (n' := n) (p' := n) (q' := 1) (add_zero (n - 1))
          (by omega) (by omega) (zero_add 1) (by omega) (by omega) (F.map (n - 1) k) (θ'.hom L)
        rw [θ'.d_hom L, map_zero, zero_add, Int.negOnePow_zero, one_smul] at hd
        exact hd.symm
      dsimp only [u']
      rw [map_add, map_add, AddMonoidHom.add_apply, hdk]
      have hsub : C.comp (zero_add n) (θ'.hom K) (G.map n v) -
          C.comp (add_zero n) (F.map n u) (θ'.hom L) =
          C.d (n - 1) n (by omega) h := by
        rw [← sub_eq_zero,
          show (C.comp (zero_add n) (θ'.hom K) (G.map n v) -
            C.comp (add_zero n) (F.map n u) (θ'.hom L)) -
            C.d (n - 1) n (by omega) h =
            - C.d (n - 1) n (by omega) h +
              (C.comp (zero_add n) (θ'.hom K) (G.map n v) -
                C.comp (add_zero n) (F.map n u) (θ'.hom L)) by abel]
        exact hh
      calc C.comp (zero_add n) (θ'.hom K) (G.map n v)
          = C.comp (add_zero n) (F.map n u) (θ'.hom L) +
              (C.comp (zero_add n) (θ'.hom K) (G.map n v) -
                C.comp (add_zero n) (F.map n u) (θ'.hom L)) := by abel
        _ = C.comp (add_zero n) (F.map n u) (θ'.hom L) + C.d (n - 1) n (by omega) h := by
            rw [hsub]
    obtain ⟨f, hfU, hfV⟩ := cochain_glue hUV u' v hcompat
    refine ⟨f, ?_, (k, 0, 0), ?_⟩
    · apply cochain_eq_zero_of_restrict_eq_zero hUV
      · change P.map (n + 1) ((LbQcoh X).d n (n + 1) rfl f) = 0
        rw [P.map_d, show P.map n f = u' from hfU]
        dsimp only [u']
        rw [map_add, hu, (LbQcoh U).d_d (n - 1) n (n + 1) (by omega) rfl k, add_zero]
      · change Q.map (n + 1) ((LbQcoh X).d n (n + 1) rfl f) = 0
        rw [Q.map_d, show Q.map n f = v from hfV, hv]
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (LbQcoh U).d (n - 1) n (by omega) k = P.map n f - u
        rw [show P.map n f = u' from hfU]
        dsimp only [u']
        abel
      · change (LbQcoh V).d (n - 1) n (by omega) 0 = Q.map n f - v
        rw [show Q.map n f = v from hfV, map_zero, sub_self]
      · change - C.d (n - 1 - 1) (n - 1) (by omega) (0 : C.Hom ((P.comp F).obj K) ((Q.comp G).obj L) (n - 1 - 1)) +
            (C.comp (zero_add (n - 1)) (θ'.hom K) (G.map (n - 1) (0 : (LbQcoh V).Hom (Q.obj K) (Q.obj L) (n - 1))) -
              C.comp (add_zero (n - 1)) (F.map (n - 1) k) (θ'.hom L)) = 0 - h
        rw [map_zero, map_zero, map_zero, neg_zero, zero_add, hfk]

end FullyFaithful

/-! Part 5: `IsHoIso` in `hoPullback` from `IsHoIso` on both factors -/

section HoPullbackIso

lemma hoPullback_isHoIso_of_fst_snd {A B C : DGCat.{v, w}}
    (F : DGFunctor A C) (G : DGFunctor B C)
    {x y : (hoPullback F G).Obj} (α : (hoPullback F G).Hom x y 0)
    (hdα : (hoPullback F G).d 0 1 (zero_add 1) α = 0)
    (h1 : A.IsHoIso α.1) (h2 : B.IsHoIso α.2.1) :
    (hoPullback F G).IsHoIso α := by
  let H := hoPullback F G
  obtain ⟨hdu, u', hdu', ⟨su, hsu⟩, ⟨tu, htu⟩⟩ := h1
  obtain ⟨hdv, v', hdv', ⟨sv, hsv⟩, ⟨tv, htv⟩⟩ := h2
  have hdh : C.d (-1) 0 (by omega) α.2.2 =
      C.comp (zero_add 0) x.glue (G.map 0 α.2.1) - C.comp (add_zero 0) (F.map 0 α.1) y.glue := by
    have h3 := congrArg (fun p => p.2.2) hdα
    dsimp [hoPullback] at h3
    rw [← sub_eq_zero]
    apply neg_eq_zero.1
    abel_nf at h3 ⊢
    exact h3
  let t1 : C.Hom (F.obj y.fst) (G.obj x.snd) (-1) :=
    C.comp (by omega : (-1) + 0 = -1) (C.comp (zero_add (-1)) (F.map 0 u') α.2.2) (G.map 0 v')
  let t2 : C.Hom (F.obj y.fst) (G.obj x.snd) (-1) :=
    C.comp (by omega : 0 + (-1) = -1) (C.comp (add_zero 0) (F.map 0 u') x.glue) (G.map (-1) sv)
  let t3 : C.Hom (F.obj y.fst) (G.obj x.snd) (-1) :=
    C.comp (by omega : (-1) + 0 = -1) (C.comp (by omega : (-1) + 0 = -1) (F.map (-1) tu) y.glue) (G.map 0 v')
  let h' : C.Hom (F.obj y.fst) (G.obj x.snd) (-1) := - t1 + t2 - t3
  have hdF : C.d 0 1 (zero_add 1) (F.map 0 u') = 0 := by rw [← F.map_d, hdu', map_zero]
  have hdG : C.d 0 1 (zero_add 1) (G.map 0 v') = 0 := by rw [← G.map_d, hdv', map_zero]
  have hdt1 : C.d (-1) 0 (by omega) t1 =
      C.comp (add_zero 0) (C.comp (add_zero 0) (F.map 0 u') x.glue) (C.d (-1) 0 (by omega) (G.map (-1) sv)) +
      C.comp (add_zero 0) (F.map 0 u') x.glue -
      C.comp (add_zero 0) (C.comp (add_zero 0) (C.d (-1) 0 (by omega) (F.map (-1) tu)) y.glue) (G.map 0 v') -
      C.comp (zero_add 0) y.glue (G.map 0 v') := by
    have e1 := C.d_comp (n := -1) (n' := 0) (p' := 0) (q' := 1) (by omega : (-1) + 0 = -1) (by omega)
      (by omega) (zero_add 1) (by omega) (by omega)
      (C.comp (zero_add (-1)) (F.map 0 u') α.2.2) (G.map 0 v')
    rw [hdG, map_zero, zero_add, Int.negOnePow_zero, one_smul] at e1
    have e2 := C.d_comp (n := -1) (n' := 0) (p' := 1) (q' := 0) (zero_add (-1)) (by omega)
      (zero_add 1) (by omega) (by omega) (by omega) (F.map 0 u') α.2.2
    rw [hdF, map_zero, AddMonoidHom.zero_apply, smul_zero, add_zero] at e2
    rw [e1, e2, hdh, map_sub, map_sub, AddMonoidHom.sub_apply]
    have c1 : C.comp (add_zero 0) (C.comp (zero_add 0) (F.map 0 u')
          (C.comp (zero_add 0) x.glue (G.map 0 α.2.1))) (G.map 0 v') =
        C.comp (add_zero 0) (C.comp (add_zero 0) (F.map 0 u') x.glue)
          (C.comp (add_zero 0) (G.map 0 α.2.1) (G.map 0 v')) := by
      rw [← C.assoc (add_zero 0) (add_zero 0) (add_zero 0) (add_zero 0),
        C.assoc (add_zero 0) (add_zero 0) (add_zero 0) (add_zero 0)]
    have c2 : C.comp (add_zero 0) (C.comp (zero_add 0) (F.map 0 u')
          (C.comp (add_zero 0) (F.map 0 α.1) y.glue)) (G.map 0 v') =
        C.comp (add_zero 0) (C.comp (add_zero 0)
          (C.comp (add_zero 0) (F.map 0 u') (F.map 0 α.1)) y.glue) (G.map 0 v') := by
      rw [← C.assoc (add_zero 0) (add_zero 0) (add_zero 0) (add_zero 0)]
    rw [c1, c2, ← G.map_comp, ← F.map_comp]
    have hv_eq : B.comp (add_zero 0) α.2.1 v' = B.d (-1) 0 (by omega) sv + B.id x.snd := by
      rw [hsv]; abel
    have hu_eq : A.comp (add_zero 0) u' α.1 = A.d (-1) 0 (by omega) tu + A.id y.fst := by
      rw [htu]; abel
    simp only [hv_eq, hu_eq, map_add, G.map_id, F.map_id, G.map_d, F.map_d,
      AddMonoidHom.add_apply, C.comp_id, C.id_comp]
    abel
  have hdt2 : C.d (-1) 0 (by omega) t2 =
      C.comp (add_zero 0) (C.comp (add_zero 0) (F.map 0 u') x.glue) (C.d (-1) 0 (by omega) (G.map (-1) sv)) := by
    have e1 := C.d_comp (n := -1) (n' := 0) (p' := 1) (q' := 0) (by omega : 0 + (-1) = -1) (by omega)
      (zero_add 1) (by omega) (by omega) (by omega)
      (C.comp (add_zero 0) (F.map 0 u') x.glue) (G.map (-1) sv)
    have e2 := C.d_comp (n := 0) (n' := 1) (p' := 1) (q' := 1) (add_zero 0) (zero_add 1)
      (zero_add 1) (zero_add 1) (by omega) (by omega) (F.map 0 u') x.glue
    rw [x.isHoIso.1, hdF, map_zero, map_zero, AddMonoidHom.zero_apply, smul_zero, add_zero] at e2
    rw [e1, e2, map_zero, AddMonoidHom.zero_apply, smul_zero, add_zero]
  have hdt3 : C.d (-1) 0 (by omega) t3 =
      C.comp (add_zero 0) (C.comp (add_zero 0) (C.d (-1) 0 (by omega) (F.map (-1) tu)) y.glue) (G.map 0 v') := by
    have e1 := C.d_comp (n := -1) (n' := 0) (p' := 0) (q' := 1) (by omega : (-1) + 0 = -1) (by omega)
      (by omega) (zero_add 1) (by omega) (by omega)
      (C.comp (by omega : (-1) + 0 = -1) (F.map (-1) tu) y.glue) (G.map 0 v')
    rw [hdG, map_zero, zero_add, Int.negOnePow_zero, one_smul] at e1
    have e2 := C.d_comp (n := -1) (n' := 0) (p' := 0) (q' := 1) (by omega : (-1) + 0 = -1) (by omega)
      (by omega) (zero_add 1) (by omega) (by omega) (F.map (-1) tu) y.glue
    rw [y.isHoIso.1, map_zero, zero_add, Int.negOnePow_zero, one_smul] at e2
    rw [e1, e2]
  let β : H.Hom y x 0 := (u', v', h')
  have hdβ : H.d 0 1 (zero_add 1) β = 0 := by
    refine Prod.ext hdu' (Prod.ext hdv' ?_)
    change - C.d (-1) 0 (by omega) h' +
      (C.comp (zero_add 0) y.glue (G.map 0 v') - C.comp (add_zero 0) (F.map 0 u') x.glue) = 0
    simp only [h', map_sub, map_add, map_neg, hdt1, hdt2, hdt3]
    abel
  let σ : H.Hom x x (-1) := (su, sv, 0)
  let ε : H.Hom x x 0 := H.comp (add_zero 0) α β - H.id x - H.d (-1) 0 (by omega) σ
  have hε1 : ε.1 = 0 := by
    change A.comp (add_zero 0) α.1 u' - A.id x.fst - A.d (-1) 0 (by omega) su = 0
    rw [hsu]; abel
  have hε2 : ε.2.1 = 0 := by
    change B.comp (add_zero 0) α.2.1 v' - B.id x.snd - B.d (-1) 0 (by omega) sv = 0
    rw [hsv]; abel
  have hdε : H.d 0 1 (zero_add 1) ε = 0 := by
    simp only [ε, map_sub, H.d_id, H.d_d]
    have hcomp := H.d_comp (p' := 1) (q' := 1) (add_zero 0) (zero_add 1) (zero_add 1) (zero_add 1) (by omega) (by omega) α β
    rw [hdα, hdβ, map_zero, map_zero, AddMonoidHom.zero_apply, smul_zero, add_zero] at hcomp
    rw [hcomp]
    abel
  have hεsq : H.comp (add_zero 0) ε ε = 0 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change A.comp (add_zero 0) ε.1 ε.1 = 0; rw [hε1, map_zero]
    · change B.comp (add_zero 0) ε.2.1 ε.2.1 = 0; rw [hε2, map_zero]
    · change C.comp (by omega) (F.map 0 ε.1) ε.2.2 +
        (0 : ℤ).negOnePow • C.comp (by omega) ε.2.2 (G.map 0 ε.2.1) = 0
      rw [hε1, hε2, map_zero, map_zero, map_zero, map_zero, AddMonoidHom.zero_apply,
        smul_zero, add_zero]
  let βR : H.Hom y x 0 := H.comp (add_zero 0) β (H.id x - ε)
  have hdβR : H.d 0 1 (zero_add 1) βR = 0 := by
    have hcomp := H.d_comp (p' := 1) (q' := 1) (add_zero 0) (zero_add 1) (zero_add 1) (zero_add 1) (by omega) (by omega)
      β (H.id x - ε)
    rw [hdβ, map_sub (H.d 0 1 _), H.d_id, hdε, sub_self, map_zero, map_zero, AddMonoidHom.zero_apply,
      smul_zero, add_zero] at hcomp
    exact hcomp
  let σ' : H.Hom x x (-1) := H.comp (by omega : (-1) + 0 = -1) σ (H.id x - ε)
  have hR : H.d (-1) 0 (by omega) σ' = H.comp (add_zero 0) α βR - H.id x := by
    have h1 := H.d_comp (n := -1) (n' := 0) (p' := 0) (q' := 1) (by omega : (-1) + 0 = -1) (by omega)
      (by omega) (zero_add 1) (by omega) (by omega) σ (H.id x - ε)
    rw [map_sub (H.d 0 1 _), H.d_id, hdε, sub_self, map_zero, zero_add, Int.negOnePow_zero, one_smul] at h1
    rw [h1]
    have hαβ : H.comp (add_zero 0) α β = H.id x + ε + H.d (-1) 0 (by omega) σ := by
      simp only [ε]; abel
    have h2 : H.comp (add_zero 0) α βR =
        H.comp (add_zero 0) (H.comp (add_zero 0) α β) (H.id x - ε) :=
      (H.assoc (add_zero 0) (add_zero 0) (add_zero 0) (add_zero 0) α β (H.id x - ε)).symm
    simp only [h2, hαβ, map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
      H.id_comp, H.comp_id, hεsq]
    abel
  let τ : H.Hom y y (-1) := (tu, tv, 0)
  let δ : H.Hom y y 0 := H.comp (add_zero 0) β α - H.id y - H.d (-1) 0 (by omega) τ
  have hδ1 : δ.1 = 0 := by
    change A.comp (add_zero 0) u' α.1 - A.id y.fst - A.d (-1) 0 (by omega) tu = 0
    rw [htu]; abel
  have hδ2 : δ.2.1 = 0 := by
    change B.comp (add_zero 0) v' α.2.1 - B.id y.snd - B.d (-1) 0 (by omega) tv = 0
    rw [htv]; abel
  have hdδ : H.d 0 1 (zero_add 1) δ = 0 := by
    simp only [δ, map_sub, H.d_id, H.d_d]
    have hcomp := H.d_comp (p' := 1) (q' := 1) (add_zero 0) (zero_add 1) (zero_add 1) (zero_add 1) (by omega) (by omega) β α
    rw [hdα, hdβ, map_zero, map_zero, AddMonoidHom.zero_apply, smul_zero, add_zero] at hcomp
    rw [hcomp]
    abel
  have hδsq : H.comp (add_zero 0) δ δ = 0 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change A.comp (add_zero 0) δ.1 δ.1 = 0; rw [hδ1, map_zero]
    · change B.comp (add_zero 0) δ.2.1 δ.2.1 = 0; rw [hδ2, map_zero]
    · change C.comp (by omega) (F.map 0 δ.1) δ.2.2 +
        (0 : ℤ).negOnePow • C.comp (by omega) δ.2.2 (G.map 0 δ.2.1) = 0
      rw [hδ1, hδ2, map_zero, map_zero, map_zero, map_zero, AddMonoidHom.zero_apply,
        smul_zero, add_zero]
  let βL : H.Hom y x 0 := H.comp (add_zero 0) (H.id y - δ) β
  have hdβL : H.d 0 1 (zero_add 1) βL = 0 := by
    have hcomp := H.d_comp (p' := 1) (q' := 1) (add_zero 0) (zero_add 1) (zero_add 1) (zero_add 1) (by omega) (by omega)
      (H.id y - δ) β
    have h0 : H.d 0 1 (zero_add 1) (H.id y - δ) = 0 := by
      rw [map_sub, H.d_id, hdδ, sub_self]
    rw [hdβ, h0, map_zero, map_zero, AddMonoidHom.zero_apply, smul_zero, add_zero] at hcomp
    exact hcomp
  let τ' : H.Hom y y (-1) := H.comp (by omega : 0 + (-1) = -1) (H.id y - δ) τ
  have hL : H.d (-1) 0 (by omega) τ' = H.comp (add_zero 0) βL α - H.id y := by
    have h1 := H.d_comp (n := -1) (n' := 0) (p' := 1) (q' := 0) (by omega : 0 + (-1) = -1) (by omega)
      (zero_add 1) (by omega) (by omega) (by omega) (H.id y - δ) τ
    rw [map_sub (H.d 0 1 _), H.d_id, hdδ, sub_self, map_zero, AddMonoidHom.zero_apply, smul_zero, add_zero] at h1
    rw [h1]
    have hβα : H.comp (add_zero 0) β α = H.id y + δ + H.d (-1) 0 (by omega) τ := by
      simp only [δ]; abel
    have h2 : H.comp (add_zero 0) βL α =
        H.comp (add_zero 0) (H.id y - δ) (H.comp (add_zero 0) β α) :=
      H.assoc (add_zero 0) (add_zero 0) (add_zero 0) (add_zero 0) (H.id y - δ) β α
    simp only [h2, hβα, map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
      H.comp_id, H.id_comp, hδsq]
    abel
  let ρ : H.Hom y x (-1) :=
    H.comp (by omega : (-1) + 0 = -1) τ' βR - H.comp (by omega : 0 + (-1) = -1) βL σ'
  have hdρ : H.d (-1) 0 (by omega) ρ = βL - βR := by
    have e1 := H.d_comp (n := -1) (n' := 0) (p' := 0) (q' := 1) (by omega : (-1) + 0 = -1) (by omega)
      (by omega) (zero_add 1) (by omega) (by omega) τ' βR
    rw [hdβR, map_zero, zero_add, Int.negOnePow_zero, one_smul, hL] at e1
    have e2 := H.d_comp (n := -1) (n' := 0) (p' := 1) (q' := 0) (by omega : 0 + (-1) = -1) (by omega)
      (zero_add 1) (by omega) (by omega) (by omega) βL σ'
    rw [hdβL, map_zero, AddMonoidHom.zero_apply, smul_zero, add_zero, hR] at e2
    rw [map_sub, e1, e2, map_sub, AddMonoidHom.sub_apply, map_sub, H.id_comp, H.comp_id,
      H.assoc (add_zero 0) (add_zero 0) (add_zero 0) (add_zero 0) βL α βR]
    abel
  refine ⟨hdα, βR, hdβR, ⟨σ', hR⟩,
    ⟨τ' - H.comp (by omega : (-1) + 0 = -1) ρ α, ?_⟩⟩
  have e3 := H.d_comp (n := -1) (n' := 0) (p' := 0) (q' := 1) (by omega : (-1) + 0 = -1) (by omega)
    (by omega) (zero_add 1) (by omega) (by omega) ρ α
  rw [hdα, map_zero, zero_add, Int.negOnePow_zero, one_smul, hdρ] at e3
  rw [map_sub, hL, e3, map_sub, AddMonoidHom.sub_apply]
  abel

end HoPullbackIso

/-! Part 6: Explicit homotopy fiber complex `hofibComplex` -/

section Hofib

variable {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜]

/-- Explicit homotopy fiber of `α - β : A ⊞ B ⟶ C`:
degree `n` is `(A.X n ⊞ B.X n) ⊞ C.X (n - 1)` with `d(a, b, c) = (d a, d b, -d c + α a - β b)`. -/
noncomputable abbrev hofibComplex {A B C : CochainComplex 𝒜 ℤ} (α : A ⟶ C) (β : B ⟶ C) :
    CochainComplex 𝒜 ℤ where
  X n := (A.X n ⊞ B.X n) ⊞ C.X (n - 1)
  d i j :=
    if h : i + 1 = j then
      biprod.desc
        (biprod.desc
          (A.d i j ≫ biprod.inl ≫ biprod.inl +
            α.f i ≫ eqToHom (by congr 1; omega : C.X i = C.X (j - 1)) ≫ biprod.inr)
          (B.d i j ≫ biprod.inr ≫ biprod.inl -
            β.f i ≫ eqToHom (by congr 1; omega : C.X i = C.X (j - 1)) ≫ biprod.inr))
        (- C.d (i - 1) (j - 1) ≫ biprod.inr)
    else 0
  shape i j hij := dif_neg hij
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.up_Rel] at hij hjk
    rw [dif_pos hij, dif_pos hjk]
    have hα := α.comm i j
    have hβ := β.comm i j
    apply biprod.hom_ext'
    · apply biprod.hom_ext'
      · simp only [biprod.inl_desc_assoc, Preadditive.add_comp, Preadditive.comp_add,
          Category.assoc, biprod.inl_desc, biprod.inr_desc, Preadditive.comp_neg,
          Preadditive.neg_comp, HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero,
          zero_add, add_zero, sub_eq_add_neg]
        have h1 : A.d i j ≫ α.f j ≫ eqToHom (by congr 1; omega : C.X j = C.X (k - 1)) =
            α.f i ≫ eqToHom (by congr 1; omega : C.X i = C.X (j - 1)) ≫ C.d (j - 1) (k - 1) := by
          have : eqToHom (by congr 1; omega : C.X i = C.X (j - 1)) ≫ C.d (j - 1) (k - 1) =
              C.d i j ≫ eqToHom (by congr 1; omega : C.X j = C.X (k - 1)) := by
            subst hij; subst hjk; simp
          rw [this, ← reassoc_of% hα]
        rw [reassoc_of% h1]
        abel
      · simp only [biprod.inr_desc_assoc, biprod.inl_desc_assoc, Preadditive.sub_comp,
          Preadditive.comp_sub, Category.assoc, biprod.inl_desc, biprod.inr_desc,
          Preadditive.comp_neg, Preadditive.neg_comp, HomologicalComplex.d_comp_d_assoc,
          zero_comp, comp_zero, zero_sub, sub_zero, neg_neg]
        have h1 : B.d i j ≫ β.f j ≫ eqToHom (by congr 1; omega : C.X j = C.X (k - 1)) =
            β.f i ≫ eqToHom (by congr 1; omega : C.X i = C.X (j - 1)) ≫ C.d (j - 1) (k - 1) := by
          have : eqToHom (by congr 1; omega : C.X i = C.X (j - 1)) ≫ C.d (j - 1) (k - 1) =
              C.d i j ≫ eqToHom (by congr 1; omega : C.X j = C.X (k - 1)) := by
            subst hij; subst hjk; simp
          rw [this, ← reassoc_of% hβ]
        rw [reassoc_of% h1]
        abel
    · simp only [biprod.inr_desc_assoc, Preadditive.neg_comp, Category.assoc, biprod.inr_desc,
        Preadditive.comp_neg, neg_neg, HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]

/-- First projection `hofibComplex α β ⟶ A`. -/
noncomputable def hofibFst {A B C : CochainComplex 𝒜 ℤ} (α : A ⟶ C) (β : B ⟶ C) :
    hofibComplex α β ⟶ A where
  f n := biprod.fst ≫ biprod.fst
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    simp only [hofibComplex, dif_pos hij]
    apply biprod.hom_ext'
    · apply biprod.hom_ext' <;> simp
    · simp

/-- Second projection `hofibComplex α β ⟶ B`. -/
noncomputable def hofibSnd {A B C : CochainComplex 𝒜 ℤ} (α : A ⟶ C) (β : B ⟶ C) :
    hofibComplex α β ⟶ B where
  f n := biprod.fst ≫ biprod.snd
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    simp only [hofibComplex, dif_pos hij]
    apply biprod.hom_ext'
    · apply biprod.hom_ext' <;> simp
    · simp

/-- Degree `-1` cochain `hofibComplex α β ⟶ C` given by projection onto `C`. -/
noncomputable def hofibThird {A B C : CochainComplex 𝒜 ℤ} (α : A ⟶ C) (β : B ⟶ C) :
    Cochain (hofibComplex α β) C (-1) :=
  Cochain.mk fun p q hpq =>
    (biprod.snd : (A.X p ⊞ B.X p) ⊞ C.X (p - 1) ⟶ C.X (p - 1)) ≫
      eqToHom (congrArg C.X (by omega : p - 1 = q))

lemma δ_hofibThird {A B C : CochainComplex 𝒜 ℤ} (α : A ⟶ C) (β : B ⟶ C) :
    δ (-1) 0 (hofibThird α β) =
      Cochain.ofHom (hofibFst α β ≫ α) - Cochain.ofHom (hofibSnd α β ≫ β) := by
  apply Cochain.ext
  intro p q hpq
  have hqp : p = q := by omega
  subst hqp
  rw [δ_v (-1) 0 (by omega) (hofibThird α β) p p (add_zero p) (p - 1) (p + 1) (by omega) (by omega),
    Int.negOnePow_zero, one_smul]
  simp only [Cochain.sub_v, Cochain.ofHom_v, HomologicalComplex.comp_f, hofibThird, Cochain.mk_v,
    hofibFst, hofibSnd, hofibComplex, ComplexShape.up_Rel, dif_pos (sub_add_cancel p 1),
    dite_true, dif_pos rfl]
  apply biprod.hom_ext'
  · apply biprod.hom_ext' <;> simp [add_sub_cancel_right, eqToHom_refl]
  · simp [add_sub_cancel_right, eqToHom_refl]

lemma hofib_injective_terms {A B C : CochainComplex 𝒜 ℤ} (α : A ⟶ C) (β : B ⟶ C)
    (hA : ∀ n, Injective (A.X n)) (hB : ∀ n, Injective (B.X n)) (hC : ∀ n, Injective (C.X n)) :
    ∀ n, Injective ((hofibComplex α β).X n) := by
  intro n
  haveI := hA n
  haveI := hB n
  haveI := hC (n - 1)
  change Injective ((A.X n ⊞ B.X n) ⊞ C.X (n - 1))
  infer_instance

/-- Direct homotopy proof that `hofibComplex α β` is K-injective whenever `A, B, C` are. -/
lemma hofib_isKInjective {A B C : CochainComplex 𝒜 ℤ} (α : A ⟶ C) (β : B ⟶ C)
    [A.IsKInjective] [B.IsKInjective] [C.IsKInjective] :
    (hofibComplex α β).IsKInjective := by
  constructor
  intro Z f hZ
  obtain ⟨hA⟩ := CochainComplex.IsKInjective.nonempty_homotopy_zero (f ≫ hofibFst α β) hZ
  obtain ⟨hB⟩ := CochainComplex.IsKInjective.nonempty_homotopy_zero (f ≫ hofibSnd α β) hZ
  let s1 : Cochain Z (hofibComplex α β) (-1) :=
    Cochain.mk fun p q hpq =>
      (hA.hom p q ≫ biprod.inl + hB.hom p q ≫ biprod.inr) ≫ biprod.inl
  let f' : Cochain Z (hofibComplex α β) 0 := Cochain.ofHom f - δ (-1) 0 s1
  have hf'1 : ∀ p, f'.v p p (add_zero p) ≫ biprod.fst ≫ biprod.fst = 0 := by
    intro p
    simp only [f', Cochain.sub_v, Cochain.ofHom_v, Preadditive.sub_comp]
    rw [δ_v (-1) 0 (by omega) s1 p p (add_zero p) (p - 1) (p + 1) (by omega) (by omega),
      Int.negOnePow_zero, one_smul]
    have hc := hA.comm p
    simp only [HomologicalComplex.comp_f, hofibFst, HomologicalComplex.zero_f_apply, add_zero,
      dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p from sub_add_cancel p 1)] at hc
    simp only [s1, Cochain.mk_v, hofibComplex, ComplexShape.up_Rel, dif_pos (sub_add_cancel p 1),
      dite_true, dif_pos rfl, Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp,
      Preadditive.comp_sub, Category.assoc, Category.comp_id, biprod.inl_desc, biprod.inr_desc,
      biprod.inl_fst, biprod.inr_fst, biprod.inl_fst_assoc, biprod.inr_fst_assoc, comp_zero,
      zero_comp, add_zero, zero_add, sub_zero]
    rw [hc]
    abel
  have hf'2 : ∀ p, f'.v p p (add_zero p) ≫ biprod.fst ≫ biprod.snd = 0 := by
    intro p
    simp only [f', Cochain.sub_v, Cochain.ofHom_v, Preadditive.sub_comp]
    rw [δ_v (-1) 0 (by omega) s1 p p (add_zero p) (p - 1) (p + 1) (by omega) (by omega),
      Int.negOnePow_zero, one_smul]
    have hc := hB.comm p
    simp only [HomologicalComplex.comp_f, hofibSnd, HomologicalComplex.zero_f_apply, add_zero,
      dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p from sub_add_cancel p 1)] at hc
    simp only [s1, Cochain.mk_v, hofibComplex, ComplexShape.up_Rel, dif_pos (sub_add_cancel p 1),
      dite_true, dif_pos rfl, Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp,
      Preadditive.comp_sub, Category.assoc, Category.comp_id, biprod.inl_desc, biprod.inr_desc,
      biprod.inl_snd, biprod.inr_snd, biprod.inl_fst_assoc, biprod.inr_fst_assoc, comp_zero,
      zero_comp, add_zero, zero_add, sub_zero]
    rw [hc]
    abel
  have hf'fst : ∀ p, f'.v p p (add_zero p) ≫ biprod.fst = 0 := fun p => by
    apply biprod.hom_ext
    · simp only [Category.assoc, hf'1 p, zero_comp]
    · simp only [Category.assoc, hf'2 p, zero_comp]
  have hdf' : δ 0 1 f' = 0 := by
    simp only [f', δ_sub, δ_ofHom, δ_δ, sub_self]
  let g : Cochain Z C (-1) :=
    Cochain.mk fun p q hpq => f'.v p p (add_zero p) ≫ biprod.snd ≫ eqToHom (congrArg C.X (by omega : p - 1 = q))
  have hdg : δ (-1) 0 g = 0 := by
    apply Cochain.ext; intro p q hpq
    have hqp : p = q := by omega
    subst hqp
    rw [δ_v (-1) 0 (by omega) g p p (add_zero p) (p - 1) (p + 1) (by omega) (by omega),
      Int.negOnePow_zero, one_smul]
    have h0 := congrArg (fun c : Cochain Z (hofibComplex α β) 1 => c.v p (p + 1) rfl) hdf'
    rw [δ_v 0 1 rfl f' p (p + 1) rfl p (p + 1) (by omega) (by omega),
      Int.negOnePow_one, Units.neg_smul, one_smul] at h0
    have h0' := congrArg (· ≫ biprod.snd) h0
    have hstep : f'.v p p (add_zero p) ≫ (hofibComplex α β).d p (p + 1) ≫ biprod.snd =
        - (f'.v p p (add_zero p) ≫ biprod.snd ≫ C.d (p - 1) (p + 1 - 1)) := by
      have hdecomp : f'.v p p (add_zero p) =
          (f'.v p p (add_zero p) ≫ biprod.fst) ≫ biprod.inl +
          (f'.v p p (add_zero p) ≫ biprod.snd) ≫ biprod.inr := by
        simp only [Category.assoc, ← Preadditive.comp_add, biprod.total, Category.comp_id]
      rw [hdecomp, hf'fst p, zero_comp, zero_add]
      simp [hofibComplex, ComplexShape.up_Rel, dite_true, dif_pos rfl]
    simp only [Cochain.zero_v, zero_comp, Preadditive.add_comp, Category.assoc,
      Preadditive.neg_comp, dite_true] at h0'
    simp only [hofibComplex, ComplexShape.up_Rel, dite_true, dif_pos rfl] at hstep
    rw [hstep] at h0'
    simp only [g, Cochain.mk_v, Cochain.zero_v, Category.assoc]
    have h0'' := congrArg (· ≫ eqToHom (congrArg C.X (add_sub_cancel_right p 1))) h0'
    simp only [zero_comp, Preadditive.add_comp, Preadditive.neg_comp, Category.assoc] at h0''
    have h0''' : - (f'.v p p (add_zero p) ≫ biprod.snd ≫ C.d (p - 1) p) -
        Z.d p (p + 1) ≫ f'.v (p + 1) (p + 1) (add_zero (p + 1)) ≫ biprod.snd ≫
          eqToHom (congrArg C.X (add_sub_cancel_right p 1)) = 0 := by
      have hC : C.d (p - 1) (p + 1 - 1) ≫ eqToHom (congrArg C.X (add_sub_cancel_right p 1)) = C.d (p - 1) p := by
        have hgen : ∀ (k : ℤ) (hk : p = k), C.d (p - 1) k ≫ eqToHom (congrArg C.X hk.symm) = C.d (p - 1) p := by
          rintro _ rfl; simp
        exact hgen (p + 1 - 1) (add_sub_cancel_right p 1).symm
      rw [hC] at h0''
      simpa [sub_eq_add_neg] using h0''
    rw [← neg_eq_zero, neg_add, eqToHom_refl, Category.id_comp]
    rw [sub_eq_add_neg] at h0'''
    exact h0'''
  obtain ⟨sC, hsC⟩ := CochainComplex.IsKInjective.eq_δ_of_cocycle
    (Cocycle.mk g 0 (by omega) hdg) hZ (-2) (by omega)
  let s2 : Cochain Z (hofibComplex α β) (-1) :=
    Cochain.mk fun p q hpq =>
      - sC.v p (q - 1) (by omega) ≫ biprod.inr
  have hf'eq : f' = δ (-1) 0 s2 := by
    apply Cochain.ext; intro p q hpq
    have hqp : p = q := by omega
    subst hqp
    apply biprod.hom_ext
    · erw [hf'fst p]
      rw [δ_v (-1) 0 (by omega) s2 p p (add_zero p) (p - 1) (p + 1) (by omega) (by omega),
        Int.negOnePow_zero, one_smul]
      simp [s2, hofibComplex, ComplexShape.up_Rel, dif_pos (sub_add_cancel p 1), dite_true, dif_pos rfl]
    · rw [δ_v (-1) 0 (by omega) s2 p p (add_zero p) (p - 1) (p + 1) (by omega) (by omega),
        Int.negOnePow_zero, one_smul]
      have hsc := congrArg (fun c : Cochain Z C (-1) => c.v p (p - 1) (by omega)) hsC
      rw [δ_v (-2) (-1) (by omega) sC p (p - 1) (by omega) (p - 1 - 1) (p + 1) (by omega) (by omega),
        Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul] at hsc
      simp only [Cocycle.mk_coe, g, Cochain.mk_v, eqToHom_refl, Category.comp_id] at hsc
      simp only [s2, Cochain.mk_v, hofibComplex, ComplexShape.up_Rel, dif_pos (sub_add_cancel p 1),
        dite_true, dif_pos rfl, Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
        biprod.inr_desc, biprod.inr_snd, Preadditive.comp_neg, neg_neg, Category.comp_id]
      erw [← hsc]
  have htot : Cochain.ofHom f = δ (-1) 0 (s1 + s2) := by
    rw [δ_add, ← hf'eq]
    simp [f']
  exact ⟨(Cochain.equivHomotopy f 0).symm ⟨s1 + s2, by simpa using htot⟩⟩

/-- When `β : B ⟶ C` is an isomorphism, `hofibFst α β : hofibComplex α β ⟶ A` is a homotopy equivalence. -/
lemma hofibFst_isHoIso_of_isIso {A B C : CochainComplex 𝒜 ℤ} (α : A ⟶ C) (β : B ⟶ C) [IsIso β] :
    ∃ (s : A ⟶ hofibComplex α β) (H : Cochain (hofibComplex α β) (hofibComplex α β) (-1)),
      s ≫ hofibFst α β = 𝟙 A ∧
      δ (-1) 0 H = Cochain.ofHom (hofibFst α β ≫ s) - Cochain.ofHom (𝟙 (hofibComplex α β)) := by
  let s : A ⟶ hofibComplex α β :=
    { f := fun n => (biprod.inl + α.f n ≫ (inv β).f n ≫ biprod.inr) ≫ biprod.inl
      comm' := fun i j hij => by
        simp only [ComplexShape.up_Rel] at hij
        simp only [hofibComplex, dif_pos hij, Preadditive.add_comp, Preadditive.comp_add,
          Category.assoc, biprod.inl_desc, biprod.inr_desc, Preadditive.comp_sub,
          Preadditive.sub_comp]
        have hα := α.comm i j
        have hβinv := (inv β).comm i j
        have hcomp1 : α.f i ≫ (inv β).f i ≫ B.d i j = A.d i j ≫ α.f j ≫ (inv β).f j := by
          rw [hβinv, ← reassoc_of% hα]
        have hcomp2 : (inv β).f i ≫ β.f i = 𝟙 (C.X i) := by
          have := congrArg (fun φ : C ⟶ C => φ.f i) (IsIso.inv_hom_id β)
          simpa using this
        rw [reassoc_of% hcomp1, reassoc_of% hcomp2]
        abel }
  have hs_fst : s ≫ hofibFst α β = 𝟙 A := by
    ext n
    simp [s, hofibFst]
  let H : Cochain (hofibComplex α β) (hofibComplex α β) (-1) :=
    Cochain.mk fun p q hpq =>
      biprod.snd ≫ eqToHom (congrArg C.X (by omega : p - 1 = q)) ≫
        (inv β).f q ≫ biprod.inr ≫ biprod.inl
  refine ⟨s, H, hs_fst, ?_⟩
  apply Cochain.ext; intro p q hpq
  have hqp : p = q := by omega
  subst hqp
  rw [δ_v (-1) 0 (by omega) H p p (add_zero p) (p - 1) (p + 1) (by omega) (by omega),
    Int.negOnePow_zero, one_smul]
  simp only [Cochain.sub_v, Cochain.ofHom_v, HomologicalComplex.comp_f, HomologicalComplex.id_f,
    hofibFst, s, H, Cochain.mk_v, hofibComplex, ComplexShape.up_Rel, dif_pos (sub_add_cancel p 1),
    dite_true, dif_pos rfl]
  have hβinv := (inv β).comm (p - 1) p
  have hcomp1 : (inv β).f (p - 1) ≫ β.f (p - 1) = 𝟙 (C.X (p - 1)) := by
    have := congrArg (fun φ : C ⟶ C => φ.f (p - 1)) (IsIso.inv_hom_id β)
    simpa using this
  have hcomp2 : β.f p ≫ (inv β).f p = 𝟙 (B.X p) := by
    have := congrArg (fun φ : B ⟶ B => φ.f p) (IsIso.hom_inv_id β)
    simpa using this
  apply biprod.hom_ext'
  · apply biprod.hom_ext'
    · simp only [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.add_comp,
        Preadditive.sub_comp, Category.assoc, biprod.inl_desc, biprod.inl_desc_assoc,
        biprod.inr_desc, biprod.inr_desc_assoc, biprod.inl_fst, biprod.inl_fst_assoc,
        biprod.inl_snd, biprod.inl_snd_assoc, biprod.inr_fst, biprod.inr_snd,
        biprod.inr_snd_assoc, comp_zero, zero_comp, add_zero, zero_add, sub_zero,
        Category.id_comp, Category.comp_id, add_sub_cancel_right, eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl]
      abel
    · simp only [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.add_comp,
        Preadditive.sub_comp, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
        biprod.inl_desc, biprod.inl_desc_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
        biprod.inl_fst, biprod.inl_fst_assoc, biprod.inr_fst, biprod.inr_fst_assoc,
        biprod.inl_snd, biprod.inl_snd_assoc, biprod.inr_snd, biprod.inr_snd_assoc,
        comp_zero, zero_comp, add_zero, zero_add, sub_zero, Category.id_comp, Category.comp_id,
        add_sub_cancel_right, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl]
      rw [reassoc_of% hcomp2]
  · simp only [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.add_comp,
      Preadditive.sub_comp, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
      biprod.inl_desc, biprod.inl_desc_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
      biprod.inr_fst, biprod.inr_fst_assoc, biprod.inr_snd, biprod.inr_snd_assoc,
      biprod.inl_snd, biprod.inl_snd_assoc, comp_zero, zero_comp, add_zero, zero_add,
      Category.id_comp, Category.comp_id, eqToHom_trans, eqToHom_refl]
    have h1 : C.d (p - 1) (p + 1 - 1) ≫ eqToHom (congrArg C.X (add_sub_cancel_right p 1)) ≫ (inv β).f p =
        (inv β).f (p - 1) ≫ B.d (p - 1) p := by
      have hgen : ∀ (k : ℤ) (hk : p = k),
          C.d (p - 1) k ≫ eqToHom (congrArg C.X hk.symm) ≫ (inv β).f p =
          (inv β).f (p - 1) ≫ B.d (p - 1) p := by
        rintro _ rfl; simp [hβinv.symm]
      exact hgen (p + 1 - 1) (add_sub_cancel_right p 1).symm
    rw [reassoc_of% h1, reassoc_of% hcomp1]
    abel

/-- When `α : A ⟶ C` is a homotopy equivalence, `hofibSnd α β : hofibComplex α β ⟶ B` is a homotopy equivalence. -/
lemma hofibSnd_isHoIso_of_isHoIso {A B C : CochainComplex 𝒜 ℤ} (α : A ⟶ C) (β : B ⟶ C)
    (α' : C ⟶ A) (r : Cochain C C (-1)) (t : Cochain A A (-1))
    (hr : δ (-1) 0 r = Cochain.ofHom (α' ≫ α) - Cochain.ofHom (𝟙 C))
    (ht : δ (-1) 0 t = Cochain.ofHom (α ≫ α') - Cochain.ofHom (𝟙 A)) :
    ∃ (s : B ⟶ hofibComplex α β) (H' : Cochain (hofibComplex α β) (hofibComplex α β) (-1)),
      s ≫ hofibSnd α β = 𝟙 B ∧
      δ (-1) 0 H' = Cochain.ofHom (hofibSnd α β ≫ s) - Cochain.ofHom (𝟙 (hofibComplex α β)) := by
  let s : B ⟶ hofibComplex α β :=
    { f := fun n =>
        (β.f n ≫ α'.f n ≫ biprod.inl + biprod.inr) ≫ biprod.inl +
        β.f n ≫ r.v n (n - 1) (by omega) ≫ biprod.inr
      comm' := fun i j hij => by
        simp only [ComplexShape.up_Rel] at hij
        subst hij
        have hβ := β.comm i (i + 1)
        have hα' := α'.comm i (i + 1)
        have hrc := congrArg (fun c : Cochain C C 0 => c.v i i (add_zero i)) hr
        rw [δ_v (-1) 0 (by omega) r i i (add_zero i) (i - 1) (i + 1) (by omega) (by omega)] at hrc
        simp only [Cochain.sub_v, Cochain.ofHom_v, HomologicalComplex.comp_f,
          HomologicalComplex.id_f, Int.negOnePow_zero, one_smul] at hrc
        simp only [hofibComplex, ComplexShape.up_Rel, dite_true, dif_pos rfl, Preadditive.add_comp,
          Preadditive.comp_add, Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.comp_neg,
          Preadditive.neg_comp, Category.assoc, biprod.inl_desc, biprod.inr_desc,
          biprod.inl_desc_assoc, biprod.inr_desc_assoc]
        have h1 : β.f i ≫ α'.f i ≫ A.d i (i + 1) = B.d i (i + 1) ≫ β.f (i + 1) ≫ α'.f (i + 1) := by
          rw [hα', ← reassoc_of% hβ]
        have h2 : β.f i ≫ (α'.f i ≫ α.f i - 𝟙 (C.X i)) =
            β.f i ≫ (r.v i (i - 1) (by omega) ≫ C.d (i - 1) i +
              C.d i (i + 1) ≫ r.v (i + 1) i (by omega)) := congrArg (β.f i ≫ ·) hrc.symm
        simp only [Preadditive.comp_sub, Preadditive.comp_add, Category.comp_id,
          Category.assoc, reassoc_of% hβ] at h2
        rw [reassoc_of% h1]
        have h4 : β.f i ≫ α'.f i ≫ α.f i ≫ eqToHom (congrArg C.X (add_sub_cancel_right i 1).symm) -
            β.f i ≫ eqToHom (congrArg C.X (add_sub_cancel_right i 1).symm) -
            β.f i ≫ r.v i (i - 1) (by omega) ≫ C.d (i - 1) (i + 1 - 1) =
            B.d i (i + 1) ≫ β.f (i + 1) ≫ r.v (i + 1) (i + 1 - 1) (by omega) := by
          have hgen : ∀ k (hk : i = k),
              β.f i ≫ α'.f i ≫ α.f i ≫ eqToHom (congrArg C.X hk) -
              β.f i ≫ eqToHom (congrArg C.X hk) -
              β.f i ≫ r.v i (i - 1) (by omega) ≫ C.d (i - 1) k =
              B.d i (i + 1) ≫ β.f (i + 1) ≫ r.v (i + 1) k (by omega) := by
            rintro _ rfl
            simp only [eqToHom_refl, Category.comp_id]
            rw [← sub_eq_zero]
            have := sub_eq_zero.2 h2
            abel_nf at this ⊢
            exact this
          exact hgen (i + 1 - 1) (add_sub_cancel_right i 1).symm
        have h4' := congrArg (· ≫ (biprod.inr : C.X (i + 1 - 1) ⟶ (A.X (i + 1) ⊞ B.X (i + 1)) ⊞ C.X (i + 1 - 1))) h4
        simp only [Preadditive.sub_comp, Category.assoc] at h4'
        rw [← sub_eq_zero]
        have h4'' := sub_eq_zero.2 h4'
        abel_nf at h4'' ⊢
        exact h4'' }
  have hs_snd : s ≫ hofibSnd α β = 𝟙 B := by
    ext n
    simp [s, hofibSnd]
  let K := hofibComplex α β
  let f : K ⟶ K := hofibSnd α β ≫ s
  have hf_idem : f ≫ f = f := by
    dsimp [f]
    rw [Category.assoc, reassoc_of% hs_snd]
  let H : Cochain K K (-1) :=
    Cochain.mk fun p q hpq =>
      biprod.fst ≫ biprod.fst ≫ (- t.v p q hpq) ≫ biprod.inl ≫ biprod.inl +
      biprod.snd ≫ eqToHom (congrArg C.X (by omega : p - 1 = q)) ≫ α'.f q ≫ biprod.inl ≫ biprod.inl +
      biprod.snd ≫ eqToHom (congrArg C.X (by omega : p - 1 = q)) ≫ r.v q (q - 1) (by omega) ≫ biprod.inr
  let ω : ∀ n, A.X n ⟶ C.X (n - 1) := fun n =>
    α.f n ≫ r.v n (n - 1) (by omega) - t.v n (n - 1) (by omega) ≫ α.f (n - 1)
  let e : K ⟶ K :=
    { f := fun n => biprod.fst ≫ biprod.fst ≫ (- ω n) ≫ biprod.inr
      comm' := fun i j hij => by
        simp only [ComplexShape.up_Rel] at hij
        subst hij
        have hα := α.comm i (i + 1)
        have hα' := α.comm (i - 1) i
        have hrc := congrArg (fun c : Cochain C C 0 => c.v i i (add_zero i)) hr
        rw [δ_v (-1) 0 (by omega) r i i (add_zero i) (i - 1) (i + 1) (by omega) (by omega)] at hrc
        simp only [Cochain.sub_v, Cochain.ofHom_v, HomologicalComplex.comp_f,
          HomologicalComplex.id_f, Int.negOnePow_zero, one_smul] at hrc
        have htc := congrArg (fun c : Cochain A A 0 => c.v i i (add_zero i)) ht
        rw [δ_v (-1) 0 (by omega) t i i (add_zero i) (i - 1) (i + 1) (by omega) (by omega)] at htc
        simp only [Cochain.sub_v, Cochain.ofHom_v, HomologicalComplex.comp_f,
          HomologicalComplex.id_f, Int.negOnePow_zero, one_smul] at htc
        have hω : ω i ≫ C.d (i - 1) (i + 1 - 1) + A.d i (i + 1) ≫ ω (i + 1) = 0 := by
          have hgen : ∀ k (hk : i = k),
              ω i ≫ C.d (i - 1) k + A.d i (i + 1) ≫
                (α.f (i + 1) ≫ r.v (i + 1) k (by omega) - t.v (i + 1) k (by omega) ≫ α.f k) = 0 := by
            rintro _ rfl
            have h1 : α.f i ≫ (r.v i (i - 1) (by omega) ≫ C.d (i - 1) i +
                C.d i (i + 1) ≫ r.v (i + 1) i (by omega)) =
                α.f i ≫ (α'.f i ≫ α.f i - 𝟙 (C.X i)) := congrArg (α.f i ≫ ·) hrc
            have h2 : (t.v i (i - 1) (by omega) ≫ A.d (i - 1) i +
                A.d i (i + 1) ≫ t.v (i + 1) i (by omega)) ≫ α.f i =
                (α.f i ≫ α'.f i - 𝟙 (A.X i)) ≫ α.f i := congrArg (· ≫ α.f i) htc
            simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_sub,
              Preadditive.sub_comp, Category.comp_id, Category.id_comp, Category.assoc] at h1 h2
            rw [reassoc_of% hα] at h1
            rw [← hα'] at h2
            have h3 : α.f i ≫ r.v i (i - 1) (by omega) ≫ C.d (i - 1) i +
                A.d i (i + 1) ≫ α.f (i + 1) ≫ r.v (i + 1) i (by omega) =
                t.v i (i - 1) (by omega) ≫ α.f (i - 1) ≫ C.d (i - 1) i +
                A.d i (i + 1) ≫ t.v (i + 1) i (by omega) ≫ α.f i := by
              rw [h1, h2]
            dsimp only [ω]
            simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc]
            have h3' := sub_eq_zero.2 h3
            abel_nf at h3' ⊢
            exact h3'
          exact hgen (i + 1 - 1) (add_sub_cancel_right i 1).symm
        simp only [K, hofibComplex, ComplexShape.up_Rel, dite_true, dif_pos rfl]
        apply biprod.hom_ext'
        · apply biprod.hom_ext'
          · simp only [Category.assoc, biprod.inl_fst_assoc, biprod.inr_fst_assoc, biprod.inl_desc,
              biprod.inl_desc_assoc, biprod.inr_desc, Preadditive.neg_comp, Preadditive.comp_neg,
              Preadditive.add_comp, comp_zero, zero_comp, add_zero, neg_neg]
            have hω' := congrArg (· ≫ (biprod.inr : C.X (i + 1 - 1) ⟶ (A.X (i + 1) ⊞ B.X (i + 1)) ⊞ C.X (i + 1 - 1))) hω
            simp only [Preadditive.add_comp, Category.assoc, zero_comp] at hω'
            rw [← sub_eq_zero, sub_neg_eq_add]
            exact hω'
          · simp [Category.assoc]
        · simp [Category.assoc] }
  have he_sq : e ≫ e = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    simp [e, Category.assoc]
  have hH : δ (-1) 0 H = Cochain.ofHom (𝟙 K - f - e) := by
    apply Cochain.ext; intro p q hpq
    have hqp : p = q := by omega
    subst hqp
    rw [δ_v (-1) 0 (by omega) H p p (add_zero p) (p - 1) (p + 1) (by omega) (by omega),
      Int.negOnePow_zero, one_smul]
    have hrc := congrArg (fun c : Cochain C C 0 => c.v (p - 1) (p - 1) (add_zero (p - 1))) hr
    rw [δ_v (-1) 0 (by omega) r (p - 1) (p - 1) (add_zero (p - 1)) (p - 1 - 1) p (by omega) (by omega),
      Int.negOnePow_zero, one_smul] at hrc
    simp only [Cochain.sub_v, Cochain.ofHom_v, HomologicalComplex.comp_f,
      HomologicalComplex.id_f] at hrc
    have htc := congrArg (fun c : Cochain A A 0 => c.v p p (add_zero p)) ht
    rw [δ_v (-1) 0 (by omega) t p p (add_zero p) (p - 1) (p + 1) (by omega) (by omega),
      Int.negOnePow_zero, one_smul] at htc
    simp only [Cochain.sub_v, Cochain.ofHom_v, HomologicalComplex.comp_f,
      HomologicalComplex.id_f] at htc
    have hα' := α'.comm (p - 1) p
    simp only [Cochain.ofHom_v, HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, f, e,
      HomologicalComplex.comp_f, hofibSnd, s, H, Cochain.mk_v, K, hofibComplex,
      ComplexShape.up_Rel, dif_pos (sub_add_cancel p 1), dite_true, dif_pos rfl]
    apply biprod.hom_ext'
    · apply biprod.hom_ext'
      · simp only [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.add_comp,
          Preadditive.sub_comp, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
          biprod.inl_desc, biprod.inl_desc_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
          biprod.inl_fst, biprod.inl_fst_assoc, biprod.inl_snd, biprod.inl_snd_assoc,
          biprod.inr_fst, biprod.inr_fst_assoc, biprod.inr_snd, biprod.inr_snd_assoc,
          comp_zero, zero_comp, add_zero, zero_add, sub_zero,
          Category.id_comp, Category.comp_id, ω]
        simp only [add_sub_cancel_right, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, Category.comp_id]
        have htc' := congrArg (· ≫ (biprod.inl : A.X p ⟶ A.X p ⊞ B.X p) ≫
            (biprod.inl : A.X p ⊞ B.X p ⟶ (A.X p ⊞ B.X p) ⊞ C.X (p - 1))) htc
        simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.id_comp, Category.assoc] at htc'
        have htc'' := congrArg Neg.neg (sub_eq_zero.2 htc')
        rw [neg_zero] at htc''
        rw [← sub_eq_zero]
        abel_nf at htc'' ⊢
        exact htc''
      · simp only [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.add_comp,
          Preadditive.sub_comp, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
          biprod.inl_desc, biprod.inl_desc_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
          biprod.inl_fst, biprod.inl_fst_assoc, biprod.inr_fst, biprod.inr_fst_assoc,
          biprod.inl_snd, biprod.inl_snd_assoc, biprod.inr_snd, biprod.inr_snd_assoc,
          comp_zero, zero_comp, add_zero, zero_add, sub_zero, Category.id_comp, Category.comp_id,
          add_sub_cancel_right, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl]
        abel
    · simp only [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.add_comp,
        Preadditive.sub_comp, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
        biprod.inl_desc, biprod.inl_desc_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
        biprod.inr_fst, biprod.inr_fst_assoc, biprod.inr_snd, biprod.inr_snd_assoc,
        biprod.inl_snd, biprod.inl_snd_assoc, comp_zero, zero_comp, add_zero, zero_add,
        sub_zero, Category.id_comp, Category.comp_id, add_sub_cancel_right,
        eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl]
      have hrc' := congrArg (· ≫ (biprod.inr : C.X (p - 1) ⟶ (A.X p ⊞ B.X p) ⊞ C.X (p - 1))) hrc
      simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.id_comp, Category.assoc] at hrc'
      have hC : C.d (p - 1) (p + 1 - 1) ≫ eqToHom (congrArg C.X (add_sub_cancel_right p 1)) = C.d (p - 1) p := by
        have hgen : ∀ (k : ℤ) (hk : p = k), C.d (p - 1) k ≫ eqToHom (congrArg C.X hk.symm) = C.d (p - 1) p := by
          rintro _ rfl; simp
        exact hgen (p + 1 - 1) (add_sub_cancel_right p 1).symm
      simp only [reassoc_of% hC, reassoc_of% hα']
      have hrc'' := congrArg Neg.neg (sub_eq_zero.2 hrc')
      rw [neg_zero] at hrc''
      rw [← sub_eq_zero]
      abel_nf at hrc'' ⊢
      exact hrc''
  let H' : Cochain K K (-1) :=
    - (H.comp (Cochain.ofHom e) (add_zero (-1 : ℤ)) + (Cochain.ofHom (𝟙 K - f)).comp H (zero_add (-1 : ℤ)))
  refine ⟨s, H', hs_snd, ?_⟩
  rw [δ_neg, δ_add,
    δ_comp H (Cochain.ofHom e) (add_zero (-1 : ℤ)) 0 1 0 (neg_add_cancel (1 : ℤ)) (neg_add_cancel (1 : ℤ)) (zero_add (1 : ℤ)),
    δ_comp (Cochain.ofHom (𝟙 K - f)) H (zero_add (-1 : ℤ)) 1 0 0 (neg_add_cancel (1 : ℤ)) (zero_add (1 : ℤ)) (neg_add_cancel (1 : ℤ)),
    δ_ofHom, δ_ofHom, Cochain.comp_zero, Cochain.zero_comp, smul_zero, zero_add, add_zero,
    Int.negOnePow_zero, one_smul, hH, ← Cochain.ofHom_comp, ← Cochain.ofHom_comp]
  have hcalc : (𝟙 K - f - e) ≫ e + (𝟙 K - f) ≫ (𝟙 K - f - e) = 𝟙 K - f := by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      he_sq, hf_idem]
    abel
  rw [← Cochain.ofHom_add, hcalc, ← Cochain.ofHom_neg, neg_sub, Cochain.ofHom_sub]

/-- Any additive functor preserves binary biproducts explicitly. -/
noncomputable def additiveBiprodIso {ℬ : Type*} [Category ℬ] [Abelian ℬ] (L : 𝒜 ⥤ ℬ) [L.Additive]
    (X Y : 𝒜) : L.obj (X ⊞ Y) ≅ L.obj X ⊞ L.obj Y where
  hom := biprod.lift (L.map biprod.fst) (L.map biprod.snd)
  inv := biprod.desc (L.map biprod.inl) (L.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← L.map_comp, ← L.map_comp, ← L.map_add, biprod.total, L.map_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [← L.map_comp]

/-- Helper for `mapHofibIso` avoiding `Functor.mapHomologicalComplex` opacity in biproduct types. -/
lemma mapHofibIso_d_aux {ℬ : Type*} [Category ℬ] [Abelian ℬ] (L : 𝒜 ⥤ ℬ) [L.Additive]
    {A B C : CochainComplex 𝒜 ℤ} (α : A ⟶ C) (β : B ⟶ C) (i : ℤ) :
    (additiveBiprodIso L (A.X i ⊞ B.X i) (C.X (i - 1)) ≪≫
        biprod.mapIso (additiveBiprodIso L (A.X i) (B.X i)) (Iso.refl (L.obj (C.X (i - 1))))).hom ≫
      (biprod.desc
        (biprod.desc
          (L.map (A.d i (i + 1)) ≫ biprod.inl ≫ biprod.inl +
            L.map (α.f i) ≫ eqToHom (by congr 2; omega : L.obj (C.X i) = L.obj (C.X (i + 1 - 1))) ≫ biprod.inr)
          (L.map (B.d i (i + 1)) ≫ biprod.inr ≫ biprod.inl -
            L.map (β.f i) ≫ eqToHom (by congr 2; omega : L.obj (C.X i) = L.obj (C.X (i + 1 - 1))) ≫ biprod.inr))
        (-L.map (C.d (i - 1) (i + 1 - 1)) ≫ biprod.inr)) =
    L.map (biprod.desc
        (biprod.desc
          (A.d i (i + 1) ≫ biprod.inl ≫ biprod.inl +
            α.f i ≫ eqToHom (by congr 1; omega : C.X i = C.X (i + 1 - 1)) ≫ biprod.inr)
          (B.d i (i + 1) ≫ biprod.inr ≫ biprod.inl -
            β.f i ≫ eqToHom (by congr 1; omega : C.X i = C.X (i + 1 - 1)) ≫ biprod.inr))
        (-C.d (i - 1) (i + 1 - 1) ≫ biprod.inr)) ≫
      (additiveBiprodIso L (A.X (i + 1) ⊞ B.X (i + 1)) (C.X (i + 1 - 1)) ≪≫
        biprod.mapIso (additiveBiprodIso L (A.X (i + 1)) (B.X (i + 1))) (Iso.refl (L.obj (C.X (i + 1 - 1))))).hom := by
  apply (cancel_epi (additiveBiprodIso L (A.X i ⊞ B.X i) (C.X (i - 1))).inv).1
  rw [Iso.trans_hom, ← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  apply biprod.hom_ext'
  · rw [biprod.mapIso_hom, biprod.inl_map_assoc]
    apply (cancel_epi (additiveBiprodIso L (A.X i) (B.X i)).inv).1
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    dsimp only [additiveBiprodIso, Iso.trans_hom, biprod.mapIso_hom, Iso.refl_hom]
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · apply biprod.hom_ext <;>
          simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp,
            Preadditive.comp_sub, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
            biprod.inl_desc, biprod.inl_desc_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
            biprod.lift_fst, biprod.lift_fst_assoc, biprod.lift_snd, biprod.lift_snd_assoc,
            biprod.inl_fst, biprod.inl_fst_assoc, biprod.inl_snd, biprod.inl_snd_assoc,
            biprod.inr_fst, biprod.inr_fst_assoc, biprod.inr_snd, biprod.inr_snd_assoc,
            biprod.mapIso_hom, biprod.map_fst, biprod.map_fst_assoc, biprod.map_snd, biprod.map_snd_assoc,
            Category.id_comp, Category.comp_id, comp_zero, zero_comp, add_zero, zero_add,
            sub_zero, zero_sub, neg_zero, ← L.map_comp, ← L.map_add, ← L.map_sub, ← L.map_neg,
            L.map_zero]
      · simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp,
          Preadditive.comp_sub, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
          biprod.inl_desc, biprod.inl_desc_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
          biprod.lift_fst, biprod.lift_fst_assoc, biprod.lift_snd, biprod.lift_snd_assoc,
          biprod.inl_fst, biprod.inl_fst_assoc, biprod.inl_snd, biprod.inl_snd_assoc,
          biprod.inr_fst, biprod.inr_fst_assoc, biprod.inr_snd, biprod.inr_snd_assoc,
          biprod.mapIso_hom, Iso.refl_hom, biprod.map_fst, biprod.map_fst_assoc, biprod.map_snd, biprod.map_snd_assoc,
          Category.id_comp, Category.comp_id, comp_zero, zero_comp, add_zero, zero_add,
          sub_zero, zero_sub, neg_zero, ← L.map_comp, ← L.map_add, ← L.map_sub, ← L.map_neg,
          L.map_zero, eqToHom_map]
        rw [← eqToHom_map, ← L.map_comp]
    · apply biprod.hom_ext
      · apply biprod.hom_ext <;>
          simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp,
            Preadditive.comp_sub, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
            biprod.inl_desc, biprod.inl_desc_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
            biprod.lift_fst, biprod.lift_fst_assoc, biprod.lift_snd, biprod.lift_snd_assoc,
            biprod.inl_fst, biprod.inl_fst_assoc, biprod.inl_snd, biprod.inl_snd_assoc,
            biprod.inr_fst, biprod.inr_fst_assoc, biprod.inr_snd, biprod.inr_snd_assoc,
            biprod.mapIso_hom, biprod.map_fst, biprod.map_fst_assoc, biprod.map_snd, biprod.map_snd_assoc,
            Category.id_comp, Category.comp_id, comp_zero, zero_comp, add_zero, zero_add,
            sub_zero, zero_sub, neg_zero, ← L.map_comp, ← L.map_add, ← L.map_sub, ← L.map_neg,
            L.map_zero]
      · simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp,
          Preadditive.comp_sub, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
          biprod.inl_desc, biprod.inl_desc_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
          biprod.lift_fst, biprod.lift_fst_assoc, biprod.lift_snd, biprod.lift_snd_assoc,
          biprod.inl_fst, biprod.inl_fst_assoc, biprod.inl_snd, biprod.inl_snd_assoc,
          biprod.inr_fst, biprod.inr_fst_assoc, biprod.inr_snd, biprod.inr_snd_assoc,
          biprod.mapIso_hom, Iso.refl_hom, biprod.map_fst, biprod.map_fst_assoc, biprod.map_snd, biprod.map_snd_assoc,
          Category.id_comp, Category.comp_id, comp_zero, zero_comp, add_zero, zero_add,
          sub_zero, zero_sub, neg_zero, ← L.map_comp, ← L.map_add, ← L.map_sub, ← L.map_neg,
          L.map_zero, eqToHom_map]
        rw [← eqToHom_map, ← L.map_comp, ← L.map_neg]
  · rw [biprod.mapIso_hom, biprod.inr_map_assoc, Iso.refl_hom, Category.id_comp]
    dsimp only [additiveBiprodIso, Iso.trans_hom, biprod.mapIso_hom, Iso.refl_hom]
    apply biprod.hom_ext
    · apply biprod.hom_ext <;>
        simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp,
          Preadditive.comp_sub, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
          biprod.inl_desc, biprod.inl_desc_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
          biprod.lift_fst, biprod.lift_fst_assoc, biprod.lift_snd, biprod.lift_snd_assoc,
          biprod.inl_fst, biprod.inl_fst_assoc, biprod.inl_snd, biprod.inl_snd_assoc,
          biprod.inr_fst, biprod.inr_fst_assoc, biprod.inr_snd, biprod.inr_snd_assoc,
          biprod.mapIso_hom, biprod.map_fst, biprod.map_fst_assoc, biprod.map_snd, biprod.map_snd_assoc,
          Category.id_comp, Category.comp_id, comp_zero, zero_comp, add_zero, zero_add,
          sub_zero, zero_sub, neg_zero, ← L.map_comp, ← L.map_add, ← L.map_sub, ← L.map_neg,
          L.map_zero]
    · simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp,
        Preadditive.comp_sub, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
        biprod.inl_desc, biprod.inl_desc_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
        biprod.lift_fst, biprod.lift_fst_assoc, biprod.lift_snd, biprod.lift_snd_assoc,
        biprod.inl_fst, biprod.inl_fst_assoc, biprod.inl_snd, biprod.inl_snd_assoc,
        biprod.inr_fst, biprod.inr_fst_assoc, biprod.inr_snd, biprod.inr_snd_assoc,
        biprod.mapIso_hom, Iso.refl_hom, biprod.map_fst, biprod.map_fst_assoc, biprod.map_snd, biprod.map_snd_assoc,
        Category.id_comp, Category.comp_id, comp_zero, zero_comp, add_zero, zero_add,
        sub_zero, zero_sub, neg_zero, ← L.map_comp, ← L.map_add, ← L.map_sub, ← L.map_neg,
        L.map_zero]

/-- An additive functor preserves `hofibComplex` up to canonical isomorphism compatible with
`hofibFst` and `hofibSnd`. -/
noncomputable def mapHofibIso {ℬ : Type*} [Category ℬ] [Abelian ℬ] (L : 𝒜 ⥤ ℬ) [L.Additive]
    {A B C : CochainComplex 𝒜 ℤ} (α : A ⟶ C) (β : B ⟶ C) :
    (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj (hofibComplex α β) ≅
      hofibComplex ((L.mapHomologicalComplex (ComplexShape.up ℤ)).map α)
        ((L.mapHomologicalComplex (ComplexShape.up ℤ)).map β) := by
  let LM := L.mapHomologicalComplex (ComplexShape.up ℤ)
  let comp : ∀ n, (LM.obj (hofibComplex α β)).X n ≅
      (hofibComplex (LM.map α) (LM.map β)).X n := fun n =>
    (additiveBiprodIso L (A.X n ⊞ B.X n) (C.X (n - 1))) ≪≫
      biprod.mapIso (additiveBiprodIso L (A.X n) (B.X n)) (Iso.refl _)
  refine HomologicalComplex.Hom.isoOfComponents comp fun i j hij => ?_
  simp only [ComplexShape.up_Rel] at hij
  subst hij
  rw [Functor.mapHomologicalComplex_obj_d]
  dsimp only [LM, comp, hofibComplex]
  rw [dif_pos rfl, dif_pos rfl]
  exact mapHofibIso_d_aux L α β i

lemma mapHofibIso_hom_hofibFst {ℬ : Type*} [Category ℬ] [Abelian ℬ] (L : 𝒜 ⥤ ℬ) [L.Additive]
    {A B C : CochainComplex 𝒜 ℤ} (α : A ⟶ C) (β : B ⟶ C) :
    (mapHofibIso L α β).hom ≫ hofibFst ((L.mapHomologicalComplex _).map α) ((L.mapHomologicalComplex _).map β) =
      (L.mapHomologicalComplex _).map (hofibFst α β) := by
  ext n
  change ((additiveBiprodIso L (A.X n ⊞ B.X n) (C.X (n - 1))).hom ≫
      (biprod.mapIso (additiveBiprodIso L (A.X n) (B.X n)) (Iso.refl (L.obj (C.X (n - 1))))).hom) ≫
    biprod.fst ≫ biprod.fst = L.map (biprod.fst ≫ biprod.fst)
  dsimp only [additiveBiprodIso]
  simp only [biprod.mapIso_hom, biprod.map_fst_assoc, biprod.lift_fst_assoc, biprod.lift_fst,
    Category.assoc, ← L.map_comp]

lemma mapHofibIso_hom_hofibSnd {ℬ : Type*} [Category ℬ] [Abelian ℬ] (L : 𝒜 ⥤ ℬ) [L.Additive]
    {A B C : CochainComplex 𝒜 ℤ} (α : A ⟶ C) (β : B ⟶ C) :
    (mapHofibIso L α β).hom ≫ hofibSnd ((L.mapHomologicalComplex _).map α) ((L.mapHomologicalComplex _).map β) =
      (L.mapHomologicalComplex _).map (hofibSnd α β) := by
  ext n
  change ((additiveBiprodIso L (A.X n ⊞ B.X n) (C.X (n - 1))).hom ≫
      (biprod.mapIso (additiveBiprodIso L (A.X n) (B.X n)) (Iso.refl (L.obj (C.X (n - 1))))).hom) ≫
    biprod.fst ≫ biprod.snd = L.map (biprod.fst ≫ biprod.snd)
  dsimp only [additiveBiprodIso]
  simp only [biprod.mapIso_hom, biprod.map_fst_assoc, biprod.lift_fst_assoc, biprod.lift_snd,
    Category.assoc, ← L.map_comp]

end Hofib

/-! Part 7: Gluing object and essential surjectivity -/

section EssentialSurjectivity

variable {X : Scheme.{u}} {U V : X.Opens}

/-- Quasicoherence is Zariski-local on a 2-open cover `U ⊔ V = ⊤`. -/
lemma isQuasicoherent_of_two_opens (hUV : U ⊔ V = ⊤) (M : X.Modules)
    [hU : ((Scheme.Modules.restrictFunctor U.ι).obj M).IsQuasicoherent]
    [hV : ((Scheme.Modules.restrictFunctor V.ι).obj M).IsQuasicoherent] :
    M.IsQuasicoherent := by
  obtain ⟨ιU, WU, PU, hWU_cov, _⟩ :=
    Scheme.Modules.exists_isOpenCover_presentation ((Scheme.Modules.restrictFunctor U.ι).obj M)
  obtain ⟨ιV, WV, PV, hWV_cov, _⟩ :=
    Scheme.Modules.exists_isOpenCover_presentation ((Scheme.Modules.restrictFunctor V.ι).obj M)
  let W : ιU ⊕ ιV → X.Opens := Sum.elim (fun i => U.ι ''ᵁ WU i) (fun j => V.ι ''ᵁ WV j)
  have hW_cov : (Opens.grothendieckTopology X).CoversTop W := by
    rw [Opens.coversTop_iff]
    change iSup W = ⊤
    ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hx : x ∈ U ⊔ V := by rw [hUV]; trivial
    rcases hx with hxU | hxV
    · have hmem : (⟨x, hxU⟩ : U) ∈ iSup WU := by rw [hWU_cov]; trivial
      rcases TopologicalSpace.Opens.mem_iSup.1 hmem with ⟨i, hi⟩
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨Sum.inl i, ⟨⟨x, hxU⟩, hi, rfl⟩⟩
    · have hmem : (⟨x, hxV⟩ : V) ∈ iSup WV := by rw [hWV_cov]; trivial
      rcases TopologicalSpace.Opens.mem_iSup.1 hmem with ⟨j, hj⟩
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨Sum.inr j, ⟨⟨x, hxV⟩, hj, rfl⟩⟩
  have hpres_over : ∀ (W₀ : X.Opens),
      (M.restrict W₀.ι).Presentation → (M.over W₀).Presentation := fun W₀ P => by
    let e₁ : (W₀.sheafOfModulesEquivOver X.ringCatSheaf).functor.obj (M.over W₀) ≅ M.restrict W₀.ι :=
      (Scheme.Modules.overFunctorEquiv W₀).app M
    haveI : IsIso e₁.inv := Iso.isIso_inv e₁
    let P₁ : ((W₀.sheafOfModulesEquivOver X.ringCatSheaf).functor.obj (M.over W₀)).Presentation :=
      P.ofIsIso e₁.inv
    let P₂ := P₁.map (W₀.sheafOfModulesEquivOver X.ringCatSheaf).inverse
      (W₀.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm
    haveI : IsIso ((W₀.sheafOfModulesEquivOver X.ringCatSheaf).unitIso.app (M.over W₀)).inv :=
      Iso.isIso_inv _
    exact P₂.ofIsIso ((W₀.sheafOfModulesEquivOver X.ringCatSheaf).unitIso.app (M.over W₀)).inv
  have hpres_sub : ∀ (O : X.Opens) (W₁ : (O : Scheme.{u}).Opens),
      (((Scheme.Modules.restrictFunctor O.ι).obj M).restrict W₁.ι).Presentation →
      (M.restrict (O.ι ''ᵁ W₁).ι).Presentation := fun O W₁ P => by
    have hrng : Set.range (W₁.ι ≫ O.ι) = Set.range (O.ι ''ᵁ W₁).ι := by
      ext x
      constructor
      · rintro ⟨⟨y, hyW⟩, rfl⟩
        exact ⟨⟨O.ι y, ⟨y, hyW, rfl⟩⟩, rfl⟩
      · rintro ⟨⟨y, ⟨z, hzW, rfl⟩⟩, rfl⟩
        exact ⟨⟨z, hzW⟩, rfl⟩
    let e : (W₁ : Scheme.{u}) ≅ ((O.ι ''ᵁ W₁ : X.Opens) : Scheme.{u}) :=
      IsOpenImmersion.isoOfRangeEq (W₁.ι ≫ O.ι) (O.ι ''ᵁ W₁).ι hrng
    have he_eq : e.inv ≫ W₁.ι ≫ O.ι = (O.ι ''ᵁ W₁).ι := by
      rw [← IsOpenImmersion.isoOfRangeEq_hom_fac (W₁.ι ≫ O.ι) (O.ι ''ᵁ W₁).ι hrng,
        Iso.inv_hom_id_assoc]
    let iso : (((Scheme.Modules.restrictFunctor O.ι).obj M).restrict W₁.ι).restrict e.inv ≅
        M.restrict (O.ι ''ᵁ W₁).ι :=
      ((Scheme.Modules.restrictFunctorComp W₁.ι O.ι).symm.app M |>
        (Scheme.Modules.restrictFunctor e.inv).mapIso) ≪≫
        (Scheme.Modules.restrictFunctorComp e.inv (W₁.ι ≫ O.ι)).symm.app M ≪≫
        (Scheme.Modules.restrictFunctorCongr he_eq).app M
    letI : IsIso (C := SheafOfModules _) iso.hom := Iso.isIso_hom iso
    exact (Scheme.Modules.presentationRestrict e.inv P).ofIsIso iso.hom
  refine (SheafOfModules.QuasicoherentData.mk (I := ιU ⊕ ιV) (X := W) hW_cov ?_).isQuasicoherent
  rintro (i | j)
  · exact hpres_over (U.ι ''ᵁ WU i) (hpres_sub U (WU i) (PU i))
  · exact hpres_over (V.ι ''ᵁ WV j) (hpres_sub V (WV j) (PV j))

/-- If `M|_U` and `M|_V` are zero and `U ⊔ V = ⊤`, then `M` is zero. -/
lemma isZero_of_two_opens (hUV : U ⊔ V = ⊤) (M : X.Modules)
    (hU : IsZero ((Scheme.Modules.restrictFunctor U.ι).obj M))
    (hV : IsZero ((Scheme.Modules.restrictFunctor V.ι).obj M)) :
    IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  apply hom_eq_zero_of_restrict_eq_zero hUV
  · rw [CategoryTheory.Functor.map_id]; exact hU.eq_of_src _ _
  · rw [CategoryTheory.Functor.map_id]; exact hV.eq_of_src _ _

/-- A homotopy equivalence of cochain complexes induces isomorphisms on homology. -/
noncomputable def homologyIsoOfHomotopyEquiv {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜]
    {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) (g : L ⟶ K)
    (s : Cochain K K (-1)) (t : Cochain L L (-1))
    (hs : δ (-1) 0 s = Cochain.ofHom (f ≫ g) - Cochain.ofHom (𝟙 K))
    (ht : δ (-1) 0 t = Cochain.ofHom (g ≫ f) - Cochain.ofHom (𝟙 L)) (n : ℤ) :
    K.homology n ≅ L.homology n :=
  { hom := HomologicalComplex.homologyMap f n
    inv := HomologicalComplex.homologyMap g n
    hom_inv_id := by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_id]
      exact Homotopy.homologyMap_eq ((Cochain.equivHomotopy (f ≫ g) (𝟙 K)).symm ⟨s, by rw [hs]; abel⟩) n
    inv_hom_id := by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_id]
      exact Homotopy.homologyMap_eq ((Cochain.equivHomotopy (g ≫ f) (𝟙 L)).symm ⟨t, by rw [ht]; abel⟩) n }

lemma δ_conj_iso {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] {K L : CochainComplex 𝒜 ℤ}
    (e : K ≅ L) (H : Cochain L L (-1)) (g : L ⟶ L)
    (hH : δ (-1) 0 H = Cochain.ofHom g - Cochain.ofHom (𝟙 L)) :
    δ (-1) 0 (((Cochain.ofHom e.hom).comp H (zero_add (-1))).comp (Cochain.ofHom e.inv) (add_zero (-1 : ℤ))) =
      Cochain.ofHom (e.hom ≫ g ≫ e.inv) - Cochain.ofHom (𝟙 K) := by
  have h1 := δ_comp ((Cochain.ofHom e.hom).comp H (zero_add (-1))) (Cochain.ofHom e.inv)
    (add_zero (-1 : ℤ)) 0 1 0 (neg_add_cancel (1 : ℤ)) (neg_add_cancel (1 : ℤ)) (zero_add (1 : ℤ))
  rw [δ_ofHom, Cochain.comp_zero, zero_add, Int.negOnePow_zero, one_smul] at h1
  have h2 := δ_comp (Cochain.ofHom e.hom) H (zero_add (-1)) 1 0 0
    (neg_add_cancel (1 : ℤ)) (zero_add (1 : ℤ)) (neg_add_cancel (1 : ℤ))
  rw [δ_ofHom, Cochain.zero_comp, smul_zero, add_zero] at h2
  rw [h1, h2, hH, Cochain.comp_sub, Cochain.sub_comp,
    ← Cochain.ofHom_comp, ← Cochain.ofHom_comp, ← Cochain.ofHom_comp, ← Cochain.ofHom_comp]
  simp only [Category.assoc, Category.comp_id, Iso.hom_inv_id]

lemma hoPullback_d_zero_eq
    {X : Scheme.{u}} {U V : X.Opens} (h : RestrictionPreserves.{u})
    (K : (LbQcoh X).Obj)
    (y : (hoPullback (resDG h (X.homOfLE (inf_le_left : U ⊓ V ≤ U)))
      (resDG h (X.homOfLE (inf_le_right : U ⊓ V ≤ V)))).Obj)
    (u_hom : ((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1 ⟶ y.fst.1)
    (v_hom : ((Scheme.Modules.restrictFunctor V.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1 ⟶ y.snd.1)
    (h_mor : Cochain (((Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1))
      (((Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_right : U ⊓ V ≤ V))).mapHomologicalComplex (ComplexShape.up ℤ)).obj y.snd.1) (-1))
    (θK : ((Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1) ⟶
      ((Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_right : U ⊓ V ≤ V))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((Scheme.Modules.restrictFunctor V.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1))
    (hθK : ∀ n, θK.f n = (resResIso X U V).hom.app (K.1.X n))
    (hcond : - δ (-1) 0 h_mor +
      (((Cochain.ofHom θK).comp
        ((Cochain.ofHom v_hom).map (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_right : U ⊓ V ≤ V)))) (zero_add 0) :
        Cochain (((Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1))
          (((Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_right : U ⊓ V ≤ V))).mapHomologicalComplex (ComplexShape.up ℤ)).obj y.snd.1) 0) -
      (((Cochain.ofHom u_hom).map (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U)))).comp
        y.glue (add_zero 0) :
        Cochain (((Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1))
          (((Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_right : U ⊓ V ≤ V))).mapHomologicalComplex (ComplexShape.up ℤ)).obj y.snd.1) 0)) = 0) :
    (hoPullback (resDG h (X.homOfLE (inf_le_left : U ⊓ V ≤ U)))
      (resDG h (X.homOfLE (inf_le_right : U ⊓ V ≤ V)))).d 0 1 (zero_add 1)
      (x := (toHoPullback (resDG h U.ι) (resDG h V.ι)
        (resDG h (X.homOfLE (inf_le_left : U ⊓ V ≤ U)))
        (resDG h (X.homOfLE (inf_le_right : U ⊓ V ≤ V)))
        (complexDGNatIso (resResIso X U V) (h _ _ _) (h _ _ _) (h _ _ _) (h _ _ _))).obj K)
      (y := y)
      (Cochain.ofHom u_hom, Cochain.ofHom v_hom, h_mor) = 0 := by
  refine Prod.ext (δ_ofHom u_hom) (Prod.ext (δ_ofHom v_hom) ?_)
  have hθ : ((complexDGNatIso (resResIso X U V) (h _ _ _) (h _ _ _) (h _ _ _) (h _ _ _)).hom K :
      Cochain (((Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1))
        (((Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_right : U ⊓ V ≤ V))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((Scheme.Modules.restrictFunctor V.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1)) 0) = Cochain.ofHom θK := by
    refine Cochain.ext₀ _ _ fun p => ?_
    change ((NatTrans.mapHomologicalComplex (resResIso X U V).hom (ComplexShape.up ℤ)).app K.1).f p = θK.f p
    exact (hθK p).symm
  change - δ (-1) 0 h_mor +
    ((((complexDGNatIso (resResIso X U V) (h _ _ _) (h _ _ _) (h _ _ _) (h _ _ _)).hom K :
        Cochain (((Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1))
          (((Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_right : U ⊓ V ≤ V))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((Scheme.Modules.restrictFunctor V.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1)) 0).comp
      ((Cochain.ofHom v_hom).map (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_right : U ⊓ V ≤ V)))) (zero_add 0) :
      Cochain (((Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1))
        (((Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_right : U ⊓ V ≤ V))).mapHomologicalComplex (ComplexShape.up ℤ)).obj y.snd.1) 0) -
    (((Cochain.ofHom u_hom).map (Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U)))).comp
      y.glue (add_zero 0) :
      Cochain (((Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_left : U ⊓ V ≤ U))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1))
        (((Scheme.Modules.restrictFunctor (X.homOfLE (inf_le_right : U ⊓ V ≤ V))).mapHomologicalComplex (ComplexShape.up ℤ)).obj y.snd.1) 0)) = 0
  rw [hθ]
  exact hcond

set_option maxHeartbeats 1200000 in
/-- Essential surjectivity of `toHoPullback`. -/
lemma toHoPullback_essSurj (hUV : U ⊔ V = ⊤) (h : RestrictionPreserves.{u}) :
    let P := resDG h U.ι
    let Q := resDG h V.ι
    let F := resDG h (X.homOfLE (inf_le_left : U ⊓ V ≤ U))
    let G := resDG h (X.homOfLE (inf_le_right : U ⊓ V ≤ V))
    let θ : DGNatIso (P.comp F) (Q.comp G) :=
      complexDGNatIso (resResIso X U V) (h _ _ _) (h _ _ _) (h _ _ _) (h _ _ _)
    let Φ := toHoPullback P Q F G θ
    ∀ y : (hoPullback F G).Obj, ∃ (x : (LbQcoh X).Obj) (f : (hoPullback F G).Hom (Φ.obj x) y 0),
      (hoPullback F G).IsHoIso f := by
  intro P Q F G θ Φ ⟨KU, KV, φ, hφ⟩
  let iU := X.homOfLE (inf_le_left : U ⊓ V ≤ U)
  let iV := X.homOfLE (inf_le_right : U ⊓ V ≤ V)
  let jU := U.ι
  let jV := V.ι
  let jUV := (U ⊓ V).ι
  let resU := (Scheme.Modules.restrictFunctor jU).mapHomologicalComplex (ComplexShape.up ℤ)
  let resV := (Scheme.Modules.restrictFunctor jV).mapHomologicalComplex (ComplexShape.up ℤ)
  let resiU := (Scheme.Modules.restrictFunctor iU).mapHomologicalComplex (ComplexShape.up ℤ)
  let resiV := (Scheme.Modules.restrictFunctor iV).mapHomologicalComplex (ComplexShape.up ℤ)
  let resUV := (Scheme.Modules.restrictFunctor jUV).mapHomologicalComplex (ComplexShape.up ℤ)
  let pushU := (Scheme.Modules.pushforward jU).mapHomologicalComplex (ComplexShape.up ℤ)
  let pushV := (Scheme.Modules.pushforward jV).mapHomologicalComplex (ComplexShape.up ℤ)
  let pushUV := (Scheme.Modules.pushforward jUV).mapHomologicalComplex (ComplexShape.up ℤ)
  let φ_hom : resiU.obj KU.1 ⟶ resiV.obj KV.1 :=
    Cocycle.homOf (Cocycle.mk φ 1 (zero_add 1) hφ.1)
  have hφ_eq : Cochain.ofHom φ_hom = φ := by
    apply Cochain.ext; intro p q hpq
    have hqp : p = q := by omega
    subst hqp
    rw [Cochain.ofHom_v]
    exact Cocycle.homOf_f (Cocycle.mk φ 1 (zero_add 1) hφ.1) p
  obtain ⟨φ', hφ'd, ⟨sφ, hsφ⟩, ⟨tφ, htφ⟩⟩ := hφ.2
  change Cochain (resiU.obj KU.1) (resiV.obj KV.1) 0 at φ
  change Cochain (resiV.obj KV.1) (resiU.obj KU.1) 0 at φ'
  change Cochain (resiU.obj KU.1) (resiU.obj KU.1) (-1) at sφ
  change Cochain (resiV.obj KV.1) (resiV.obj KV.1) (-1) at tφ
  let φ'_hom : resiV.obj KV.1 ⟶ resiU.obj KU.1 :=
    Cocycle.homOf (Cocycle.mk φ' 1 (zero_add 1) hφ'd)
  have hφ'_eq : Cochain.ofHom φ'_hom = φ' := by
    apply Cochain.ext; intro p q hpq
    have hqp : p = q := by omega
    subst hqp
    rw [Cochain.ofHom_v]
    exact Cocycle.homOf_f (Cocycle.mk φ' 1 (zero_add 1) hφ'd) p
  let A : CochainComplex X.Modules ℤ := pushU.obj KU.1
  let B : CochainComplex X.Modules ℤ := pushV.obj KV.1
  let C₀ : CochainComplex X.Modules ℤ := pushUV.obj (resiU.obj KU.1)
  let C : CochainComplex X.Modules ℤ := pushUV.obj (resiV.obj KV.1)
  let pCompU : Scheme.Modules.pushforward iU ⋙ Scheme.Modules.pushforward jU ≅
      Scheme.Modules.pushforward jUV :=
    Scheme.Modules.pushforwardComp iU jU ≪≫ Scheme.Modules.pushforwardCongr (Scheme.homOfLE_ι X (inf_le_left : U ⊓ V ≤ U))
  let pCompV : Scheme.Modules.pushforward iV ⋙ Scheme.Modules.pushforward jV ≅
      Scheme.Modules.pushforward jUV :=
    Scheme.Modules.pushforwardComp iV jV ≪≫ Scheme.Modules.pushforwardCongr (Scheme.homOfLE_ι X (inf_le_right : U ⊓ V ≤ V))
  let α₀ : A ⟶ C₀ :=
    pushU.map ((NatTrans.mapHomologicalComplex (Scheme.Modules.restrictAdjunction iU).unit _).app KU.1) ≫
      (NatTrans.mapHomologicalComplex pCompU.hom _).app (resiU.obj KU.1)
  let α : A ⟶ C := α₀ ≫ pushUV.map φ_hom
  let β : B ⟶ C :=
    pushV.map ((NatTrans.mapHomologicalComplex (Scheme.Modules.restrictAdjunction iV).unit _).app KV.1) ≫
      (NatTrans.mapHomologicalComplex pCompV.hom _).app (resiV.obj KV.1)
  let K : CochainComplex X.Modules ℤ := hofibComplex α β
  have hK_inj : ∀ n, Injective (K.X n) := by
    refine hofib_injective_terms α β (fun n => ?_) (fun n => ?_) (fun n => ?_)
    · haveI := KU.2.1 n; exact pushforward_preservesInjective jU (KU.1.X n)
    · haveI := KV.2.1 n; exact pushforward_preservesInjective jV (KV.1.X n)
    · haveI := KV.2.1 n
      haveI : Injective ((resiV.obj KV.1).X n) := restrictFunctor_preservesInjective iV (KV.1.X n)
      exact pushforward_preservesInjective jUV ((resiV.obj KV.1).X n)
  have hK_kinj : K.IsKInjective := by
    haveI := KU.2.2.1
    haveI := KV.2.2.1
    haveI := restrictFunctor_preservesKInjective iV KV.1
    haveI : A.IsKInjective := pushforward_preservesKInjective jU KU.1
    haveI : B.IsKInjective := pushforward_preservesKInjective jV KV.1
    haveI : C.IsKInjective := pushforward_preservesKInjective jUV (resiV.obj KV.1)
    exact hofib_isKInjective α β
  let counitU : resU.obj A ≅ KU.1 :=
    (NatIso.mapHomologicalComplex (Scheme.Modules.restrictFunctorAdjCounitIso jU) _).app KU.1
  let counitV : resV.obj B ≅ KV.1 :=
    (NatIso.mapHomologicalComplex (Scheme.Modules.restrictFunctorAdjCounitIso jV) _).app KV.1
  let counitUV : resUV.obj C ≅ resiV.obj KV.1 :=
    (NatIso.mapHomologicalComplex (Scheme.Modules.restrictFunctorAdjCounitIso jUV) _).app (resiV.obj KV.1)
  have hiU_val : ∀ z : (U ⊓ V : X.Opens), (iU.base z).val = z.val := fun z =>
    congrArg (fun f : ((U ⊓ V : X.Opens) : Scheme.{u}) ⟶ X => f.base z)
      (Scheme.homOfLE_ι X (inf_le_left : U ⊓ V ≤ U))
  have hiV_val : ∀ z : (U ⊓ V : X.Opens), (iV.base z).val = z.val := fun z =>
    congrArg (fun f : ((U ⊓ V : X.Opens) : Scheme.{u}) ⟶ X => f.base z)
      (Scheme.homOfLE_ι X (inf_le_right : U ⊓ V ≤ V))
  have hβU_iso : IsIso (resU.map β) := by
    haveI : ∀ n, IsIso ((resU.map β).f n) := fun n => by
      rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
      intro W
      have hEq : V.ι ⁻¹ᵁ (U.ι ''ᵁ W) = iV ''ᵁ (jUV ⁻¹ᵁ (U.ι ''ᵁ W)) := by
        ext ⟨x, hxV⟩
        constructor
        · rintro ⟨⟨y, hyU⟩, hyW, hxy⟩
          cases hxy
          exact ⟨⟨x, hyU, hxV⟩, ⟨⟨x, hyU⟩, hyW, rfl⟩, Subtype.ext (hiV_val ⟨x, hyU, hxV⟩)⟩
        · rintro ⟨⟨y, hyU, hyV⟩, ⟨⟨z, hzU⟩, hzW, hzy⟩, hxy⟩
          have h1 : y = x := (hiV_val ⟨y, hyU, hyV⟩).symm.trans (congrArg Subtype.val hxy)
          have h2 : z = y := hzy
          subst h1; subst h2
          exact ⟨⟨z, hzU⟩, hzW, rfl⟩
      rw [ConcreteCategory.isIso_iff_bijective]
      have happ : ∀ x, ((resU.map β).f n).app W x = (KV.1.X n).presheaf.map (eqToHom hEq.symm).op x := fun x => by
        have h1 : ((resU.map β).f n).app W x =
            (KV.1.X n).presheaf.map (eqToHom (show iV ''ᵁ (jUV ⁻¹ᵁ (jU ''ᵁ W)) =
              iV ''ᵁ (iV ⁻¹ᵁ (jV ⁻¹ᵁ (jU ''ᵁ W))) by
              congr 1; simp only [← Scheme.Hom.comp_preimage, iV, jV, jUV, Scheme.homOfLE_ι])).op
              ((KV.1.X n).presheaf.map (homOfLE (show iV ''ᵁ (iV ⁻¹ᵁ (jV ⁻¹ᵁ (jU ''ᵁ W))) ≤ jV ⁻¹ᵁ (jU ''ᵁ W) by
                rintro _ ⟨y, hy, rfl⟩; exact hy)).op x) := rfl
        rw [h1]
        erw [← PresheafOfModules.map_comp_apply]
        rfl
      refine ⟨fun x₁ x₂ h => ?_, fun y => ⟨(KV.1.X n).presheaf.map (eqToHom hEq).op y, ?_⟩⟩
      · rw [happ, happ] at h
        have h' := congrArg ((KV.1.X n).presheaf.map (eqToHom hEq).op) h
        erw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply] at h'
        change (KV.1.X n).presheaf.map (𝟙 _) x₁ = (KV.1.X n).presheaf.map (𝟙 _) x₂ at h'
        rw [CategoryTheory.Functor.map_id] at h'
        exact h'
      · erw [happ]
        erw [← PresheafOfModules.map_comp_apply]
        change (KV.1.X n).presheaf.map (𝟙 _) y = y
        rw [CategoryTheory.Functor.map_id]
        rfl
    exact HomologicalComplex.Hom.isIso_of_components (resU.map β)
  have hα0V_iso : IsIso (resV.map α₀) := by
    haveI : ∀ n, IsIso ((resV.map α₀).f n) := fun n => by
      rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
      intro W
      have hEq : U.ι ⁻¹ᵁ (V.ι ''ᵁ W) = iU ''ᵁ (jUV ⁻¹ᵁ (V.ι ''ᵁ W)) := by
        ext ⟨x, hxU⟩
        constructor
        · rintro ⟨⟨y, hyV⟩, hyW, hxy⟩
          cases hxy
          exact ⟨⟨x, hxU, hyV⟩, ⟨⟨x, hyV⟩, hyW, rfl⟩, Subtype.ext (hiU_val ⟨x, hxU, hyV⟩)⟩
        · rintro ⟨⟨y, hyU, hyV⟩, ⟨⟨z, hzV⟩, hzW, hzy⟩, hxy⟩
          have h1 : y = x := (hiU_val ⟨y, hyU, hyV⟩).symm.trans (congrArg Subtype.val hxy)
          have h2 : z = y := hzy
          subst h1; subst h2
          exact ⟨⟨z, hzV⟩, hzW, rfl⟩
      rw [ConcreteCategory.isIso_iff_bijective]
      have happ : ∀ x, ((resV.map α₀).f n).app W x = (KU.1.X n).presheaf.map (eqToHom hEq.symm).op x := fun x => by
        have h1 : ((resV.map α₀).f n).app W x =
            (KU.1.X n).presheaf.map (eqToHom (show iU ''ᵁ (jUV ⁻¹ᵁ (jV ''ᵁ W)) =
              iU ''ᵁ (iU ⁻¹ᵁ (jU ⁻¹ᵁ (jV ''ᵁ W))) by
              congr 1; simp only [← Scheme.Hom.comp_preimage, iU, jU, jUV, Scheme.homOfLE_ι])).op
              ((KU.1.X n).presheaf.map (homOfLE (show iU ''ᵁ (iU ⁻¹ᵁ (jU ⁻¹ᵁ (jV ''ᵁ W))) ≤ jU ⁻¹ᵁ (jV ''ᵁ W) by
                rintro _ ⟨y, hy, rfl⟩; exact hy)).op x) := rfl
        rw [h1]
        erw [← PresheafOfModules.map_comp_apply]
        rfl
      refine ⟨fun x₁ x₂ h => ?_, fun y => ⟨(KU.1.X n).presheaf.map (eqToHom hEq).op y, ?_⟩⟩
      · rw [happ, happ] at h
        have h' := congrArg ((KU.1.X n).presheaf.map (eqToHom hEq).op) h
        erw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply] at h'
        change (KU.1.X n).presheaf.map (𝟙 _) x₁ = (KU.1.X n).presheaf.map (𝟙 _) x₂ at h'
        rw [CategoryTheory.Functor.map_id] at h'
        exact h'
      · erw [happ]
        erw [← PresheafOfModules.map_comp_apply]
        change (KU.1.X n).presheaf.map (𝟙 _) y = y
        rw [CategoryTheory.Functor.map_id]
        rfl
    exact HomologicalComplex.Hom.isIso_of_components (resV.map α₀)
  let u_hom : resU.obj K ⟶ KU.1 := resU.map (hofibFst α β) ≫ counitU.hom
  let v_hom : resV.obj K ⟶ KV.1 := resV.map (hofibSnd α β) ≫ counitV.hom
  have hu_hoiso : ∃ (u' : KU.1 ⟶ resU.obj K) (su : Cochain (resU.obj K) (resU.obj K) (-1))
      (tu : Cochain KU.1 KU.1 (-1)),
      δ (-1) 0 su = Cochain.ofHom (u_hom ≫ u') - Cochain.ofHom (𝟙 (resU.obj K)) ∧
      δ (-1) 0 tu = Cochain.ofHom (u' ≫ u_hom) - Cochain.ofHom (𝟙 KU.1) := by
    let eU := mapHofibIso (Scheme.Modules.restrictFunctor jU) α β
    haveI := hβU_iso
    obtain ⟨sU, HU, hsU_fst, hHU⟩ := hofibFst_isHoIso_of_isIso (resU.map α) (resU.map β)
    let u' : KU.1 ⟶ resU.obj K := counitU.inv ≫ sU ≫ eU.inv
    let su : Cochain (resU.obj K) (resU.obj K) (-1) :=
      ((Cochain.ofHom eU.hom).comp HU (zero_add (-1))).comp (Cochain.ofHom eU.inv) (add_zero (-1 : ℤ))
    refine ⟨u', su, 0, ?_, ?_⟩
    · rw [δ_conj_iso eU HU (hofibFst (resU.map α) (resU.map β) ≫ sU) hHU]
      congr 2
      dsimp only [u_hom, u']
      have hfst : eU.hom ≫ hofibFst (resU.map α) (resU.map β) = resU.map (hofibFst α β) :=
        mapHofibIso_hom_hofibFst (Scheme.Modules.restrictFunctor jU) α β
      rw [← hfst]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    · rw [δ_zero]
      have hcomp : u' ≫ u_hom = 𝟙 KU.1 := by
        dsimp only [u_hom, u']
        have hfst : eU.hom ≫ hofibFst (resU.map α) (resU.map β) = resU.map (hofibFst α β) :=
          mapHofibIso_hom_hofibFst (Scheme.Modules.restrictFunctor jU) α β
        rw [← hfst]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hsU_fst, Iso.inv_hom_id]
      rw [hcomp, sub_self]
  have hv_hoiso : ∃ (v' : KV.1 ⟶ resV.obj K) (sv : Cochain (resV.obj K) (resV.obj K) (-1))
      (tv : Cochain KV.1 KV.1 (-1)),
      δ (-1) 0 sv = Cochain.ofHom (v_hom ≫ v') - Cochain.ofHom (𝟙 (resV.obj K)) ∧
      δ (-1) 0 tv = Cochain.ofHom (v' ≫ v_hom) - Cochain.ofHom (𝟙 KV.1) := by
    let eV := mapHofibIso (Scheme.Modules.restrictFunctor jV) α β
    haveI := hα0V_iso
    let αV' : resV.obj C ⟶ resV.obj A := resV.map (pushUV.map φ'_hom) ≫ inv (resV.map α₀)
    let rV : Cochain (resV.obj C) (resV.obj C) (-1) :=
      (tφ.map (Scheme.Modules.pushforward jUV)).map (Scheme.Modules.restrictFunctor jV)
    let tV : Cochain (resV.obj A) (resV.obj A) (-1) :=
      ((Cochain.ofHom (resV.map α₀)).comp
        ((sφ.map (Scheme.Modules.pushforward jUV)).map (Scheme.Modules.restrictFunctor jV))
        (zero_add (-1))).comp (Cochain.ofHom (inv (resV.map α₀))) (add_zero (-1 : ℤ))
    have hrV : δ (-1) 0 rV = Cochain.ofHom (αV' ≫ resV.map α) - Cochain.ofHom (𝟙 (resV.obj C)) := by
      dsimp only [rV, αV', α]
      have htφ' : δ (-1) 0 tφ = φ'.comp φ (add_zero 0) - Cochain.ofHom (𝟙 (resiV.obj KV.1)) := htφ
      rw [δ_map, δ_map, htφ', ← hφ_eq, ← hφ'_eq, ← Cochain.ofHom_comp]
      rw [Cochain.map_sub, Cochain.map_sub, Cochain.map_ofHom, Cochain.map_ofHom,
        Cochain.map_ofHom, Cochain.map_ofHom]
      simp only [resV.map_comp, pushUV.map_comp, Category.assoc, IsIso.inv_hom_id_assoc,
        resV.map_id, pushUV.map_id]
      rfl
    have htV : δ (-1) 0 tV = Cochain.ofHom (resV.map α ≫ αV') - Cochain.ofHom (𝟙 (resV.obj A)) := by
      dsimp only [tV, αV', α]
      have h1 := δ_comp ((Cochain.ofHom (resV.map α₀)).comp
        ((sφ.map (Scheme.Modules.pushforward jUV)).map (Scheme.Modules.restrictFunctor jV)) (zero_add (-1)))
        (Cochain.ofHom (inv (resV.map α₀))) (add_zero (-1 : ℤ)) 0 1 0
        (neg_add_cancel (1 : ℤ)) (neg_add_cancel (1 : ℤ)) (zero_add 1)
      rw [δ_ofHom, Cochain.comp_zero, zero_add, Int.negOnePow_zero, one_smul] at h1
      have h2 := δ_comp (Cochain.ofHom (resV.map α₀))
        ((sφ.map (Scheme.Modules.pushforward jUV)).map (Scheme.Modules.restrictFunctor jV))
        (zero_add (-1)) 1 0 0 (neg_add_cancel (1 : ℤ)) (zero_add (1 : ℤ)) (neg_add_cancel (1 : ℤ))
      rw [δ_ofHom, Cochain.zero_comp, smul_zero, add_zero] at h2
      rw [h1, h2]
      have hsφ' : δ (-1) 0 sφ = φ.comp φ' (add_zero 0) - Cochain.ofHom (𝟙 (resiU.obj KU.1)) := hsφ
      rw [δ_map, δ_map, hsφ', ← hφ_eq, ← hφ'_eq, ← Cochain.ofHom_comp]
      rw [Cochain.map_sub, Cochain.map_sub, Cochain.map_ofHom, Cochain.map_ofHom,
        Cochain.map_ofHom, Cochain.map_ofHom]
      haveI : IsIso (((Scheme.Modules.restrictFunctor jV).mapHomologicalComplex (ComplexShape.up ℤ)).map α₀) :=
        hα0V_iso
      dsimp only [C₀, resV, pushUV]
      simp only [Cochain.comp_sub, Cochain.sub_comp, ← Cochain.ofHom_comp,
        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
        Category.assoc, Category.comp_id, Category.id_comp, IsIso.hom_inv_id]
    obtain ⟨sV, HV, hsV_snd, hHV⟩ := hofibSnd_isHoIso_of_isHoIso (resV.map α) (resV.map β) αV' rV tV hrV htV
    let v' : KV.1 ⟶ resV.obj K := counitV.inv ≫ sV ≫ eV.inv
    let sv : Cochain (resV.obj K) (resV.obj K) (-1) :=
      ((Cochain.ofHom eV.hom).comp HV (zero_add (-1))).comp (Cochain.ofHom eV.inv) (add_zero (-1 : ℤ))
    refine ⟨v', sv, 0, ?_, ?_⟩
    · rw [δ_conj_iso eV HV (hofibSnd (resV.map α) (resV.map β) ≫ sV) hHV]
      congr 2
      dsimp only [v_hom, v']
      have hsnd : eV.hom ≫ hofibSnd (resV.map α) (resV.map β) = resV.map (hofibSnd α β) :=
        mapHofibIso_hom_hofibSnd (Scheme.Modules.restrictFunctor jV) α β
      rw [← hsnd]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    · rw [δ_zero]
      have hcomp : v' ≫ v_hom = 𝟙 KV.1 := by
        dsimp only [v_hom, v']
        have hsnd : eV.hom ≫ hofibSnd (resV.map α) (resV.map β) = resV.map (hofibSnd α β) :=
          mapHofibIso_hom_hofibSnd (Scheme.Modules.restrictFunctor jV) α β
        rw [← hsnd]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hsV_snd, Iso.inv_hom_id]
      rw [hcomp, sub_self]
  obtain ⟨u', su, tu, hsu, htu⟩ := hu_hoiso
  obtain ⟨v', sv, tv, hsv, htv⟩ := hv_hoiso
  have hK_qcoh : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.homology n) := by
    intro n
    have eU : (Scheme.Modules.restrictFunctor jU).obj (K.homology n) ≅ KU.1.homology n :=
      (restrictHomologyIso jU K n).symm ≪≫ homologyIsoOfHomotopyEquiv u_hom u' su tu hsu htu n
    have eV : (Scheme.Modules.restrictFunctor jV).obj (K.homology n) ≅ KV.1.homology n :=
      (restrictHomologyIso jV K n).symm ≪≫ homologyIsoOfHomotopyEquiv v_hom v' sv tv hsv htv n
    haveI := KU.2.2.2.1 n
    haveI := KV.2.2.2.1 n
    haveI : ((Scheme.Modules.restrictFunctor jU).obj (K.homology n)).IsQuasicoherent :=
      isQuasicoherent_of_iso eU.symm
    haveI : ((Scheme.Modules.restrictFunctor jV).obj (K.homology n)).IsQuasicoherent :=
      isQuasicoherent_of_iso eV.symm
    exact isQuasicoherent_of_two_opens hUV (K.homology n)
  have hK_bdd : ∃ a b : ℤ, ∀ n, n < a ∨ b < n → IsZero (K.homology n) := by
    obtain ⟨aU, bU, hU⟩ := KU.2.2.2.2
    obtain ⟨aV, bV, hV⟩ := KV.2.2.2.2
    refine ⟨min aU aV, max bU bV, fun n hn => ?_⟩
    have hnU : n < aU ∨ bU < n := by omega
    have hnV : n < aV ∨ bV < n := by omega
    have eU : (Scheme.Modules.restrictFunctor jU).obj (K.homology n) ≅ KU.1.homology n :=
      (restrictHomologyIso jU K n).symm ≪≫ homologyIsoOfHomotopyEquiv u_hom u' su tu hsu htu n
    have eV : (Scheme.Modules.restrictFunctor jV).obj (K.homology n) ≅ KV.1.homology n :=
      (restrictHomologyIso jV K n).symm ≪≫ homologyIsoOfHomotopyEquiv v_hom v' sv tv hsv htv n
    exact isZero_of_two_opens hUV (K.homology n) ((hU n hnU).of_iso eU) ((hV n hnV).of_iso eV)
  let K_obj : (LbQcoh X).Obj := ⟨K, hK_inj, hK_kinj, hK_qcoh, hK_bdd⟩
  let rU : resiU.obj (resU.obj K) ≅ resUV.obj K :=
    (NatIso.mapHomologicalComplex
      ((Scheme.Modules.restrictFunctorComp iU jU).symm ≪≫
        Scheme.Modules.restrictFunctorCongr (Scheme.homOfLE_ι X (inf_le_left : U ⊓ V ≤ U))) _).app K
  let h_mor : Cochain (resiU.obj (resU.obj K)) (resiV.obj KV.1) (-1) :=
    - ((Cochain.ofHom rU.hom).comp
      ((hofibThird α β).map (Scheme.Modules.restrictFunctor jUV)) (zero_add (-1))).comp
      (Cochain.ofHom counitUV.hom) (add_zero (-1 : ℤ))
  let θK : resiU.obj (resU.obj K) ⟶ resiV.obj (resV.obj K) :=
    (NatTrans.mapHomologicalComplex (resResIso X U V).hom (ComplexShape.up ℤ)).app K
  let mor : (hoPullback F G).Hom (Φ.obj K_obj) ⟨KU, KV, φ, hφ⟩ 0 :=
    (Cochain.ofHom u_hom, Cochain.ofHom v_hom, h_mor)
  have hdmor : (hoPullback F G).d 0 1 (zero_add 1) mor = 0 := by
    refine hoPullback_d_zero_eq h K_obj ⟨KU, KV, φ, hφ⟩ u_hom v_hom h_mor θK (fun _ => rfl) ?_
    dsimp only
    have hdh : - δ (-1) 0 h_mor =
        Cochain.ofHom (rU.hom ≫ resUV.map (hofibFst α β ≫ α) ≫ counitUV.hom) -
        Cochain.ofHom (rU.hom ≫ resUV.map (hofibSnd α β ≫ β) ≫ counitUV.hom) := by
      dsimp only [h_mor]
      rw [δ_neg, neg_neg]
      have h1 := δ_comp ((Cochain.ofHom rU.hom).comp
        ((hofibThird α β).map (Scheme.Modules.restrictFunctor jUV)) (zero_add (-1)))
        (Cochain.ofHom counitUV.hom) (add_zero (-1 : ℤ)) 0 1 0
        (neg_add_cancel (1 : ℤ)) (neg_add_cancel (1 : ℤ)) (zero_add 1)
      rw [δ_ofHom, Cochain.comp_zero, zero_add, Int.negOnePow_zero, one_smul] at h1
      have h2 := δ_comp (Cochain.ofHom rU.hom)
        ((hofibThird α β).map (Scheme.Modules.restrictFunctor jUV))
        (zero_add (-1)) 1 0 0 (neg_add_cancel (1 : ℤ)) (zero_add (1 : ℤ)) (neg_add_cancel (1 : ℤ))
      rw [δ_ofHom, Cochain.zero_comp, smul_zero, add_zero] at h2
      rw [h1, h2, δ_map, δ_hofibThird]
      simp only [Cochain.map_sub, Cochain.map_ofHom, Cochain.comp_sub, Cochain.sub_comp,
        ← Cochain.ofHom_comp, Category.assoc]
      rfl
    simp only [hdh, ← hφ_eq, Cochain.map_ofHom, ← Cochain.ofHom_comp]
    have hα_comm : rU.hom ≫ resUV.map (hofibFst α β ≫ α) ≫ counitUV.hom =
        resiU.map u_hom ≫ φ_hom := by
      have hcounit_nat : resUV.map (pushUV.map φ_hom) ≫ counitUV.hom =
          (NatIso.mapHomologicalComplex (Scheme.Modules.restrictFunctorAdjCounitIso jUV) _).hom.app
            (resiU.obj KU.1) ≫ φ_hom :=
        (NatIso.mapHomologicalComplex (Scheme.Modules.restrictFunctorAdjCounitIso jUV) _).hom.naturality φ_hom
      have hrU_nat : rU.hom ≫ resUV.map (hofibFst α β) =
          resiU.map (resU.map (hofibFst α β)) ≫
            (NatIso.mapHomologicalComplex
              ((Scheme.Modules.restrictFunctorComp iU jU).symm ≪≫
                Scheme.Modules.restrictFunctorCongr (Scheme.homOfLE_ι X (inf_le_left : U ⊓ V ≤ U))) _).hom.app A :=
        ((NatIso.mapHomologicalComplex
          ((Scheme.Modules.restrictFunctorComp iU jU).symm ≪≫
            Scheme.Modules.restrictFunctorCongr (Scheme.homOfLE_ι X (inf_le_left : U ⊓ V ≤ U))) _).hom.naturality
          (hofibFst α β)).symm
      have hcore : (NatIso.mapHomologicalComplex
              ((Scheme.Modules.restrictFunctorComp iU jU).symm ≪≫
                Scheme.Modules.restrictFunctorCongr (Scheme.homOfLE_ι X (inf_le_left : U ⊓ V ≤ U))) _).hom.app A ≫
            resUV.map α₀ ≫
            (NatIso.mapHomologicalComplex (Scheme.Modules.restrictFunctorAdjCounitIso jUV) _).hom.app (resiU.obj KU.1) =
          resiU.map counitU.hom := by
        ext n W x
        have hEq1a : jU ⁻¹ᵁ ((iU ≫ jU) ''ᵁ W) = jU ⁻¹ᵁ (jU ''ᵁ (iU ''ᵁ W)) := by
          congr 1; simp only [Scheme.Hom.comp_image]
        have hEq1b : jU ⁻¹ᵁ (jUV ''ᵁ W) = jU ⁻¹ᵁ ((iU ≫ jU) ''ᵁ W) := by
          congr 1; simp only [iU, jU, jUV, Scheme.homOfLE_ι]
        have hEq2 : iU ''ᵁ (iU ⁻¹ᵁ (jU ⁻¹ᵁ (jUV ''ᵁ W))) = iU ''ᵁ W := by
          rw [hEq1b, hEq1a, jU.preimage_image_eq, iU.preimage_image_eq]
        have hEq3 : iU ''ᵁ (jUV ⁻¹ᵁ (jUV ''ᵁ W)) = iU ''ᵁ (iU ⁻¹ᵁ (jU ⁻¹ᵁ (jUV ''ᵁ W))) := by
          congr 1; simp only [← Scheme.Hom.comp_preimage, iU, jU, jUV, Scheme.homOfLE_ι]
        have hEq4 : iU ''ᵁ W = iU ''ᵁ (jUV ⁻¹ᵁ (jUV ''ᵁ W)) := by
          rw [hEq3, hEq2]
        have hL : (((NatIso.mapHomologicalComplex
              ((Scheme.Modules.restrictFunctorComp iU jU).symm ≪≫
                Scheme.Modules.restrictFunctorCongr (Scheme.homOfLE_ι X (inf_le_left : U ⊓ V ≤ U))) _).hom.app A ≫
            resUV.map α₀ ≫
            (NatIso.mapHomologicalComplex (Scheme.Modules.restrictFunctorAdjCounitIso jUV) _).hom.app (resiU.obj KU.1)).f n).app W x =
            (KU.1.X n).presheaf.map (eqToHom hEq4).op
              ((KU.1.X n).presheaf.map (eqToHom hEq3).op
                ((KU.1.X n).presheaf.map (homOfLE (show iU ''ᵁ (iU ⁻¹ᵁ (jU ⁻¹ᵁ (jUV ''ᵁ W))) ≤ jU ⁻¹ᵁ (jUV ''ᵁ W) by
                  rintro _ ⟨y, hy, rfl⟩; exact hy)).op
                  ((KU.1.X n).presheaf.map (eqToHom hEq1b).op
                    ((KU.1.X n).presheaf.map (eqToHom hEq1a).op x)))) := rfl
        have hR : ((resiU.map counitU.hom).f n).app W x =
            (KU.1.X n).presheaf.map (eqToHom (jU.preimage_image_eq (iU ''ᵁ W)).symm).op x := rfl
        rw [hL]
        erw [hR, ← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply,
          ← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]
        rfl
      dsimp only [α, u_hom]
      simp only [resUV.map_comp, resiU.map_comp, Category.assoc]
      rw [hcounit_nat, reassoc_of% hrU_nat]
      erw [Category.assoc, reassoc_of% hcore]
      rfl
    have hβ_comm : rU.hom ≫ resUV.map (hofibSnd α β ≫ β) ≫ counitUV.hom =
        θK ≫ resiV.map v_hom := by
      let rV_B := (NatIso.mapHomologicalComplex
        ((Scheme.Modules.restrictFunctorComp iV jV).symm ≪≫
          Scheme.Modules.restrictFunctorCongr (Scheme.homOfLE_ι X (inf_le_right : U ⊓ V ≤ V))) _).hom.app B
      have hrV_nat : rU.hom ≫ resUV.map (hofibSnd α β) =
          θK ≫ resiV.map (resV.map (hofibSnd α β)) ≫ rV_B := by
        have h1 := ((NatIso.mapHomologicalComplex
          ((Scheme.Modules.restrictFunctorComp iV jV).symm ≪≫
            Scheme.Modules.restrictFunctorCongr (Scheme.homOfLE_ι X (inf_le_right : U ⊓ V ≤ V))) _).hom.naturality
          (hofibSnd α β)).symm
        have h2 : rU.hom = θK ≫ (NatIso.mapHomologicalComplex
            ((Scheme.Modules.restrictFunctorComp iV jV).symm ≪≫
              Scheme.Modules.restrictFunctorCongr (Scheme.homOfLE_ι X (inf_le_right : U ⊓ V ≤ V))) _).hom.app K := by
          ext n W x
          have h1a : (iU ≫ jU) ''ᵁ W = jU ''ᵁ (iU ''ᵁ W) := by simp only [Scheme.Hom.comp_image]
          have h1b : jUV ''ᵁ W = (iU ≫ jU) ''ᵁ W := by simp only [iU, jU, jUV, Scheme.homOfLE_ι]
          have h2a : (iV ≫ jV) ''ᵁ W = (iU ≫ jU) ''ᵁ W := by
            simp only [iU, iV, jU, jV, Scheme.homOfLE_ι]
          have h2b : jV ''ᵁ (iV ''ᵁ W) = (iV ≫ jV) ''ᵁ W := by simp only [Scheme.Hom.comp_image]
          have h2c : (iV ≫ jV) ''ᵁ W = jV ''ᵁ (iV ''ᵁ W) := h2b.symm
          have h2d : jUV ''ᵁ W = (iV ≫ jV) ''ᵁ W := by simp only [iV, jV, jUV, Scheme.homOfLE_ι]
          have hL : (rU.hom.f n).app W x =
              (K.X n).presheaf.map (eqToHom h1b).op ((K.X n).presheaf.map (eqToHom h1a).op x) := rfl
          have hR : ((θK ≫ (NatIso.mapHomologicalComplex
              ((Scheme.Modules.restrictFunctorComp iV jV).symm ≪≫
                Scheme.Modules.restrictFunctorCongr (Scheme.homOfLE_ι X (inf_le_right : U ⊓ V ≤ V))) _).hom.app K).f n).app W x =
              (K.X n).presheaf.map (eqToHom h2d).op
                ((K.X n).presheaf.map (eqToHom h2c).op
                  ((K.X n).presheaf.map (eqToHom h2b).op
                    ((K.X n).presheaf.map (eqToHom h2a).op
                      ((K.X n).presheaf.map (eqToHom h1a).op x)))) := rfl
          rw [hL, hR]
          erw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply,
            ← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply,
            ← PresheafOfModules.map_comp_apply]
          rfl
        rw [h2]
        erw [Category.assoc, h1]
        rfl
      have hcore : rV_B ≫ resUV.map β ≫ counitUV.hom = resiV.map counitV.hom := by
        ext n W x
        have hEq1a : jV ⁻¹ᵁ ((iV ≫ jV) ''ᵁ W) = jV ⁻¹ᵁ (jV ''ᵁ (iV ''ᵁ W)) := by
          congr 1; simp only [Scheme.Hom.comp_image]
        have hEq1b : jV ⁻¹ᵁ (jUV ''ᵁ W) = jV ⁻¹ᵁ ((iV ≫ jV) ''ᵁ W) := by
          congr 1; simp only [iV, jV, jUV, Scheme.homOfLE_ι]
        have hEq2 : iV ''ᵁ (iV ⁻¹ᵁ (jV ⁻¹ᵁ (jUV ''ᵁ W))) = iV ''ᵁ W := by
          rw [hEq1b, hEq1a, jV.preimage_image_eq, iV.preimage_image_eq]
        have hEq3 : iV ''ᵁ (jUV ⁻¹ᵁ (jUV ''ᵁ W)) = iV ''ᵁ (iV ⁻¹ᵁ (jV ⁻¹ᵁ (jUV ''ᵁ W))) := by
          congr 1; simp only [← Scheme.Hom.comp_preimage, iV, jV, jUV, Scheme.homOfLE_ι]
        have hEq4 : iV ''ᵁ W = iV ''ᵁ (jUV ⁻¹ᵁ (jUV ''ᵁ W)) := by
          rw [hEq3, hEq2]
        have hL : ((rV_B ≫ resUV.map β ≫ counitUV.hom).f n).app W x =
            (KV.1.X n).presheaf.map (eqToHom hEq4).op
              ((KV.1.X n).presheaf.map (eqToHom hEq3).op
                ((KV.1.X n).presheaf.map (homOfLE (show iV ''ᵁ (iV ⁻¹ᵁ (jV ⁻¹ᵁ (jUV ''ᵁ W))) ≤ jV ⁻¹ᵁ (jUV ''ᵁ W) by
                  rintro _ ⟨y, hy, rfl⟩; exact hy)).op
                  ((KV.1.X n).presheaf.map (eqToHom hEq1b).op
                    ((KV.1.X n).presheaf.map (eqToHom hEq1a).op x)))) := rfl
        have hR : ((resiV.map counitV.hom).f n).app W x =
            (KV.1.X n).presheaf.map (eqToHom (jV.preimage_image_eq (iV ''ᵁ W)).symm).op x := rfl
        rw [hL]
        erw [hR, ← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply,
          ← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]
        rfl
      dsimp only [v_hom]
      simp only [resUV.map_comp, resiV.map_comp, Category.assoc]
      rw [reassoc_of% hrV_nat]
      erw [Category.assoc, hcore]
    rw [hα_comm, hβ_comm]
    abel
  refine ⟨K_obj, mor, hoPullback_isHoIso_of_fst_snd F G mor hdmor ?_ ?_⟩
  · refine ⟨δ_ofHom u_hom, Cochain.ofHom u', δ_ofHom u', ⟨su, ?_⟩, ⟨tu, ?_⟩⟩
    · change δ (-1) 0 su = (Cochain.ofHom u_hom).comp (Cochain.ofHom u') (add_zero 0) - Cochain.ofHom (𝟙 (resU.obj K))
      rw [← Cochain.ofHom_comp]; exact hsu
    · change δ (-1) 0 tu = (Cochain.ofHom u').comp (Cochain.ofHom u_hom) (add_zero 0) - Cochain.ofHom (𝟙 KU.1)
      rw [← Cochain.ofHom_comp]; exact htu
  · refine ⟨δ_ofHom v_hom, Cochain.ofHom v', δ_ofHom v', ⟨sv, ?_⟩, ⟨tv, ?_⟩⟩
    · change δ (-1) 0 sv = (Cochain.ofHom v_hom).comp (Cochain.ofHom v') (add_zero 0) - Cochain.ofHom (𝟙 (resV.obj K))
      rw [← Cochain.ofHom_comp]; exact hsv
    · change δ (-1) 0 tv = (Cochain.ofHom v').comp (Cochain.ofHom v_hom) (add_zero 0) - Cochain.ofHom (𝟙 KV.1)
      rw [← Cochain.ofHom_comp]; exact htv

end EssentialSurjectivity

end OMA.P_mo_40717

theorem OMA.solution : type_of% @OMA.S_mo_40717.main := by
  exact ⟨OMA.P_mo_40717.restrictionPreserves, fun X U V hUV =>
    ⟨OMA.P_mo_40717.toHoPullback_hom_quasiIso hUV OMA.P_mo_40717.restrictionPreserves,
     OMA.P_mo_40717.toHoPullback_essSurj hUV OMA.P_mo_40717.restrictionPreserves⟩⟩

