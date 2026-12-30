import OMAReductions.R_arxiv_2208_13356_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 0364b3e06d1c3b91010358658966a9ae79491f15,
path lean/OAI/NumberTheory/PiExponent, license Apache-2.0).
-/

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.FiniteAffineFrames ===
section
namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {X : Scheme.{0}}

theorem LineBundle.finite_affine_frame_cover [CompactSpace X] (L : LineBundle X) :
    ∃ k : ℕ, ∃ U : Fin k → X.affineOpens,
      (⨆ i, (U i).1) = ⊤ ∧
      ∀ i, Nonempty (L.sheaf.restrict (U i).1.ι ≅ structureSheaf (U i).1.toScheme) := by
  classical
  have hex (x : X) := common_affine_frames L L x
  choose V hx he _ using hex
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => ((V x).1 : Set X)) (fun x => (V x).1.isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let e := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, fun i => V (e i).val, ?_, fun i => he (e i).val⟩
  apply top_unique
  intro x _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (show x ∈ Set.univ from trivial))
  obtain ⟨hi, hx⟩ := Set.mem_iUnion.mp hi
  exact Opens.mem_iSup.mpr ⟨e.symm ⟨i, hi⟩, by simpa using hx⟩

end
end PiExponentSeshadri.Geometry

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Approximation.PushforwardOpenSections ===
section
namespace OAI

namespace PiExponent.GeometrySupport.PushforwardOpenSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.ModuleFlasque PiExponentSeshadri.ProjectiveChartSections
open CechOne CechHigher

private abbrev schemeFreeOpen_Approximation_PushforwardOpenSections (X : Scheme.{0}) (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U

variable {X Y : Scheme.{0}} (f : Y ⟶ X) {M : X.Modules} {N : Y.Modules}
    (β : M ⟶ (Scheme.Modules.pushforward f).obj N)

def sectionMap (U : X.Opens) :
    (schemeFreeOpen_Approximation_PushforwardOpenSections X U ⟶ M) →+
      (schemeFreeOpen_Approximation_PushforwardOpenSections Y (f ⁻¹ᵁ U) ⟶ N) where
  toFun b := (freeOpenAddEquiv (f ⁻¹ᵁ U) N).symm
    (β.app U (freeOpenAddEquiv U M b))
  map_zero' := by
    change (freeOpenAddEquiv (f ⁻¹ᵁ U) N).symm
      ((β.app U).hom (freeOpenAddEquiv U M 0)) = 0
    rw [_root_.map_zero, _root_.map_zero]
    exact (freeOpenAddEquiv (f ⁻¹ᵁ U) N).symm.map_zero
  map_add' b c := by
    change (freeOpenAddEquiv (f ⁻¹ᵁ U) N).symm
      ((β.app U).hom (freeOpenAddEquiv U M (b + c))) = _
    rw [_root_.map_add, _root_.map_add]
    exact (freeOpenAddEquiv (f ⁻¹ᵁ U) N).symm.map_add _ _

@[simp] theorem sectionMap_value (U : X.Opens) (b : schemeFreeOpen_Approximation_PushforwardOpenSections X U ⟶ M) :
    freeOpenAddEquiv (f ⁻¹ᵁ U) N (sectionMap f β U b) =
      β.app U (freeOpenAddEquiv U M b) := AddEquiv.apply_symm_apply _ _

theorem sectionMap_bijective (U : X.Opens) (h : Function.Bijective (β.app U)) :
    Function.Bijective (sectionMap f β U) :=
  (freeOpenAddEquiv (f ⁻¹ᵁ U) N).symm.bijective.comp
    (h.comp (freeOpenAddEquiv U M).bijective)

theorem sectionMap_injective (U : X.Opens) (h : Function.Injective (β.app U)) :
    Function.Injective (sectionMap f β U) :=
  (freeOpenAddEquiv (f ⁻¹ᵁ U) N).symm.injective.comp
    (h.comp (freeOpenAddEquiv U M).injective)

theorem sectionMap_restrict {U V : X.Opens} (h : U ≤ V)
    (b : schemeFreeOpen_Approximation_PushforwardOpenSections X V ⟶ M) :
    sectionMap f β U (restrictHom X.ringCatSheaf h b) =
      restrictHom Y.ringCatSheaf (f.preimage_mono h) (sectionMap f β V b) := by
  apply (freeOpenAddEquiv (f ⁻¹ᵁ U) N).injective
  erw [sectionMap_value]
  change β.app U (freeOpenEquiv X.ringCatSheaf M U
      (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ b)) =
    freeOpenEquiv Y.ringCatSheaf N (f ⁻¹ᵁ U)
      (freeOpenMap Y.ringCatSheaf (homOfLE (f.preimage_mono h)) ≫ sectionMap f β V b)
  have hleft := freeOpenEquiv_naturality X.ringCatSheaf M (homOfLE h) b
  have hright := freeOpenEquiv_naturality Y.ringCatSheaf N
    (homOfLE (f.preimage_mono h)) (sectionMap f β V b)
  have hn := PresheafOfModules.naturality_apply β.val (homOfLE h).op
    (freeOpenEquiv X.ringCatSheaf M V b)
  change β.app U (M.presheaf.map (homOfLE h).op _) =
    N.presheaf.map (homOfLE (f.preimage_mono h)).op
      (β.app V (freeOpenAddEquiv V M b)) at hn
  exact (congrArg (β.app U) hleft).trans
    (hn.trans ((congrArg (N.presheaf.map (homOfLE (f.preimage_mono h)).op)
      (sectionMap_value f β V b).symm).trans hright.symm))

def restrictEquiv (N : Y.Modules) {U V : Y.Opens} (h : U ≤ V) (h' : V ≤ U) :
    (schemeFreeOpen_Approximation_PushforwardOpenSections Y V ⟶ N) ≃+ (schemeFreeOpen_Approximation_PushforwardOpenSections Y U ⟶ N) where
  toFun := restrictHom Y.ringCatSheaf h
  invFun := restrictHom Y.ringCatSheaf h'
  left_inv b := by erw [restrictHom_restrictHom, restrictHom_refl]
  right_inv b := by erw [restrictHom_restrictHom, restrictHom_refl]
  map_add' := restrictHom_add Y.ringCatSheaf h

end
end PiExponent.GeometrySupport.PushforwardOpenSections

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Approximation.PushforwardSectionComparison ===
section
namespace OAI

namespace PiExponent.GeometrySupport.PushforwardOpenSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.ModuleFlasque
open CechOne CechHigher CechH1Transfer

private abbrev schemeFreeOpen_Approximation_PushforwardSectionComparison (X : Scheme.{0}) (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U

variable {X Y : Scheme.{0}} (f : Y ⟶ X) {M : X.Modules} {N : Y.Modules}
    (β : M ⟶ (Scheme.Modules.pushforward f).obj N)
    {J : Type} (U : J → X.Opens)

theorem intersection_preimage {k : ℕ} (t : Fin k → J) :
    intersection (fun i => f ⁻¹ᵁ U i) t = f ⁻¹ᵁ intersection U t := by
  ext x
  simp [intersection, Opens.coe_iInf]

def tupleSectionMap {k : ℕ} (t : Fin k → J) :
    (schemeFreeOpen_Approximation_PushforwardSectionComparison X (intersection U t) ⟶ M) →+
      (schemeFreeOpen_Approximation_PushforwardSectionComparison Y (intersection (fun i => f ⁻¹ᵁ U i) t) ⟶ N) :=
  (restrictEquiv N (le_of_eq (intersection_preimage f U t))
    (le_of_eq (intersection_preimage f U t).symm)).toAddMonoidHom.comp
      (sectionMap f β (intersection U t))

theorem tupleSectionMap_bijective {k : ℕ} (t : Fin k → J)
    (h : Function.Bijective (β.app (intersection U t))) :
    Function.Bijective (tupleSectionMap f β U t) :=
  (restrictEquiv N (le_of_eq (intersection_preimage f U t))
    (le_of_eq (intersection_preimage f U t).symm)).bijective.comp
      (sectionMap_bijective f β _ h)

theorem tupleSectionMap_injective {k : ℕ} (t : Fin k → J)
    (h : Function.Injective (β.app (intersection U t))) :
    Function.Injective (tupleSectionMap f β U t) :=
  (restrictEquiv N (le_of_eq (intersection_preimage f U t))
    (le_of_eq (intersection_preimage f U t).symm)).injective.comp
      (sectionMap_injective f β _ h)

theorem tupleSectionMap_face {k : ℕ} (t : Fin (k+2) → J) (j : Fin (k+2))
    (b : schemeFreeOpen_Approximation_PushforwardSectionComparison X (intersection U (t ∘ j.succAbove)) ⟶ M) :
    tupleSectionMap f β U t (restrictHom X.ringCatSheaf (faceLE U t j) b) =
      restrictHom Y.ringCatSheaf (faceLE (fun i => f ⁻¹ᵁ U i) t j)
        (tupleSectionMap f β U (t ∘ j.succAbove) b) := by
  change restrictHom Y.ringCatSheaf _
      (sectionMap f β _ (restrictHom X.ringCatSheaf _ b)) =
    restrictHom Y.ringCatSheaf _
      (restrictHom Y.ringCatSheaf _ (sectionMap f β _ b))
  erw [sectionMap_restrict, restrictHom_restrictHom, restrictHom_restrictHom]

def comparison
    (hvertex : ∀ t : Fin 1 → J, Function.Bijective (β.app (intersection U t)))
    (hpair : ∀ t : Fin 2 → J, Function.Injective (β.app (intersection U t))) :
    SectionComparison U (fun i => f ⁻¹ᵁ U i) M N where
  vertex t := AddEquiv.ofBijective (tupleSectionMap f β U t)
    (tupleSectionMap_bijective f β U t (hvertex t))
  pair t := tupleSectionMap f β U t
  triple t := tupleSectionMap f β U t
  pair_injective t := tupleSectionMap_injective f β U t (hpair t)
  pair_restrict t j b := tupleSectionMap_face f β U t j b
  triple_restrict t j b := tupleSectionMap_face f β U t j b

end
end PiExponent.GeometrySupport.PushforwardOpenSections

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.LocalAlgebra.TwistLocalSections ===
section
namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X : Scheme.{0}}

theorem moduleTwist_app_bijective (L : LineBundle X) (U : X.Opens)
    (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme)
    {M N : X.Modules} (β : M ⟶ N) (n : ℕ)
    (h : Function.Bijective (β.app U)) :
    Function.Bijective (((moduleTwistFunctor L n).map β).app U) := by
  let E := SheafOfModules.evaluation U.toScheme.ringCatSheaf (op (⊤ : U.toScheme.Opens))
  have he := NatIso.isIso_map_iff
    (Functor.isoWhiskerRight (moduleTwistRestrictFrame L U e n) E) β
  have hright : IsIso (((Scheme.Modules.restrictFunctor U.ι) ⋙ E).map β) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (β.app (U.ι ''ᵁ ⊤))
    exact U.ι_image_top.symm ▸ h
  have hleft := he.mpr hright
  have hb := ConcreteCategory.bijective_of_isIso
    ((((moduleTwistFunctor L n ⋙ Scheme.Modules.restrictFunctor U.ι) ⋙ E).map β))
  change Function.Bijective (((moduleTwistFunctor L n).map β).app (U.ι ''ᵁ ⊤)) at hb
  exact U.ι_image_top ▸ hb

end
end PiExponentSeshadri.Geometry

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.ExceptionalRecoveryTwist ===
section
namespace OAI

namespace PiExponent.GeometrySupport.ExceptionalRecoveryMap
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.IdealModule
variable {X Y : Scheme.{0}} (f : Y ⟶ X) [QuasiCompact f]
    (I : X.IdealSheafData) (E : LineBundle Y)
    (ι : E.sheaf ⟶ structureSheaf Y) (hE : PresentsPullbackIdeal I f E ι)

theorem twistedMap_app_bijective (A : LineBundle X) (n : ℕ) (U : X.Opens)
    (e : A.sheaf.restrict U.ι ≅ structureSheaf U.toScheme)
    (h : Function.Bijective ((ordinaryMap f I E ι hE n).app U)) :
    Function.Bijective ((twistedMap f I E ι hE A n).app U) := by
  let a := (ProjectionFormula.twistIso f (modulePow Y E.sheaf n) A n).symm ≪≫
    (Scheme.Modules.pushforward f).mapIso
      (moduleTwistPowerIso (A.pullback f) (modulePow Y E.sheaf n) n ≪≫
        (lineTensorPow E (A.pullback f) n).symm)
  let : IsIso ((SheafOfModules.evaluation X.ringCatSheaf (op U)).map a.hom) :=
    ((SheafOfModules.evaluation X.ringCatSheaf (op U)).mapIso a).isIso_hom
  have ha := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation X.ringCatSheaf (op U)).map a.hom)
  exact ha.comp (moduleTwist_app_bijective A U e (ordinaryMap f I E ι hE n) n h)

end
end PiExponent.GeometrySupport.ExceptionalRecoveryMap

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.FiniteReesComparison ===
section
namespace OAI

namespace PiExponent.GeometrySupport.ExceptionalRecoveryMap
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.IdealModule PiExponentSeshadri.Frames
open PiExponentSeshadri.ModuleFlasque
open CechHigher
variable {X Y : Scheme.{0}} (f : Y ⟶ X) [QuasiCompact f]
    (I : X.IdealSheafData) (E : LineBundle Y)
    (ι : E.sheaf ⟶ structureSheaf Y) (hE : PresentsPullbackIdeal I f E ι)

private theorem intersection_one {J : Type} (U : J → X.Opens) (t : Fin 1 → J) :
    intersection U t = U (t 0) := by
  apply le_antisymm (iInf_le _ 0)
  apply le_iInf
  intro i
  exact le_of_eq (congrArg (fun j => U (t j)) (Subsingleton.elim 0 i))

private theorem intersection_two {J : Type} (U : J → X.Opens) (t : Fin 2 → J) :
    intersection U t = U (t 0) ⊓ U (t 1) := by
  apply le_antisymm (le_inf (iInf_le _ 0) (iInf_le _ 1))
  apply le_iInf
  intro i
  fin_cases i
  · exact inf_le_left
  · exact inf_le_right

theorem eventual_comparison_of_affine_recovery [CompactSpace X] [X.IsSeparated]
    (A : LineBundle X)
    (hrecover : ∀ U : X.affineOpens, ∃ N, ∀ n, N ≤ n →
      Function.Bijective ((ordinaryMap f I E ι hE n).app U.1)) :
    ∃ k : ℕ, ∃ U : Fin k → X.affineOpens, (⨆ i, (U i).1) = ⊤ ∧
      ∃ N, ∀ n, N ≤ n → Nonempty
        (CechH1Transfer.SectionComparison (fun i => (U i).1)
          (fun i => f ⁻¹ᵁ (U i).1)
          ((moduleTwistFunctor A n).obj (closedModule (I^n)))
          ((E.tensor (A.pullback f)).pow n).sheaf) := by
  classical
  obtain ⟨k,U,hcover,hframe⟩ := A.finite_affine_frame_cover
  let V : Fin k → X.Opens := fun i => (U i).1
  have ha1 (t : Fin 1 → Fin k) : IsAffineOpen (intersection V t) :=
    (intersection_one V t).symm ▸ (U (t 0)).2
  have ha2 (t : Fin 2 → Fin k) : IsAffineOpen (intersection V t) :=
    (intersection_two V t).symm ▸ (U (t 0)).2.inf (U (t 1)).2
  choose Nv hv using fun t : Fin 1 → Fin k => hrecover ⟨intersection V t, ha1 t⟩
  choose Np hp using fun t : Fin 2 → Fin k => hrecover ⟨intersection V t, ha2 t⟩
  let Bv := Finset.univ.sup Nv
  let Bp := Finset.univ.sup Np
  refine ⟨k,U,hcover,Bv ⊔ Bp,?_⟩
  intro n hn
  let β := twistedMap f I E ι hE A n
  have hvn (t : Fin 1 → Fin k) : Function.Bijective (β.app (intersection V t)) := by
    exact twistedMap_app_bijective f I E ι hE A n (intersection V t)
      (restrictOpenFrame (iInf_le _ 0) (Classical.choice (hframe (t 0))))
      (hv t n ((Finset.le_sup (Finset.mem_univ t)).trans (le_sup_left.trans hn)))
  have hpn (t : Fin 2 → Fin k) : Function.Injective (β.app (intersection V t)) := by
    exact (twistedMap_app_bijective f I E ι hE A n (intersection V t)
      (restrictOpenFrame (iInf_le _ 0) (Classical.choice (hframe (t 0))))
      (hp t n ((Finset.le_sup (Finset.mem_univ t)).trans (le_sup_right.trans hn)))).injective
  exact ⟨PushforwardOpenSections.comparison f β V hvn hpn⟩

end
end PiExponent.GeometrySupport.ExceptionalRecoveryMap

end OAI
end

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.BlowupJetReesReduction ===
section
namespace OAI

namespace PiExponent.BlowupJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.GeometrySupport
variable {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]

theorem eventual_blowup_jetRestriction_surjective_of_affine_recovery
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p] [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (A : LineBundle X)
    (hample : LineBundle.IsAmple _ (blowupBundle I A))
    (hrecover : ∀ U : X.affineOpens, ∃ N, ∀ n, N ≤ n → Function.Bijective
      ((ExceptionalRecoveryMap.ordinaryMap (PiExponentSeshadri.BlowupGluing.projection I)
        I (PiExponentSeshadri.BlowupGluing.exceptionalLineBundle I)
        (PiExponentSeshadri.BlowupGluing.exceptionalInclusion I)
        (PiExponentSeshadri.BlowupGluing.exceptional_presents I) n).app U.1)) :
    ∃ N, ∀ n, N ≤ n → Function.Surjective (jetRestriction I A n) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : X.IsSeparated := ⟨by
    have h : IsSeparated (p ≫ terminal.from (Spec (CommRingCat.of R))) := inferInstance
    simpa only [terminal.comp_from] using h⟩
  obtain ⟨k,U,hcover,N,hN⟩ :=
    ExceptionalRecoveryMap.eventual_comparison_of_affine_recovery
      (PiExponentSeshadri.BlowupGluing.projection I) I
      (PiExponentSeshadri.BlowupGluing.exceptionalLineBundle I)
      (PiExponentSeshadri.BlowupGluing.exceptionalInclusion I)
      (PiExponentSeshadri.BlowupGluing.exceptional_presents I) A hrecover
  exact eventual_blowup_jetRestriction_surjective_of_section_comparison
    p I A hample (fun i => (U i).1) (fun i => (U i).2) hcover ⟨N,hN⟩

end
end PiExponent.BlowupJetSurjectivity

end OAI
end


namespace OAI.PiExponent.GlobalReesRecoveryComparison
private theorem eventually_ordinaryMap_app_bijective [Fact OAI.PiExponent.ReesRecoveryStatement]
    {X : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsLocallyNoetherian X]
    (I : X.IdealSheafData) (U : X.affineOpens) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      OAI.PiExponent.CanonicalRecoveryProperties.OrdinaryBijective
        (OAI.PiExponentSeshadri.BlowupGluing.projection I) I
        (OAI.PiExponentSeshadri.BlowupGluing.exceptionalLineBundle I)
        (OAI.PiExponentSeshadri.BlowupGluing.exceptionalInclusion I)
        (OAI.PiExponentSeshadri.BlowupGluing.exceptional_presents I) n U.1 :=
  (Fact.out (p := OAI.PiExponent.ReesRecoveryStatement)) I U
end OAI.PiExponent.GlobalReesRecoveryComparison

section
variable [Fact OAI.PiExponent.ReesRecoveryStatement]

-- === MOD: OAI.NumberTheory.PiExponent.Ampleness.BlowupJetSurjectivityComplete ===
section
namespace OAI

namespace PiExponent.BlowupJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]

theorem eventual_blowup_jetRestriction_surjective
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (I : X.IdealSheafData) (A : LineBundle X)
    (hample : LineBundle.IsAmple _ (blowupBundle I A)) :
    ∃ N, ∀ n, N ≤ n → Function.Surjective (jetRestriction I A n) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  exact eventual_blowup_jetRestriction_surjective_of_affine_recovery p I A hample
    (fun U => GlobalReesRecoveryComparison.eventually_ordinaryMap_app_bijective I U)

end
end PiExponent.BlowupJetSurjectivity

end OAI
end

end


theorem OMA.solution : OMA.R_arxiv_2208_13356_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hrees
  letI : Fact OAI.PiExponent.ReesRecoveryStatement := ⟨hrees⟩
  intro X R _ _ p _ I A hample
  exact OAI.PiExponent.BlowupJetSurjectivity.eventual_blowup_jetRestriction_surjective p I A hample
