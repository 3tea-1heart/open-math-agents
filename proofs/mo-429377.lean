import OMAStatements.S_mo_429377
import Mathlib

namespace Aux429377
open OMA.S_mo_429377 CategoryTheory Limits Opposite
universe u w w'

section
variable {C₀ : Type u} [SmallCategory C₀] {C : Type w} [Category.{u} C]

instance : (Ind.yoneda (C := C₀)).IsDense := ⟨fun X => ⟨isColimitOfReflects (Ind.inclusion C₀) (IsColimit.ofIsoColimit
  (((denseAtYoneda _).ofNatIso Ind.yonedaCompInclusion.symm).whiskerEquivalence
    (CostructuredArrow.post _ _ X).asEquivalence) (Cocone.ext (Iso.refl _) fun _ => ((Ind.inclusion C₀).congr_map (Category.id_comp _)).symm))⟩⟩

instance (F : Ind C₀ ⥤ C) [PreservesFilteredColimitsOfSize.{u, u} F] : F.IsLeftKanExtension (𝟙 (Ind.yoneda ⋙ F)) :=
  Functor.LeftExtension.IsPointwiseLeftKanExtension.isLeftKanExtension (E := .mk F (𝟙 _)) fun X =>
    (isColimitOfPreserves F (Ind.yoneda.denseAt X)).ofIsoColimit (Cocone.ext (Iso.refl _) fun _ => (Category.comp_id _).trans ((F.congr_map (Category.id_comp _)).trans (Category.id_comp _).symm))

instance : PreservesFilteredColimitsOfSize.{u, u} (Ind.inclusion C₀) := ⟨fun _ _ _ => inferInstance⟩
end

section
variable {E : Type w} [Category.{u} E] {C : Type w'} [Category.{u} C] {L : E ⥤ C} {R : C ⥤ E} (adj : L ⊣ R)

include adj in
lemma of_section (hE : CompactlyAssembled.{u} E) (s : C ⥤ E) (hs : PreservesFilteredColimitsOfSize.{u, u} s) (e : s ⋙ L ≅ 𝟭 C) : CompactlyAssembled.{u} C := by
  obtain ⟨C₀, _, j, p, _, _, ⟨i⟩⟩ := hE
  have := adj.isLeftAdjoint
  exact ⟨C₀, _, s ⋙ j, p ⋙ L, inferInstance, inferInstance, ⟨Functor.isoWhiskerLeft s (Functor.isoWhiskerRight i L) ≪≫ e⟩⟩

include adj in
lemma crit [HasColimitsOfSize.{u, u} E] [R.Full] [R.Faithful] (hE : CompactlyAssembled.{u} E) :
    CompactlyAssembled.{u} C ↔ ∃ s : C ⥤ E, PreservesFilteredColimitsOfSize.{u, u} s ∧ Nonempty (s ⋙ L ≅ 𝟭 C) := by
  refine ⟨?_, fun ⟨s, hs, ⟨e⟩⟩ => of_section adj hE s hs e⟩
  rintro ⟨C₀, _, j, p, _, _, ⟨i⟩⟩
  have := adj.isLeftAdjoint
  let g := Ind.yoneda ⋙ p ⋙ R
  let q := Ind.inclusion C₀ ⋙ uliftYoneda.{u}.leftKanExtension g
  let e : Ind.yoneda ⋙ q ≅ g := Functor.isoWhiskerRight (Ind.yonedaCompInclusion ≪≫ uliftYonedaIsoYoneda.symm) _ ≪≫
    Presheaf.isExtensionAlongULiftYoneda g
  exact ⟨j ⋙ q, inferInstance, ⟨Functor.isoWhiskerLeft j (Functor.leftKanExtensionUniqueOfIso (q ⋙ L) (𝟙 _)
    (Functor.isoWhiskerRight e L ≪≫ Functor.isoWhiskerLeft (Ind.yoneda ⋙ p) (asIso adj.counit)) p (𝟙 (Ind.yoneda ⋙ p))) ≪≫ i⟩⟩
end

section
variable (E : Type w) [Category.{u} E] [IsLocallyFinitelyPresentable.{u} E]

lemma lfp : CompactlyAssembled.{u} E := by
  let P := ObjectProperty.isFinitelyPresentable.{u} E
  let C₀ := SmallModel.{u} P.FullSubcategory
  let ι : C₀ ⥤ E := (equivSmallModel.{u} P.FullSubcategory).inverse ⋙ P.ι
  let N := Presheaf.restrictedULiftYoneda.{u} ι
  have : PreservesFilteredColimitsOfSize.{u, u} N := ⟨fun J _ _ =>
    preservesColimitsOfShape_of_evaluation _ _ fun c => by
      have : IsFinitelyPresentable.{u} (ι.obj c.unop) := ((equivSmallModel P.FullSubcategory).inverse.obj _).2
      exact inferInstanceAs (PreservesColimitsOfShape J (coyoneda.obj (op (ι.obj c.unop)) ⋙ uliftFunctor.{u}))⟩
  have h (X) : IsIndObject (N.obj X) := .mk <| .ofCocone _ <| (IsColimit.precomposeInvEquiv (Functor.isoWhiskerLeft (CostructuredArrow.proj ι X)
    ((Functor.FullyFaithful.ofFullyFaithful ι).compUliftYonedaCompWhiskeringLeft ≪≫ uliftYonedaIsoYoneda)) _).symm (isColimitOfPreserves N (ι.denseAt X))
  let j := ObjectProperty.lift _ _ h ⋙ (Ind.equivalence C₀).inverse
  let e : j ⋙ Ind.inclusion C₀ ≅ N := Functor.isoWhiskerLeft (ObjectProperty.lift _ _ h)
    (Functor.isoWhiskerRight (Ind.equivalence C₀).counitIso (ObjectProperty.ι _))
  have : PreservesFilteredColimitsOfSize.{u, u} j := ⟨fun J _ _ =>
    have := preservesColimitsOfShape_of_natIso (J := J) e.symm
    preservesColimitsOfShape_of_reflects_of_preserves j (Ind.inclusion C₀)⟩
  exact ⟨C₀, _, j, Ind.inclusion C₀ ⋙ uliftYoneda.{u}.leftKanExtension ι, this, inferInstance,
    ⟨Functor.isoWhiskerRight e _ ≪≫ asIso (Presheaf.uliftYonedaAdjunction _ (uliftYoneda.leftKanExtensionUnit ι)).counit⟩⟩
end

/-- strictly smaller points -/
def sI : I ⥤ (Iᵒᵖ ⥤ Type) where
  obj x :=
    { obj := fun d => PLift (d.unop < x)
      map := fun f => ↾ fun h => ⟨f.unop.le.trans_lt h.down⟩ }
  map f := { app := fun _ => ↾ fun h => ⟨h.down.trans_le f.le⟩ }

lemma sI_pres : PreservesFilteredColimitsOfSize.{0, 0} sI := ⟨fun J _ _ => by
  refine preservesColimitsOfShape_of_evaluation _ _ fun d => ⟨⟨fun hc => ⟨?_⟩⟩⟩
  apply Types.FilteredColimit.isColimitOf
  · rintro ⟨t⟩
    by_contra! h
    exact (hc.desc ⟨d.unop, { app := fun j => homOfLE (not_lt.1 fun a => h j ⟨a⟩ rfl) }⟩).le.not_gt t
  · exact fun i j _ _ _ => ⟨_, IsFiltered.leftToMax i j, IsFiltered.rightToMax i j, rfl⟩⟩

noncomputable def aI : (uliftYoneda.{0} (C := I)).leftKanExtension (𝟭 I) ⊣ uliftYoneda.{0} :=
  Presheaf.uliftYonedaAdjunction.{0} _ (uliftYoneda.leftKanExtensionUnit _)

lemma I_ca : CompactlyAssembled.{0} I :=
  of_section aI (lfp _) sI sI_pres <| NatIso.ofComponents fun x => eqToIso <|
    le_antisymm ((aI.homEquiv (sI.obj x) x).symm { app := fun _ => ↾ fun h => ⟨homOfLE h.down.le⟩ }).le
      (le_of_forall_lt_imp_le_of_dense fun d hd => ((aI.unit.app (sI.obj x)).app (op d) ⟨hd⟩).down.le)

lemma I_fp (x : I) (_ : IsFinitelyPresentable.{0} x) : x = 0 := by
  by_contra h0
  have : Nonempty (Set.Iio x) := ⟨⟨0, bot_lt_iff_ne_bot.2 h0⟩⟩
  have h : IsLUB (Set.range (Subtype.val : Set.Iio x → I)) x := Subtype.range_coe ▸ isLUB_Iio
  obtain ⟨j, g, -⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (Preorder.colimitCoconeOfIsLUB (Subtype.mono_coe (· ∈ Set.Iio x)).functor h).isColimit (𝟙 x)
  exact g.le.not_gt j.2

lemma I_not : ¬ IsFinitelyAccessibleCategory.{0} I := fun _ =>
  (((ObjectProperty.isFinitelyPresentable.{0} I).ι.denseAt 1).desc
    ⟨0, { app := fun j => homOfLE (I_fp _ j.left.2).le }⟩).le.not_gt zero_lt_one
end Aux429377

open OMA.S_mo_429377 Aux429377 CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_429377.main := by
  exact ⟨fun E _ _ C _ L R adj _ _ => crit adj, fun E _ _ => lfp E, fun D _ C _ L R adj _ _ =>
    ⟨crit adj (lfp _), fun h => of_section adj (lfp _) L.leftAdjoint inferInstance
      ((((Adjunction.ofIsRightAdjoint L).comp adj).ofNatIsoRight (asIso adj.counit)).leftAdjointUniq Adjunction.id),
      fun h => of_section adj (lfp _) R h (asIso adj.counit)⟩,
    ⟨I, inferInstance, _, uliftYoneda, aI, inferInstance, inferInstance⟩, I_ca, I_fp, I_not⟩
