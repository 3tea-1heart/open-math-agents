import OMAStatements.S_mo_402035

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace ZeroObject OMA.S_mo_402035

namespace Microlocal

variable {P : Type*} [TopologicalSpace P] {I : Type*} (p : I → P)
  {C : Type*} [Category* C] {D : Type*} [Category* D] (μ : I → C ⥤ D)

-- 开集的补集是闭的，故只须在取闭包之前检验消失性。
lemma invisible_iff (U : Opens P) (F : C) :
    invisible p μ U F ↔ ∀ i, p i ∈ U → IsZero ((μ i).obj F) := by
  constructor
  · intro h i hi
    by_contra hn
    exact h (subset_closure ⟨i, hn, rfl⟩) hi
  · intro h
    apply closure_minimal _ U.isOpen.isClosed_compl
    rintro _ ⟨i, hn, rfl⟩ hi
    exact hn (h i hi)

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [∀ i, (μ i).CommShift ℤ] [∀ i, (μ i).IsTriangulated]

lemma triangulated (U : Opens P) : (invisible p μ U).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, (invisible_iff p μ U _).2 fun i _ =>
    (μ i).map_isZero (isZero_zero C)⟩
  toIsStableUnderShift := ⟨fun n => ⟨fun F hF =>
    (invisible_iff p μ U (F⟦n⟧)).2 fun i hi =>
      ((shiftFunctor D n).map_isZero ((invisible_iff p μ U F).1 hF i hi)).of_iso
        (((μ i).commShiftIso n).app F)⟩⟩
  ext₂' T hT h₁ h₃ := (invisible p μ U).le_isoClosure _ <|
    (invisible_iff p μ U _).2 fun i hi =>
      Triangle.isZero₂_of_isZero₁₃ _ ((μ i).map_distinguished T hT)
        ((invisible_iff p μ U _).1 h₁ i hi) ((invisible_iff p μ U _).1 h₃ i hi)

-- 正合检验把锥送到锥，故分母正好是所有相关检验都送到同构的态射。
lemma denominator_iff (U : Opens P) {F G : C} (f : F ⟶ G) :
    (invisible p μ U).trW f ↔ ∀ i, p i ∈ U → IsIso ((μ i).map f) := by
  constructor
  · rintro ⟨Z, g, h, ht, hz⟩ i hi
    exact (Triangle.isZero₃_iff_isIso₁ _ ((μ i).map_distinguished _ ht)).1
      ((invisible_iff p μ U Z).1 hz i hi)
  · intro hf
    obtain ⟨Z, g, h, ht⟩ := distinguished_cocone_triangle f
    refine ⟨Z, g, h, ht, (invisible_iff p μ U Z).2 ?_⟩
    intro i hi
    exact (Triangle.isZero₃_iff_isIso₁ _ ((μ i).map_distinguished _ ht)).2 (hf i hi)

lemma map_iff (U : Opens P) {F G : C} (f : F ⟶ G) :
    IsIso ((invisible p μ U).trW.Q.map f) ↔ ∀ i, p i ∈ U → IsIso ((μ i).map f) := by
  constructor
  · intro hf i hi
    have hμ : (invisible p μ U).trW.IsInvertedBy (μ i) :=
      fun _ _ g hg => (denominator_iff p μ U g).1 hg i hi
    rw [← Localization.Construction.fac (μ i) hμ, Functor.comp_map]
    infer_instance
  · intro h
    exact (invisible p μ U).trW.Q_inverts f ((denominator_iff p μ U f).2 h)

variable [IsTriangulated C]

-- 对零自态射应用同构判据，得到商函子的核。
lemma zero_iff (U : Opens P) (F : C) :
    IsZero ((invisible p μ U).trW.Q.obj F) ↔ invisible p μ U F := by
  have := triangulated p μ U
  rw [invisible_iff]
  constructor
  · intro h i hi
    have e := (map_iff p μ U (0 : F ⟶ F)).1 (h.isIso h _) i hi
    rw [Functor.map_zero] at e
    exact ((isIsoZero_iff_source_target_isZero _ _).1 e).1
  · intro h
    have e := (map_iff p μ U (0 : F ⟶ F)).2 fun i hi => (h i hi).isIso (h i hi) _
    rw [Functor.map_zero] at e
    exact ((isIsoZero_iff_source_target_isZero _ _).1 e).1

end Microlocal

-- 将原范畴上的联合检测提升到商范畴的任意态射。左分式的分母已经可逆，
-- 所以只需检测分子。
private lemma detect_fractions {C : Type*} [Category* C] (W : MorphismProperty C)
    [W.HasLeftCalculusOfFractions] {J : Type*} (B : J → MorphismProperty C)
    (R : ∀ j, W.Localization ⥤ (B j).Localization)
    (fac : ∀ j, W.Q ⋙ R j = (B j).Q)
    (detect : ∀ {F G : C} (f : F ⟶ G), (∀ j, IsIso ((B j).Q.map f)) → IsIso (W.Q.map f))
    (X Y : W.Localization) (a : X ⟶ Y) :
    IsIso a ↔ ∀ j, IsIso ((R j).map a) := by
  constructor
  · intro ha j
    infer_instance
  · suffices ∀ (F G : C) (b : W.Q.obj F ⟶ W.Q.obj G),
        (∀ j, IsIso ((R j).map b)) → IsIso b by
      obtain ⟨F, rfl⟩ := (Localization.Construction.objEquiv W).surjective X
      obtain ⟨G, rfl⟩ := (Localization.Construction.objEquiv W).surjective Y
      exact this F G a
    intro F G b hb
    obtain ⟨z, hz⟩ := Localization.exists_leftFraction W.Q W b
    have eq : b ≫ W.Q.map z.s = W.Q.map z.f := by rw [hz, z.map_comp_map_s]
    have hs : IsIso (W.Q.map z.s) := W.Q_inverts _ z.hs
    rw [← isIso_comp_right_iff b (W.Q.map z.s), eq]
    apply detect
    intro j
    rw [← fac j, Functor.comp_map, ← eq, Functor.map_comp]
    exact IsIso.comp_isIso' (hb j) inferInstance

open Microlocal

theorem OMA.solution : type_of% @OMA.S_mo_402035.main := by
  intro P _ I p C _ _ _ _ _ _ _ D _ _ _ _ _ _ μ _ _ W
  refine ⟨triangulated p μ, fun U _ _ f => map_iff p μ U f, ?_, ?_⟩
  · intro F x
    constructor
    · intro hx U hxU hz
      exact (zero_iff p μ U F).1 hz hx hxU
    · intro h
      by_contra hx
      let U : Opens P := ⟨(microsupport p μ F)ᶜ, isClosed_closure.isOpen_compl⟩
      exact h U hx ((zero_iff p μ U F).2 fun _ hy hny => hny hy)
  · have invert (U V : Opens P) (h : V ≤ U) : (W U).IsInvertedBy (W V).Q := by
      intro F G f hf
      exact (map_iff p μ V f).2 fun i hi => (denominator_iff p μ U f).1 hf i (h hi)
    let res := fun (U V : Opens P) (h : V ≤ U) =>
      Localization.Construction.lift (W V).Q (invert U V h)
    have fac (U V : Opens P) (h : V ≤ U) : (W U).Q ⋙ res U V h = (W V).Q :=
      Localization.Construction.fac _ _
    refine ⟨res, fac, ?_, ?_, ?_⟩
    · intro U
      apply Localization.Construction.uniq
      exact fac U U le_rfl
    · intro U V B h k
      apply Localization.Construction.uniq
      rw [← Functor.assoc, fac U V h, fac V B k, fac U B (le_trans k h)]
    · intro J V X Y a
      have := triangulated p μ (iSup V)
      have : (W (iSup V)).HasLeftCalculusOfFractions := by
        unfold W
        infer_instance
      refine detect_fractions (W (iSup V)) (fun j => W (V j))
        (fun j => res _ _ (le_iSup V j)) (fun j => fac _ _ (le_iSup V j)) ?_ X Y a
      intro F G f hf
      apply (map_iff p μ (iSup V) f).2
      intro i hi
      obtain ⟨j, hj⟩ := Opens.mem_iSup.1 hi
      exact (map_iff p μ (V j) f).1 (hf j) i hj
