import OMAStatements.S_mo_381827

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian DerivedCategory

namespace OMA.S_mo_381827

noncomputable section

variable {C : Type*} [Category C] [Abelian C]

-- 在每个次数使用原伴随的单位和余单位，两个三角恒等式也逐次验证。
private def complexAdj {F G : C ⥤ C} [F.Additive] [G.Additive] (a : F ⊣ G) :
    F.mapHomologicalComplex (.up ℤ) ⊣ G.mapHomologicalComplex (.up ℤ) where
  unit := (Functor.mapHomologicalComplexIdIso C (.up ℤ)).inv ≫
    a.unit.mapHomologicalComplex (.up ℤ)
  counit := a.counit.mapHomologicalComplex (.up ℤ) ≫
    (Functor.mapHomologicalComplexIdIso C (.up ℤ)).hom
  left_triangle_components K := by
    apply HomologicalComplex.hom_ext
    intro i
    change F.map (𝟙 _ ≫ a.unit.app (K.X i)) ≫
      (a.counit.app (F.obj (K.X i)) ≫ 𝟙 _) = 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact a.left_triangle_components (K.X i)
  right_triangle_components K := by
    apply HomologicalComplex.hom_ext
    intro i
    change (𝟙 _ ≫ a.unit.app (G.obj (K.X i))) ≫
      G.map (a.counit.app (K.X i) ≫ 𝟙 _) = 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact a.right_triangle_components (K.X i)

variable [HasDerivedCategory C]

-- 正合性保证两边都能通过拟同构局部化。
private def derivedAdj {F G : C ⥤ C} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (a : F ⊣ G) :
    F.mapDerivedCategory ⊣ G.mapDerivedCategory := by
  letI : CatCommSq (F.mapHomologicalComplex (.up ℤ)) Q Q F.mapDerivedCategory :=
    ⟨F.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (G.mapHomologicalComplex (.up ℤ)) Q Q G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors.symm⟩
  exact (complexAdj a).localization Q (HomologicalComplex.quasiIso C (.up ℤ))
    Q (HomologicalComplex.quasiIso C (.up ℤ)) _ _

-- 即使不预设正合性，逐项作用的下降也决定了它在单次复形上的值。
private def onSingle (F : C ⥤ C) [F.PreservesZeroMorphisms]
    {T : DerivedCategory C ⥤ DerivedCategory C}
    (e : Q ⋙ T ≅ F.mapHomologicalComplex (.up ℤ) ⋙ Q) (n : ℤ) (X : C) :
    T.obj ((singleFunctor C n).obj X) ≅ (singleFunctor C n).obj (F.obj X) :=
  T.mapIso ((singleFunctorIsoCompQ C n).app X) ≪≫
    e.app ((CochainComplex.singleFunctor C n).obj X) ≪≫
    Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) n).app X) ≪≫
    ((singleFunctorIsoCompQ C n).app (F.obj X)).symm

-- 将伴随限制到次数 0 和 -1，得到 Ext¹(F X, Y) ≃ Ext¹(X, G Y)。
private theorem projective_image (F G : C ⥤ C)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    {T H : DerivedCategory C ⥤ DerivedCategory C} (a : T ⊣ H)
    (e : Q ⋙ T ≅ F.mapHomologicalComplex (.up ℤ) ⋙ Q)
    (d : Q ⋙ H ≅ G.mapHomologicalComplex (.up ℤ) ⋙ Q)
    (X : C) [Projective X] : Projective (F.obj X) := by
  let := HasExt.standard C
  apply projective_iff_subsingleton_ext_one.mpr
  intro Y
  let s := (singleFunctors C).shiftIso 1 (-1) 0 (by simp)
  let equiv : Ext (F.obj X) Y 1 ≃ Ext X (G.obj Y) 1 :=
    calc
      Ext (F.obj X) Y 1 ≃ ((singleFunctor C 0).obj (F.obj X) ⟶
          ((singleFunctor C 0).obj Y)⟦(1 : ℤ)⟧) := Ext.homEquiv
      _ ≃ (T.obj ((singleFunctor C 0).obj X) ⟶ (singleFunctor C (-1)).obj Y) :=
        Iso.homCongr (onSingle F e 0 X).symm (s.app Y)
      _ ≃ ((singleFunctor C 0).obj X ⟶ H.obj ((singleFunctor C (-1)).obj Y)) :=
        a.homEquiv _ _
      _ ≃ ((singleFunctor C 0).obj X ⟶ ((singleFunctor C 0).obj (G.obj Y))⟦(1 : ℤ)⟧) :=
        (onSingle G d (-1) Y ≪≫ (s.app (G.obj Y)).symm).homToEquiv
      _ ≃ Ext X (G.obj Y) 1 := Ext.homEquiv.symm
  have : Subsingleton (Ext X (G.obj Y) 1) := Ext.subsingleton_of_projective X _ 0
  exact equiv.subsingleton

variable {R : Type} [CommRing R]

private theorem hom_additive (P : ModuleCat.{0} R) : (ihom P).Additive :=
  inferInstanceAs (((linearCoyoneda R (ModuleCat.{0} R)).obj (Opposite.op P)).Additive)

private theorem hom_exact (P : ModuleCat.{0} R) [Projective P] :
    PreservesFiniteColimits (ihom P) := by
  have := hom_additive P
  have : (ihom P).PreservesEpimorphisms := by
    constructor
    intro A B f hf
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro g
    change P ⟶ B at g
    exact ⟨Projective.factorThru g f, Projective.factorThru_comp g f⟩
  have := Functor.preservesHomology_of_preservesEpis_and_kernels (ihom P)
  exact Functor.preservesFiniteColimits_of_preservesHomology _

end

end OMA.S_mo_381827

open OMA.S_mo_381827

theorem OMA.solution : type_of% @OMA.S_mo_381827.main := by
  intro R _ _ P
  constructor
  · intro hP
    have := hom_additive P
    have := hom_exact P
    refine ⟨(tensorLeft P).mapDerivedCategory, (ihom P).mapDerivedCategory,
      ⟨derivedAdj (ihom.adjunction P)⟩, ⟨(tensorLeft P).mapDerivedCategoryFactors⟩,
      ?_, ⟨(ihom P).mapDerivedCategoryFactors⟩⟩
    exact ⟨(tensorLeft P).mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (NatIso.mapHomologicalComplex
        (BraidedCategory.tensorLeftIsoTensorRight P) (.up ℤ)) Q⟩
  · rintro ⟨T, H, ⟨a⟩, ⟨e⟩, _, ⟨d⟩⟩
    have : Projective (𝟙_ (ModuleCat.{0} R)) :=
      inferInstanceAs (Projective (ModuleCat.of R R))
    exact Projective.of_iso (ρ_ P)
      (projective_image (tensorLeft P) (ihom P) a e d (𝟙_ (ModuleCat.{0} R)))
