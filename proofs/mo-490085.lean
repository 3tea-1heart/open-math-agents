import OMAStatements.S_mo_490085

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor DerivedCategory

section

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
  [HasDerivedCategory.{1} C] [HasDerivedCategory.{1} D]

-- 在每一项上施加伴随的单位和余单位。自然性恰好给出与微分的相容性。
private noncomputable def cochainAdjunction
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (a : F ⊣ G) :
    F.mapHomologicalComplex (.up ℤ) ⊣ G.mapHomologicalComplex (.up ℤ) where
  unit :=
    { app := fun X =>
        { f := fun i => a.unit.app (X.X i)
          comm' := fun i j _ => (a.unit.naturality (X.d i j)).symm }
      naturality := fun _ _ f => by
        ext i
        exact a.unit.naturality (f.f i) }
  counit :=
    { app := fun Y =>
        { f := fun i => a.counit.app (Y.X i)
          comm' := fun i j _ => (a.counit.naturality (Y.d i j)).symm }
      naturality := fun _ _ f => by
        ext i
        exact a.counit.naturality (f.f i) }
  left_triangle_components X := by
    ext i
    exact a.left_triangle_components (X.X i)
  right_triangle_components Y := by
    ext i
    exact a.right_triangle_components (Y.X i)

-- 两个函子都正合，故上述伴随可沿拟同构的局部化下降。
private noncomputable def derivedAdjunction
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (a : F ⊣ G) :
    F.mapDerivedCategory ⊣ G.mapDerivedCategory := by
  letI : CatCommSq (F.mapHomologicalComplex (.up ℤ)) Q Q F.mapDerivedCategory :=
    ⟨F.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (G.mapHomologicalComplex (.up ℤ)) Q Q G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors.symm⟩
  exact (cochainAdjunction a).localization Q (HomologicalComplex.quasiIso C (.up ℤ))
    Q (HomologicalComplex.quasiIso D (.up ℤ)) F.mapDerivedCategory G.mapDerivedCategory

-- 先在 n 前后三项组成的短复形上比较，再用局部化的全忠实预合成提升自然同构。
private noncomputable def cohomologyComparison (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (n : ℤ) :
    F.mapDerivedCategory ⋙ homologyFunctor D n ≅ homologyFunctor C n ⋙ F := by
  let e : F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n ≅
      HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F :=
    isoWhiskerLeft (HomologicalComplex.shortComplexFunctor C (.up ℤ) n)
      (ShortComplex.homologyFunctorIso F)
  apply (Localization.fullyFaithfulWhiskeringLeft Q
    (HomologicalComplex.quasiIso C (.up ℤ)) D).preimageIso
  exact isoWhiskerRight F.mapDerivedCategoryFactors (homologyFunctor D n) ≪≫
    isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ)) (homologyFunctorFactors D n) ≪≫
    e ≪≫ isoWhiskerRight (homologyFunctorFactors C n).symm F

end

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_490085.main := by
  intro A _ _ _ U Γ
  refine ⟨fun n => ⟨cohomologyComparison U n⟩, ?_, ?_, ?_⟩
  · exact ⟨isoWhiskerLeft (singleFunctor (ModuleCat A) 0) (cohomologyComparison U 0) ≪≫
      isoWhiskerRight (singleFunctorCompHomologyFunctorIso (ModuleCat A) 0) U ≪≫ U.leftUnitor⟩
  · intro M n hn
    let X := (singleFunctor (ModuleCat A) 0).obj M
    have hz : IsZero ((homologyFunctor (ModuleCat A) n).obj X) := by
      rcases lt_or_gt_of_ne hn with h | h
      · exact isZero_of_isGE X 0 n h
      · exact isZero_of_isLE X 0 n h
    exact (U.map_isZero hz).of_iso ((cohomologyComparison U n).app X)
  · intro hflat
    let V := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
    let E := ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℤ A)
    let F := V.inv ⋙ E
    have a : F ⊣ U :=
      V.asEquivalence.symm.toAdjunction.comp (ModuleCat.extendRestrictScalarsAdj (algebraMap ℤ A))
    have : PreservesFiniteLimits E := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
    have : F.IsLeftAdjoint := a.isLeftAdjoint
    have : F.Additive := F.additive_of_preserves_binary_products
    exact ⟨F.mapDerivedCategory, ⟨derivedAdjunction a⟩, fun n => ⟨cohomologyComparison F n⟩⟩
