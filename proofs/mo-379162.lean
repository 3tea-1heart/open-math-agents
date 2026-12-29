import OMAStatements.S_mo_379162

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory
open DerivedCategory.TStructure

namespace OMA.S_mo_379162

section

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
  [HasDerivedCategory.{1} C] [HasDerivedCategory.{1} D]

/-- 将等价的单位与余单位逐项作用于复形，再沿拟同构的局部化下降。 -/
private noncomputable def derivedEquiv (e : C ≌ D) [e.functor.Additive] [e.inverse.Additive] :
    DerivedCategory C ≌ DerivedCategory D := by
  let c := ComplexShape.up ℤ
  let E := e.mapHomologicalComplex c
  exact Localization.equivalence Q (HomologicalComplex.quasiIso C c)
    Q (HomologicalComplex.quasiIso D c)
    (e.functor.mapHomologicalComplex c ⋙ Q) e.functor.mapDerivedCategory
    (e.inverse.mapHomologicalComplex c ⋙ Q) e.inverse.mapDerivedCategory
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ e.inverse.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight E.unitIso.symm Q ≪≫ Functor.leftUnitor Q)
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ e.functor.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight E.counitIso Q ≪≫ Functor.leftUnitor Q)

/-- 在同一个上下界内取严格有界的代表复形，逐项作用后仍满足原来的界。 -/
private lemma mapBounded (F : C ⥤ D) [F.IsEquivalence] [F.Additive]
    (X : DerivedCategory C) (h : t.bounded X) :
    t.bounded (F.mapDerivedCategory.obj X) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  obtain ⟨K, h₁, h₂, ⟨i⟩⟩ := X.exists_iso_Q_obj_of_isGE_of_isLE a b
  let L : CochainComplex D ℤ := (F.mapHomologicalComplex (.up ℤ)).obj K
  have : L.IsStrictlyGE a := (K.isStrictlyGE_mapHomologicalComplex_obj_iff F a).2 h₁
  have : L.IsStrictlyLE b := (K.isStrictlyLE_mapHomologicalComplex_obj_iff F b).2 h₂
  let j : F.mapDerivedCategory.obj X ≅ Q.obj L :=
    F.mapDerivedCategory.mapIso i ≪≫ F.mapDerivedCategoryFactors.app K
  exact ⟨⟨a, t.isGE_of_iso j.symm a⟩, ⟨b, t.isLE_of_iso j.symm b⟩⟩

private lemma restrictEquiv (E : DerivedCategory C ≌ DerivedCategory D)
    [E.functor.CommShift ℤ] [E.functor.IsTriangulated]
    (h : ∀ X, t.bounded X → t.bounded (E.functor.obj X))
    (k : ∀ Y, t.bounded Y → t.bounded (E.inverse.obj Y)) :
    ∃ (B : DerivedCategory.Bounded C ≌ DerivedCategory.Bounded D)
      (_ : B.functor.CommShift ℤ), B.functor.IsTriangulated := by
  have eq : (t (C := D)).bounded.inverseImage E.functor = (t (C := C)).bounded := by
    ext X
    exact ⟨fun hx ↦ t.bounded.prop_of_iso (E.unitIso.app X).symm (k _ hx), h X⟩
  let F := (t (C := D)).bounded.lift ((t (C := C)).bounded.ι ⋙ E.functor)
    (fun X ↦ h X.obj X.property)
  exact ⟨E.congrFullSubcategory eq, (inferInstance : F.CommShift ℤ),
    (inferInstance : F.IsTriangulated)⟩

omit [HasDerivedCategory D] in
/-- 标准心由集中在零次的复形给出。 -/
private lemma heartComparison (e : C ≌ D) [e.inverse.Additive] :
    Nonempty ((t (C := C)).Heart D) := by
  refine ⟨{ ι := e.inverse ⋙ singleFunctor C 0
            essImage_eq_heart := ?_ }⟩
  rw [Functor.essImage_comp_of_essSurj]
  ext X
  constructor
  · rintro ⟨Y, ⟨i⟩⟩
    exact t.heart.prop_of_iso i ((t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩)
  · intro hx
    obtain ⟨hle, hge⟩ := (t.mem_heart_iff X).1 hx
    obtain ⟨Y, ⟨i⟩⟩ := X.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
    exact ⟨Y, ⟨i.symm⟩⟩

end

private lemma comparisonOfEquivalence {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [Preadditive C] [Abelian D] (e : C ≌ D) : DerivedComparison C D := by
  let : HasFiniteProducts C := ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  let : Abelian C := abelianOfEquivalence e.functor
  let := HasDerivedCategory.standard C
  let := HasDerivedCategory.standard D
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let E := derivedEquiv e
  let : E.functor.CommShift ℤ := (inferInstance : e.functor.mapDerivedCategory.CommShift ℤ)
  have : E.functor.IsTriangulated := (inferInstance : e.functor.mapDerivedCategory.IsTriangulated)
  exact ⟨inferInstance, restrictEquiv E (mapBounded e.functor) (mapBounded e.inverse),
    heartComparison e⟩

end OMA.S_mo_379162

open OMA.S_mo_379162

theorem OMA.solution : type_of% @OMA.S_mo_379162.main := by
  intro R
  let e : QCoh R ≌ ModuleCat.{0} R := (tildeEquiv (R := R)).symm
  refine ⟨comparisonOfEquivalence e, ?_⟩
  intro hR
  have : (ModuleCat.isFG.{0} R).IsClosedUnderIsomorphisms :=
    ⟨fun i h ↦ (Module.Finite.equiv_iff i.toLinearEquiv).1 h⟩
  let e' : Coh R ≌ FGModuleCat.{0} R :=
    e.congrFullSubcategory (Q := ModuleCat.isFG.{0} R) rfl
  exact comparisonOfEquivalence e'
