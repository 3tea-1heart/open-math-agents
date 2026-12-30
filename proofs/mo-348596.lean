import OMAStatements.S_mo_348596

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory DerivedCategory.TStructure

namespace OMA.Mo348596

-- 满三角函子若反映零对象，则可通过提升分裂态射证明它忠实。
private lemma faithful_of_full
    {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
    [Preadditive C] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D]
    (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated] [G.Full]
    (detect : ∀ Z, IsZero (G.obj Z) → IsZero Z) : G.Faithful := by
  have reflect {X Y : C} (f : X ⟶ Y) (hf : IsIso (G.map f)) : IsIso f := by
    obtain ⟨Z, g, h, H⟩ := distinguished_cocone_triangle f
    exact (Triangle.isZero₃_iff_isIso₁ _ H).mp
      (detect Z (Triangle.isZero₃_of_isIso₁ _ (G.map_distinguished _ H) hf))
  have ker {X Y : C} (f : X ⟶ Y) (hf : G.map f = 0) : f = 0 := by
    obtain ⟨Z, g, h, H⟩ := distinguished_cocone_triangle f
    obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ (G.map_distinguished _ H) (𝟙 (G.obj Y))
      (by change G.map f ≫ 𝟙 _ = 0; rw [hf, zero_comp])
    change 𝟙 (G.obj Y) = G.map g ≫ r at hr
    obtain ⟨s, hs⟩ := G.map_surjective (X := Z) (Y := Y) r
    have : IsIso (g ≫ s) := reflect _ (by rw [G.map_comp, hs, ← hr]; infer_instance)
    have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ H
    rw [← cancel_mono (g ≫ s), ← Category.assoc, hfg, zero_comp, zero_comp]
  constructor
  intro X Y f g h
  exact sub_eq_zero.mp (ker (f - g) (by rw [G.map_sub, h, sub_self]))

variable {A B : Type 1} [Category.{0} A] [Category.{0} B] [Abelian A] [Abelian B]
  [HasDerivedCategory.{1} A] [HasDerivedCategory.{1} B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

-- 用复形代表元计算正合函子作用后的上同调。
private noncomputable def comparisonIso (X : DerivedCategory A) (i : ℤ) :
    (homologyFunctor B i).obj (F.mapDerivedCategory.obj X) ≅
      F.obj ((homologyFunctor A i).obj X) := by
  let K := Q.objPreimage X
  let e : Q.obj K ≅ X := Q.objObjPreimageIso X
  exact (homologyFunctor B i).mapIso
      (F.mapDerivedCategory.mapIso e.symm ≪≫ F.mapDerivedCategoryFactors.app K) ≪≫
    (homologyFunctorFactors B i).app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≪≫
    (K.sc i).mapHomologyIso F ≪≫
    F.mapIso ((homologyFunctorFactors A i).symm.app K ≪≫ (homologyFunctor A i).mapIso e)

private lemma detectsZero [F.Faithful] (X : Bounded A)
    (h : IsZero (F.mapDerivedCategory.obj X.obj)) : IsZero X := by
  have hz (i : ℤ) : IsZero ((homologyFunctor A i).obj X.obj) := by
    have hh : IsZero (F.obj ((homologyFunctor A i).obj X.obj)) :=
      ((homologyFunctor B i).map_isZero h).of_iso (comparisonIso F X.obj i).symm
    rw [IsZero.iff_id_eq_zero]
    apply F.map_injective
    exact hh.eq_of_src _ _
  have : X.obj.IsLE 0 := (DerivedCategory.isLE_iff _ _).mpr fun i _ => hz i
  have : X.obj.IsGE 1 := (DerivedCategory.isGE_iff _ _).mpr fun i _ => hz i
  exact IsZero.of_full_of_faithful_of_isZero Bounded.ι X (t.isZero X.obj 0 1)

private lemma mapsBounded (X : Bounded A) :
    t.bounded (F.mapDerivedCategory.obj X.obj) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := X.property
  refine ⟨⟨a, (DerivedCategory.isGE_iff _ _).mpr ?_⟩,
    ⟨b, (DerivedCategory.isLE_iff _ _).mpr ?_⟩⟩
  · intro i hi
    exact (F.map_isZero (X.obj.isZero_of_isGE a i hi)).of_iso (comparisonIso F X.obj i)
  · intro i hi
    exact (F.map_isZero (X.obj.isZero_of_isLE b i hi)).of_iso (comparisonIso F X.obj i)

section Devissage

variable (P : ObjectProperty (DerivedCategory B)) [P.IsClosedUnderIsomorphisms]

-- 只有一阶上同调时，确定集中在该阶的对象正是那一阶的上同调。
private lemma pure_mem (X : DerivedCategory B) (i : ℤ) [X.IsGE i] [X.IsLE i]
    (h : P ((singleFunctor B i).obj ((homologyFunctor B i).obj X))) : P X := by
  obtain ⟨Y, ⟨e⟩⟩ := X.exists_iso_singleFunctor_obj_of_isGE_of_isLE i
  let j : (homologyFunctor B i).obj X ≅ Y :=
    (homologyFunctor B i).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso B i).app Y
  exact P.prop_of_iso ((singleFunctor B i).mapIso j ≪≫ e.symm) h

-- 在最高次下方截断。长正合列分别给出低次部分和最高次部分的上同调同构。
private lemma interval_mem [P.IsTriangulatedClosed₂] (a : ℤ) (n : ℕ)
    (X : DerivedCategory B) (ha : X.IsGE a) (hb : X.IsLE (a + n))
    (h : ∀ i : ℤ, a ≤ i → i ≤ a + n →
      P ((singleFunctor B i).obj ((homologyFunctor B i).obj X))) : P X := by
  induction n generalizing X with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hb h
    exact pure_mem P X a (h a le_rfl le_rfl)
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc] at hb h
    let b : ℤ := a + n
    obtain ⟨L, R, hl, hr, f, g, d, H⟩ := t.exists_triangle X b (b + 1) rfl
    have hL : L.IsLE b := ⟨hl⟩
    have hR : R.IsGE (b + 1) := ⟨hr⟩
    have low (i : ℤ) (hi : i ≤ b) : IsIso ((homologyFunctor B i).map f) := by
      have : Mono ((homologyFunctor B i).map f) :=
        (HomologySequence.mono_homologyMap_mor₁_iff _ H (i - 1) i (by omega)).mpr
          ((R.isZero_of_isGE (b + 1) (i - 1) (by omega)).eq_of_src _ _)
      have : Epi ((homologyFunctor B i).map f) :=
        (HomologySequence.epi_homologyMap_mor₁_iff _ H i).mpr
          ((R.isZero_of_isGE (b + 1) i (by omega)).eq_of_tgt _ _)
      exact isIso_of_mono_of_epi _
    have high (i : ℤ) (hi : b < i) : IsIso ((homologyFunctor B i).map g) := by
      have : Mono ((homologyFunctor B i).map g) :=
        (HomologySequence.mono_homologyMap_mor₂_iff _ H i).mpr
          ((L.isZero_of_isLE b i hi).eq_of_src _ _)
      have : Epi ((homologyFunctor B i).map g) :=
        (HomologySequence.epi_homologyMap_mor₂_iff _ H i (i + 1) rfl).mpr
          ((L.isZero_of_isLE b (i + 1) (by omega)).eq_of_tgt _ _)
      exact isIso_of_mono_of_epi _
    have hab : a ≤ b := by dsimp [b]; omega
    have hLa : L.IsGE a := (DerivedCategory.isGE_iff _ _).mpr (by
      intro i hi
      have := low i (by omega)
      exact (X.isZero_of_isGE a i hi).of_iso (asIso ((homologyFunctor B i).map f)))
    have hRb : R.IsLE (b + 1) := (DerivedCategory.isLE_iff _ _).mpr (by
      intro i hi
      have := high i (by omega)
      exact (X.isZero_of_isLE (b + 1) i hi).of_iso (asIso ((homologyFunctor B i).map g)).symm)
    refine P.ext_of_isTriangulatedClosed₂ _ H (ih L hLa hL ?_) (pure_mem P R (b + 1) ?_)
    · intro i hai hib
      have := low i hib
      exact P.prop_of_iso ((singleFunctor B i).mapIso
        (asIso ((homologyFunctor B i).map f)).symm) (h i hai (by omega))
    · have := high (b + 1) (by omega)
      exact P.prop_of_iso ((singleFunctor B (b + 1)).mapIso
        (asIso ((homologyFunctor B (b + 1)).map g))) (h (b + 1) (by omega) le_rfl)

end Devissage

private lemma inImage [(Bounded.ι ⋙ F.mapDerivedCategory).Full]
    (X : DerivedCategory B) (hb : t.bounded X)
    (h : ∀ i : ℤ, F.essImage ((homologyFunctor B i).obj X)) :
    (Bounded.ι ⋙ F.mapDerivedCategory).essImage X := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hb
  refine interval_mem _ a (b - a).toNat X ha (t.isLE_of_le X b _ (by omega)) ?_
  intro i _ _
  obtain ⟨Y, ⟨e⟩⟩ := h i
  let S : Bounded A := ⟨(singleFunctor A i).obj Y,
    ⟨⟨i, inferInstance⟩, ⟨i, inferInstance⟩⟩⟩
  exact ⟨S, ⟨(F.mapDerivedCategorySingleFunctor i).app Y ≪≫ (singleFunctor B i).mapIso e⟩⟩

end OMA.Mo348596

open OMA.Mo348596

theorem OMA.solution : type_of% @OMA.S_mo_348596.main := by
  intro A B _ _ _ _ _ _ F _ _ _ _ G P
  constructor
  · intro hG
    have hf : G.Faithful := faithful_of_full G (detectsZero F)
    have lands (X : Bounded A) : P (G.obj X) :=
      ⟨mapsBounded F X, fun i => ⟨_, ⟨(comparisonIso F X.obj i).symm⟩⟩⟩
    have hs : (P.lift G lands).EssSurj := by
      constructor
      intro Y
      obtain ⟨X, ⟨e⟩⟩ := inImage F Y.obj Y.property.1 Y.property.2
      exact ⟨X, ⟨P.isoMk e⟩⟩
    have : (P.lift G lands).IsEquivalence := { }
    exact ⟨(P.lift G lands).asEquivalence, ⟨P.liftCompιIso G lands⟩⟩
  · rintro ⟨E, ⟨e⟩⟩
    exact Functor.Full.of_iso e
