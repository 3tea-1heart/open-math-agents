import Mathlib

/-!
# Is there a simple counterexample to étale proper base change on the unbounded derived category?

Source: https://mathoverflow.net/questions/450420
Credit: @SirMacke

The question asks for a proper morphism `f : X ⟶ Y`, a morphism `g : Y' ⟶ Y` and a complex `F` of abelian sheaves
on the small étale site of `X`, with torsion cohomology sheaves and not in `D⁺(X_ét)`, such that the base change map
`g⁻¹ Rf_* F ⟶ Rf'_* g'⁻¹ F` is not an isomorphism in the unbounded derived category. Here `X' = X ×_Y Y'`, with
projections `g' : X' ⟶ X` and `f' : X' ⟶ Y'`. `main` says that such data exist. (The word "simple" in the title
is informal and is not formalized.) A proof that base change always holds for such `F` is a proof of `¬ main`.

Conventions:
* `AbSh X` is the category of sheaves of abelian groups on Mathlib's small étale site `X.smallEtaleTopology`.
* `f_*` is `F ↦ (V ↦ F (V ×_Y X))`, and `f⁻¹` is its left adjoint.
* The unbounded `Rf_*` is computed by K-injective resolutions (Spaltenstein): if `r : F ⟶ I` is a quasi-isomorphism
  with `I` K-injective, then `Rf_* F` is `f_* I`. The functor `g'⁻¹` is exact, so if `j : g'⁻¹ I ⟶ J` is a
  quasi-isomorphism with `J` K-injective, then `J` is a K-injective resolution of `g'⁻¹ F` and `Rf'_* g'⁻¹ F` is
  `f'_* J`. The base change map in the derived category is then represented by the map of complexes
  `g⁻¹ f_* I ⟶ f'_* g'⁻¹ I ⟶ f'_* J`, so it is an isomorphism iff this map is a quasi-isomorphism. This does not
  depend on the resolutions chosen, which always exist because `AbSh X` is a Grothendieck abelian category.
-/

open CategoryTheory Limits AlgebraicGeometry MorphismProperty

namespace OMA.S_mo_450420

noncomputable section

/-- Étale morphisms, as a property of morphisms of schemes. -/
abbrev etaleProperty : MorphismProperty Scheme.{0} := @Etale

/-- Base change `V ↦ V ×_Y X` along `f : X ⟶ Y`, as a functor between small étale sites. -/
def etaleBaseChange {X Y : Scheme.{0}} (f : X ⟶ Y) : Y.Etale ⥤ X.Etale := by
  change etaleProperty.Over ⊤ Y ⥤ etaleProperty.Over ⊤ X
  exact MorphismProperty.Over.pullback etaleProperty ⊤ f

instance {X Y : Scheme.{0}} (f : X ⟶ Y) : PreservesFiniteLimits (etaleBaseChange f) := by
  have h : PreservesFiniteLimits (etaleBaseChange f ⋙ Scheme.Etale.forget X) := by
    change PreservesFiniteLimits (Scheme.Etale.forget Y ⋙ CategoryTheory.Over.pullback f)
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves _ (Scheme.Etale.forget X)

instance {X Y : Scheme.{0}} (f : X ⟶ Y) : RepresentablyFlat (etaleBaseChange f) :=
  flat_of_preservesFiniteLimits _

/-- Base change is a continuous functor (a morphism of étale sites): it is flat and preserves covers. -/
instance {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (etaleBaseChange f).IsContinuous Y.smallEtaleTopology X.smallEtaleTopology := by
  rw [Functor.isContinuous_iff_coverPreserving]
  constructor
  intro U S hS
  obtain ⟨ι, Z, g, rfl⟩ := S.exists_eq_ofArrows
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hS
  rw [Sieve.ofArrows, ← Sieve.generate_map_eq_functorPushforward, Presieve.map_ofArrows]
  change Sieve.ofArrows _ _ ∈ _
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  ext p
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  have hp : (pullback.fst U.hom f) p ∈ ⋃ i, Set.range (g i).left := hS ▸ Set.mem_univ _
  simp only [Set.mem_iUnion, Set.mem_range] at hp
  obtain ⟨i, z, hz⟩ := hp
  have sq : IsPullback (pullback.fst (Z i).hom f) ((etaleBaseChange f).map (g i)).left
      (g i).left (pullback.fst U.hom f) := by
    have hw : (g i).left ≫ U.hom = (Z i).hom := CategoryTheory.Over.w _
    have h1 : ((etaleBaseChange f).map (g i)).left ≫ pullback.fst U.hom f =
        pullback.fst (Z i).hom f ≫ (g i).left := pullback.lift_fst _ _ _
    have h2 : ((etaleBaseChange f).map (g i)).left ≫ pullback.snd U.hom f =
        pullback.snd (Z i).hom f := pullback.lift_snd _ _ _
    refine IsPullback.of_bot (h₃₁ := f) (v₂₁ := pullback.snd U.hom f) (v₂₂ := U.hom)
      ?_ h1.symm (IsPullback.of_hasPullback U.hom f)
    have gen : ∀ a b, a = pullback.snd (Z i).hom f → b = (Z i).hom →
        IsPullback (pullback.fst (Z i).hom f) a b f := by
      rintro _ _ rfl rfl
      exact IsPullback.of_hasPullback _ _
    exact gen _ _ h2 hw
  obtain ⟨q, -, hq⟩ := Scheme.exists_preimage_of_isPullback sq z p hz
  exact ⟨i, q, hq⟩

/-- Sheaves of abelian groups on the small étale site of `X`. -/
abbrev AbSh (X : Scheme.{0}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{0}


/-- The direct image `f_*` of abelian étale sheaves: `(f_* F)(V) = F (V ×_Y X)`. -/
def pushforward {X Y : Scheme.{0}} (f : X ⟶ Y) : AbSh X ⥤ AbSh Y :=
  (etaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{0}
    Y.smallEtaleTopology X.smallEtaleTopology

instance {X Y : Scheme.{0}} (f : X ⟶ Y) : (pushforward f).Additive where
  map_add := rfl

instance {X Y : Scheme.{0}} (f : X ⟶ Y) : PreservesLimitsOfSize.{0, 0} (pushforward f) := by
  have : PreservesLimitsOfSize.{0, 0} (pushforward f ⋙ sheafToPresheaf _ _) :=
    inferInstanceAs (PreservesLimitsOfSize.{0, 0} (sheafToPresheaf _ _ ⋙
      (Functor.whiskeringLeft _ _ AddCommGrpCat.{0}).obj (etaleBaseChange f).op))
  exact preservesLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)

/-- `f_*` has a left adjoint, by the special adjoint functor theorem (after shrinking the hom types). -/
instance {X Y : Scheme.{0}} (f : X ⟶ Y) : (pushforward f).IsRightAdjoint := by
  have key : ∀ {C D : Type 1} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]
      [IsGrothendieckAbelian.{0} C] [IsGrothendieckAbelian.{0} D] (F : C ⥤ D)
      [PreservesLimitsOfSize.{0, 0} F], F.IsRightAdjoint := by
    intro C D _ _ _ _ _ _ F _
    let eC := ShrinkHoms.equivalence.{0} C
    let eD := ShrinkHoms.equivalence.{0} D
    have h : (eC.inverse ⋙ F ⋙ eD.functor).IsRightAdjoint :=
      isRightAdjoint_of_preservesLimits_of_isCoseparating.{0} (isCoseparator_coseparator _) _
    have h' : (eC.functor ⋙ (eC.inverse ⋙ F ⋙ eD.functor) ⋙ eD.inverse).IsRightAdjoint :=
      inferInstance
    have : ((eC.functor ⋙ eC.inverse) ⋙ F ⋙ eD.functor ⋙ eD.inverse).IsRightAdjoint := h'
    exact Functor.isRightAdjoint_of_iso
      (Functor.isoWhiskerRight eC.unitIso.symm (F ⋙ eD.functor ⋙ eD.inverse) ≪≫
        Functor.leftUnitor _ ≪≫ Functor.isoWhiskerLeft F eD.unitIso.symm ≪≫ Functor.rightUnitor _)
  exact key (pushforward f)

/-- The inverse image `f⁻¹` of abelian étale sheaves: the left adjoint of `f_*`. -/
def inverseImage {X Y : Scheme.{0}} (f : X ⟶ Y) : AbSh Y ⥤ AbSh X := (pushforward f).leftAdjoint

/-- The adjunction `f⁻¹ ⊣ f_*`. -/
def adj {X Y : Scheme.{0}} (f : X ⟶ Y) : inverseImage f ⊣ pushforward f :=
  Adjunction.ofIsRightAdjoint (pushforward f)

instance {X Y : Scheme.{0}} (f : X ⟶ Y) : (inverseImage f).Additive :=
  (adj f).left_adjoint_additive

variable {X Y Y' : Scheme.{0}} (f : X ⟶ Y) (g : Y' ⟶ Y)

/-- The two ways to base change an étale `Y`-scheme to `X ×_Y Y'` agree, since `g' ≫ f = f' ≫ g`. -/
def siteIso : etaleBaseChange f ⋙ etaleBaseChange (pullback.fst f g) ≅
    etaleBaseChange g ⋙ etaleBaseChange (pullback.snd f g) := by
  change MorphismProperty.Over.pullback etaleProperty ⊤ f ⋙
      MorphismProperty.Over.pullback etaleProperty ⊤ (pullback.fst f g) ≅
    MorphismProperty.Over.pullback etaleProperty ⊤ g ⋙
      MorphismProperty.Over.pullback etaleProperty ⊤ (pullback.snd f g)
  exact (MorphismProperty.Over.pullbackComp (pullback.fst f g) f).symm ≪≫
    MorphismProperty.Over.pullbackCongr pullback.condition ≪≫
    MorphismProperty.Over.pullbackComp (pullback.snd f g) g

/-- The isomorphism `f_* ∘ g'_* ≅ g_* ∘ f'_*`, both being the direct image along `X ×_Y Y' ⟶ Y`. -/
def pushIso : pushforward (pullback.fst f g) ⋙ pushforward f ≅
    pushforward (pullback.snd f g) ⋙ pushforward g :=
  haveI := Functor.isContinuous_comp (etaleBaseChange g) (etaleBaseChange (pullback.snd f g))
    Y.smallEtaleTopology Y'.smallEtaleTopology (pullback f g).smallEtaleTopology
  Functor.sheafPushforwardContinuousComp' (siteIso f g) _ _ _ _ ≪≫
    (Functor.sheafPushforwardContinuousComp _ _ _ _ _ _).symm

/-- The underived base change map `g⁻¹ f_* ⟶ f'_* g'⁻¹`: the mate of `f_* g'_* ≅ g_* f'_*` under the adjunctions
`g'⁻¹ ⊣ g'_*` and `g⁻¹ ⊣ g_*`. -/
def baseChange : pushforward f ⋙ inverseImage g ⟶
    inverseImage (pullback.fst f g) ⋙ pushforward (pullback.snd f g) :=
  (mateEquiv (adj (pullback.fst f g)) (adj g)).symm (pushIso f g).hom

/-- An abelian sheaf is torsion if every section is, locally for the étale topology, killed by a positive integer. -/
def IsTorsionSheaf {X : Scheme.{0}} (F : AbSh X) : Prop :=
  ∀ (U : X.Etale) (s : F.obj.obj (Opposite.op U)),
    ∃ S ∈ X.smallEtaleTopology U, ∀ ⦃V : X.Etale⦄ (i : V ⟶ U), S i →
      ∃ n : ℕ, 0 < n ∧ n • F.obj.map i.op s = 0

/-- There is a counterexample to proper base change for unbounded complexes with torsion cohomology sheaves:
`f` proper, `g` arbitrary, `F` with torsion cohomology sheaves and not in `D⁺`, `r : F ⟶ I` and `j : g'⁻¹ I ⟶ J`
K-injective resolutions, such that the derived base change map `g⁻¹ Rf_* F ⟶ Rf'_* g'⁻¹ F`, represented by
`g⁻¹ f_* I ⟶ f'_* g'⁻¹ I ⟶ f'_* J`, is not an isomorphism in the derived category. -/
theorem main :
    ∃ (X Y Y' : Scheme.{0}) (f : X ⟶ Y) (g : Y' ⟶ Y) (_ : IsProper f)
      (F I : CochainComplex (AbSh X) ℤ) (r : F ⟶ I)
      (J : CochainComplex (AbSh (pullback f g)) ℤ)
      (j : ((inverseImage (pullback.fst f g)).mapHomologicalComplex _).obj I ⟶ J),
      (∀ n : ℤ, IsTorsionSheaf (F.homology n)) ∧
      (∀ N : ℤ, ∃ n < N, ¬ IsZero (F.homology n)) ∧
      QuasiIso r ∧ I.IsKInjective ∧ QuasiIso j ∧ J.IsKInjective ∧
      ¬ QuasiIso
        ((NatTrans.mapHomologicalComplex (baseChange f g) (ComplexShape.up ℤ)).app I ≫
          ((pushforward (pullback.snd f g)).mapHomologicalComplex _).map j) := by
  sorry

end
end OMA.S_mo_450420
