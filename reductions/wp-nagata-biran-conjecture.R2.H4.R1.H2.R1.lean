import OMAReductions.R_wp_nagata_biran_conjecture_R2_H4_R1
/-!
Adapted under Apache License 2.0 from:
OpenAI, openai/math (https://github.com/openai/math,
commit 0364b3e0, license Apache-2.0),
paths lean/OAI/AlgebraicGeometry/Seshadri/*.lean.
-/

namespace OAI
section -- MOD 48: OAI.AlgebraicGeometry.Seshadri.Projective.HyperplaneIdeal
section
noncomputable section
section
namespace MaximalSeshadri.IdealPullback
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {X Y : Scheme} {R : Type} [CommRing R]
lemma vanishingIdeal_comap_open (Z : Closeds Y) (f : X ⟶ Y) [IsOpenImmersion f] :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap f =
      Scheme.IdealSheafData.vanishingIdeal (Z.preimage f.continuous) := by
  let I := (Scheme.IdealSheafData.vanishingIdeal Z).comap f
  have hs : I.support = Z.preimage f.continuous := by
    ext x
    simp only [I, Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, Set.mem_preimage,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rw [← hs, Scheme.IdealSheafData.vanishingIdeal_support]
  symm
  ext U : 2
  rw [Scheme.IdealSheafData.radical_ideal]
  change (I.ideal U).radical = I.ideal U
  rw [show I = (Scheme.IdealSheafData.vanishingIdeal Z).comap f from rfl,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.vanishingIdeal_ideal]
  exact ((PrimeSpectrum.isRadical_vanishingIdeal _).comap _).radical
lemma specIdeal_support (I : Ideal R) :
    ((specIdeal I).support : Set (Spec (.of R))) = PrimeSpectrum.zeroLocus I := by
  rw [specIdeal, Scheme.IdealSheafData.coe_support_ofIdealTop, Spec_zeroLocus]
  congr 1
  change ((I.map (Scheme.ΓSpecIso (.of R)).inv.hom).comap
    (Scheme.ΓSpecIso (.of R)).inv.hom : Set R) = _
  rw [Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso _)]
lemma specIdeal_radical_eq (I : Ideal R) (hI : I.IsRadical) :
    (specIdeal I).radical = specIdeal I := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.IdealSheafData.radical_ideal, specIdeal_top]
  let e : R ≃+* Γ(Spec (.of R), ⊤) :=
    (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  change (I.map e.toRingHom).radical = I.map e.toRingHom
  have he : I.map e.toRingHom = I.comap e.symm.toRingHom := Ideal.map_comap_of_equiv e
  rw [he]
  exact (hI.comap e.symm.toRingHom).radical
lemma vanishingIdeal_open_chart (D : X.Opens) (f : Spec (.of R) ⟶ X)
    [IsOpenImmersion f] (a : R)
    (hD : f ⁻¹ᵁ D = PrimeSpectrum.basicOpen a)
    (ha : (Ideal.span ({a} : Set R)).IsRadical) :
    (Scheme.IdealSheafData.vanishingIdeal D.compl).comap f =
      specIdeal (Ideal.span {a}) := by
  rw [vanishingIdeal_comap_open]
  have hs : D.compl.preimage f.continuous = (specIdeal (Ideal.span {a})).support := by
    apply SetLike.coe_injective
    rw [specIdeal_support, PrimeSpectrum.zeroLocus_span]
    change f ⁻¹' ((D : Set X)ᶜ) = PrimeSpectrum.zeroLocus {a}
    have h := congrArg (fun U : (Spec (.of R)).Opens => (U : Set (Spec (.of R)))) hD
    change f ⁻¹' (D : Set X) = (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) at h
    rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl] at h
    rw [Set.preimage_compl, h]
    exact compl_compl _
  rw [hs, Scheme.IdealSheafData.vanishingIdeal_support, specIdeal_radical_eq _ ha]
end
end MaximalSeshadri.IdealPullback
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [Field K] [Fintype σ]
lemma chart_linear_equation_radical (t : σ → K) (i : σ) :
    (Ideal.span ({∑ j, chartConstants i (t j) * chartCoordinate i j} :
      Set (PolyChart (R := K) i))).IsRadical := by
  classical
  let a : PolyChart (R := K) i := ∑ j, chartConstants i (t j) * chartCoordinate i j
  let e := polynomialChartEquiv (R := K) i
  have hdeg : (e a).totalDegree ≤ 1 := by
    change (chartToPoly i a).totalDegree ≤ 1
    simp only [a, map_sum, map_mul, chartToPoly_constants, chartToPoly_coordinate]
    apply totalDegree_finsetSum_le
    intro j hj
    split_ifs
    · simp
    · apply (totalDegree_mul _ _).trans
      simp
  have hrad := span_isRadical_of_totalDegree_le_one (e a) hdeg
  have he : (Ideal.span ({e a} : Set (MvPolynomial (ChartVariables i) K))).comap
      e.toRingHom = Ideal.span {a} := by
    rw [← Set.image_singleton, ← Ideal.map_span]
    exact Ideal.comap_map_of_bijective e.toRingHom e.bijective
  rw [← he]
  exact hrad.comap e.toRingHom
public def ambientHyperplane (t : σ → K) : (Proj (PolyGrade K σ)).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (Proj.basicOpen (PolyGrade K σ) (linearEquation t)).compl
lemma ambientHyperplane_chart (t : σ → K) (i : σ) :
    (ambientHyperplane t).comap
      (Proj.awayι (PolyGrade K σ) (X i) (poly_X_mem i) (by decide)) =
        IdealPullback.specIdeal (Ideal.span {∑ j, chartConstants i (t j) * chartCoordinate i j}) :=
  IdealPullback.vanishingIdeal_open_chart _ _ _ (hyperplane_chart_preimage t i)
    (chart_linear_equation_radical t i)
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 49: OAI.AlgebraicGeometry.Seshadri.Blowup.PointSmoothness
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {X Y B : Scheme.{0}} {I : X.IdealSheafData} {π : B ⟶ X}
lemma invertible_top (f : Y ⟶ X) : InvertiblePullbackIdeal ⊤ f := by
  apply InvertibleLocal.invertible_of_local_equations
  intro y
  obtain ⟨U, hU, hyU, _⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ (⊤ : Y.Opens) from trivial)
  refine ⟨⟨U, hU⟩, hyU, 1, isRegular_one, ?_⟩
  simp
lemma isBlowup_id (hI : InvertiblePullbackIdeal I (𝟙 X)) :
    IsBlowup I (𝟙 X) := by
  refine ⟨hI, fun Y f _ => ⟨f, by simp, ?_⟩⟩
  intro g hg
  simpa using hg
lemma IsBlowup.isIso_of_invertible (hπ : IsBlowup I π)
    (hI : InvertiblePullbackIdeal I (𝟙 X)) : IsIso π := by
  have hπe : (hπ.iso (isBlowup_id hI)).hom = π := by
    simpa using hπ.iso_hom_comp (isBlowup_id hI)
  rw [← hπe]
  infer_instance
lemma IsBlowup.isIso_over_complement (hπ : IsBlowup I π) :
    IsIso (pullback.fst (Scheme.Opens.ι (X := X) I.support.compl) π) := by
  apply (hπ.open_baseChange (Scheme.Opens.ι (X := X) I.support.compl)).isIso_of_invertible
  have he : I.comap (Scheme.Opens.ι (X := X) I.support.compl) = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_comap]
    ext x
    change (x.val ∈ I.support ↔ False)
    exact iff_false_intro x.property
  rw [he]
  exact invertible_top _
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.IdealPullback
noncomputable section
open AlgebraicGeometry CategoryTheory
variable {R : Type} [CommRing R]
end
end MaximalSeshadri.IdealPullback
namespace MaximalSeshadri.PointBlowup
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MaximalSeshadri.Geometry
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
theorem smooth_point_blowup
    [Algebra.IsStandardSmoothOfRelativeDimension 2 K S] (ρ : S →ₐ[K] K)
    {B : Scheme} (π : B ⟶ Spec (.of S))
    (hπ : IsBlowup (IdealPullback.specIdeal (RingHom.ker ρ)) π) :
    SmoothOfRelativeDimension 2
      (π ≫ Spec.map (CommRingCat.ofHom (algebraMap K S))) := by
  obtain ⟨s, hs, hsm⟩ := exists_smooth_point_blowup_neighborhood ρ π hπ
  let I := IdealPullback.specIdeal (RingHom.ker ρ)
  let U : (Spec (.of S)).Opens := I.support.compl
  let a := Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away s)))
  let base := Spec.map (CommRingCat.ofHom (algebraMap K S))
  have hb : SmoothOfRelativeDimension 2 base := by
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 2)).mpr
    exact RingHom.locally_of
      (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 2)) _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 2).mpr inferInstance)
  let obj : Bool → Scheme := fun b => if b then U.toScheme else Spec (.of (Localization.Away s))
  let map : (b : Bool) → obj b ⟶ Spec (.of S) := fun b =>
    Bool.rec a U.ι b
  have cover : ∀ p : Spec (.of S), ∃ b y, map b y = p := by
    intro p
    by_cases hp : p ∈ (I.support : Set (Spec (.of S)))
    · have hq : RingHom.ker ρ ≤ p.asIdeal := by
        rw [show (I.support : Set (Spec (.of S))) = PrimeSpectrum.zeroLocus (RingHom.ker ρ)
          from IdealPullback.specIdeal_support _] at hp
        exact (PrimeSpectrum.mem_zeroLocus p _).mp hp
      have hmax : (RingHom.ker ρ).IsMaximal := RingHom.ker_isMaximal_of_surjective ρ
        (fun c => ⟨algebraMap K S c, by simp⟩)
      have heq : p.asIdeal = RingHom.ker ρ :=
        (hmax.eq_of_le p.isPrime.ne_top hq).symm
      have hm : s ∉ p.asIdeal := by simpa only [heq, RingHom.mem_ker] using hs
      have hr := (PrimeSpectrum.localization_away_comap_range (Localization.Away s) s)
      have hp' : p ∈ Set.range a := by
        change p ∈ Set.range (PrimeSpectrum.comap (algebraMap S (Localization.Away s)))
        rw [hr]
        exact hm
      obtain ⟨y, hy⟩ := hp'
      exact ⟨false, y, hy⟩
    · exact ⟨true, (⟨p, hp⟩ : U), rfl⟩
  let C : (Spec (.of S)).OpenCover := .mkOfCovers Bool obj map cover
    (by intro b; cases b <;> dsimp [map, obj] <;> infer_instance)
  let : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 2) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (@RingHom.IsStandardSmoothOfRelativeDimension 2))
  apply IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension.{0} 2)
    (C.pullback₁ π)
  intro b
  cases b
  · change SmoothOfRelativeDimension 2 (pullback.fst π a ≫ π ≫ base)
    rw [← Category.assoc, pullback.condition, Category.assoc]
    have hc : a ≫ base =
        Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away s))) := by
      rw [← Spec.map_comp]
      rfl
    rw [hc]
    have hsp : (pullbackSymmetry π a).hom ≫ pullback.fst a π = pullback.snd π a :=
      pullbackSymmetry_hom_comp_fst π a
    rw [← hsp, Category.assoc]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 2) _)
  · change SmoothOfRelativeDimension 2 (pullback.fst π U.ι ≫ π ≫ base)
    rw [← Category.assoc, pullback.condition, Category.assoc]
    let := hπ.isIso_over_complement
    have : IsIso (pullback.snd π U.ι) := by
      rw [← pullbackSymmetry_hom_comp_fst π U.ι]
      infer_instance
    have : SmoothOfRelativeDimension 2 (U.ι ≫ base) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 2) _)
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 2) _)
end
end MaximalSeshadri.PointBlowup
namespace MaximalSeshadri.IdealPullback
noncomputable section
open AlgebraicGeometry CategoryTheory
variable {R S : Type} [CommRing R] [CommRing S]
lemma specMap_ker (f : R →+* S) :
    (Spec.map (CommRingCat.ofHom f)).ker = specIdeal (RingHom.ker f) := by
  rw [Scheme.ker_of_isAffine, specIdeal]
  congr 1
  apply Ideal.comap_injective_of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2
  rw [Ideal.comap_map_of_bijective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)]
  ext r
  simp only [Ideal.mem_comap, RingHom.mem_ker]
  have he := CategoryTheory.congr_fun
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)) r
  change (Scheme.ΓSpecIso (.of S)).inv (f r) =
    (Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of R)).inv r) at he
  rw [← he]
  exact map_eq_zero_iff _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of S)).inv).1
end
end MaximalSeshadri.IdealPullback
namespace MaximalSeshadri.PointBlowup
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MaximalSeshadri.Geometry
variable {K : Type} [Field K] {X B : Scheme}
theorem smooth_rational_point_blowup (f : X ⟶ Spec (.of K))
    [SmoothOfRelativeDimension 2 f] (p : Spec (.of K) ⟶ X)
    (hp : p ≫ f = 𝟙 _) (π : B ⟶ X) (hπ : IsBlowup p.ker π) :
    SmoothOfRelativeDimension 2 (π ≫ f) := by
  let point : Spec (.of K) := ⟨⊥, Ideal.isPrime_bot⟩
  let := isClosedImmersion_of_comp_eq_id f p hp
  obtain ⟨U, hU, V, hV, hxV, e, hg⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := 2) (f := f) (p point)
  have hUtop : U = ⊤ := by
    apply top_unique
    intro y _
    have hy : y = f (p point) := Subsingleton.elim _ _
    rw [hy]
    exact e hxV
  subst U
  let A := Γ(X, V)
  let g : CommRingCat.of K ⟶ A :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ V e
  have hng : RingHom.IsStandardSmoothOfRelativeDimension 2 g.hom := by
    let e₀ : K ≃+* Γ(Spec (CommRingCat.of K), ⊤) :=
      RingEquiv.ofBijective (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv)
    convert hg.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv e₀) using 1
    rfl
  algebraize [g.hom]
  let : Algebra.IsStandardSmoothOfRelativeDimension 2 K A := hng.toAlgebra
  let j := hV.fromSpec
  have hmap : Spec.map g = j ≫ f := by
    dsimp only [g]
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
    exact IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV e
  have hps : Set.range p ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    rw [show z = point from Subsingleton.elim _ _]
    rwa [hV.range_fromSpec]
  let l := IsOpenImmersion.lift j p hps
  have hlj : l ≫ j = p := IsOpenImmersion.lift_fac j p hps
  let q := Spec.preimage l
  have hq : Spec.map q = l := Spec.map_preimage l
  have hqg : g ≫ q = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hq, hmap, ← Category.assoc, hlj, hp, Spec.map_id]
  let ρ : A →ₐ[K] K :=
    { q.hom with commutes' := fun c => CategoryTheory.congr_fun hqg c }
  have hker : p.ker.comap j = IdealPullback.specIdeal (RingHom.ker ρ) := by
    have sq := IsOpenImmersion.isPullback_lift_id p j hps
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion p j,
      ← Scheme.Hom.ker_comp_of_isIso sq.isoPullback.hom,
      sq.isoPullback_hom_fst]
    change l.ker = _
    rw [← hq]
    exact IdealPullback.specMap_ker q.hom
  have hs : SmoothOfRelativeDimension 2 (pullback.fst j π ≫ j ≫ f) := by
    rw [← hmap]
    exact smooth_point_blowup ρ _ (by simpa only [hker] using hπ.flat_baseChange j)
  let W : X.Opens := p.ker.support.compl
  let obj : Bool → Scheme := fun b => if b then W.toScheme else Spec A
  let map : (b : Bool) → obj b ⟶ X := fun b => Bool.rec j W.ι b
  have cover : ∀ x : X, ∃ b y, map b y = x := by
    intro x
    by_cases hx : x ∈ (p.ker.support : Set X)
    · rw [Scheme.Hom.support_ker, p.isClosedEmbedding.isClosed_range.closure_eq] at hx
      obtain ⟨y, hy⟩ := hps hx
      exact ⟨false, y, hy⟩
    · exact ⟨true, (⟨x, hx⟩ : W), rfl⟩
  let C : X.OpenCover := .mkOfCovers Bool obj map cover
    (by intro b; cases b <;> dsimp [map, obj] <;> infer_instance)
  let : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 2) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (@RingHom.IsStandardSmoothOfRelativeDimension 2))
  apply IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension.{0} 2)
    (C.pullback₁ π)
  intro b
  cases b
  · change SmoothOfRelativeDimension 2 (pullback.fst π j ≫ π ≫ f)
    rw [← Category.assoc, pullback.condition, Category.assoc,
      ← pullbackSymmetry_hom_comp_fst π j, Category.assoc]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 2) _)
  · change SmoothOfRelativeDimension 2 (pullback.fst π W.ι ≫ π ≫ f)
    rw [← Category.assoc, pullback.condition, Category.assoc]
    let := hπ.isIso_over_complement
    have : IsIso (pullback.snd π W.ι) := by
      rw [← pullbackSymmetry_hom_comp_fst π W.ι]
      infer_instance
    have : SmoothOfRelativeDimension 2 (W.ι ≫ f) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 2) _)
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 2) _)
end
end MaximalSeshadri.PointBlowup
end
end
section -- MOD 50: OAI.AlgebraicGeometry.Seshadri.Blowup.BlowupIntegral
section
namespace MaximalSeshadri.ProjectiveGeometry
noncomputable section
open AlgebraicGeometry
universe u v
variable {A : Type u} {σ : Type v} [CommRing A]
  [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
public instance homogeneous_isReduced (S : Submonoid A) [_root_.IsReduced A] :
    _root_.IsReduced (HomogeneousLocalization 𝒜 S) :=
  isReduced_of_injective (algebraMap (HomogeneousLocalization 𝒜 S) (Localization S))
    (HomogeneousLocalization.val_injective S)
public instance proj_isReduced [_root_.IsReduced A] : IsReduced (Proj 𝒜) := by
  have (x : Proj 𝒜) : _root_.IsReduced ((Proj 𝒜).presheaf.stalk x) :=
    isReduced_of_injective (Proj.stalkIso' 𝒜 x) (Proj.stalkIso' 𝒜 x).injective
  exact isReduced_of_isReduced_stalk _
public def genericPoint [IsDomain A] [Nonempty (Proj 𝒜)] : ProjectiveSpectrum 𝒜 where
  asHomogeneousIdeal := ⊥
  isPrime := Ideal.isPrime_bot
  not_irrelevant_le h := by
    obtain ⟨x⟩ := ‹Nonempty (Proj 𝒜)›
    exact x.not_irrelevant_le (h.trans bot_le)
lemma genericPoint_dense [IsDomain A] [Nonempty (Proj 𝒜)] :
    closure ({genericPoint 𝒜} : Set (ProjectiveSpectrum 𝒜)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact (ProjectiveSpectrum.le_iff_mem_closure 𝒜 _ _).mp
    (show (genericPoint 𝒜).asHomogeneousIdeal ≤ x.asHomogeneousIdeal from bot_le)
public instance proj_irreducible [IsDomain A] [Nonempty (Proj 𝒜)] :
    IrreducibleSpace (Proj 𝒜) := by
  apply (irreducibleSpace_def _).mpr
  change IsIrreducible (Set.univ : Set (ProjectiveSpectrum 𝒜))
  rw [← genericPoint_dense 𝒜]
  exact (isIrreducible_singleton).closure
public instance proj_isIntegral [IsDomain A] [Nonempty (Proj 𝒜)] : IsIntegral (Proj 𝒜) :=
  (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨inferInstance, inferInstance⟩
end
end MaximalSeshadri.ProjectiveGeometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
variable {X B : Scheme.{0}} {I : X.IdealSheafData} {π : B ⟶ X}
public abbrev centreComplement (I : X.IdealSheafData) : X.Opens := I.support.compl
lemma ideal_comap_complement (I : X.IdealSheafData) :
    I.comap (centreComplement I).ι = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  rw [Scheme.IdealSheafData.support_comap]
  ext x
  change (x.val ∈ I.support ↔ False)
  exact iff_false_intro x.property
lemma complement_nonempty (hI : I.support ≠ ⊤) : Nonempty (centreComplement I).toScheme := by
  by_contra h
  apply hI
  ext x
  change x ∈ I.support ↔ True
  rw [iff_true]
  by_contra hx
  exact h ⟨⟨x, hx⟩⟩
public def IsBlowup.complementLift (hπ : IsBlowup I π) : (centreComplement I).toScheme ⟶ B := by
  let := hπ.isIso_over_complement
  exact inv (pullback.fst (centreComplement I).ι π) ≫
    pullback.snd (centreComplement I).ι π
@[simp]
lemma IsBlowup.complementLift_comp (hπ : IsBlowup I π) :
    hπ.complementLift ≫ π = (centreComplement I).ι := by
  let := hπ.isIso_over_complement
  dsimp only [IsBlowup.complementLift]
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, IsIso.inv_hom_id,
    Category.id_comp]
public instance (hπ : IsBlowup I π) : IsOpenImmersion hπ.complementLift := by
  let := hπ.isIso_over_complement
  dsimp only [IsBlowup.complementLift]
  infer_instance
lemma IsBlowup.complementLift_range (hπ : IsBlowup I π) :
    Set.range hπ.complementLift = π ⁻¹' (centreComplement I : Set X) := by
  let := hπ.isIso_over_complement
  change Set.range ((pullback.snd (centreComplement I).ι π) ∘
    (inv (pullback.fst (centreComplement I).ι π))) = _
  rw [Set.range_comp]
  rw [(inv (pullback.fst (centreComplement I).ι π)).surjective.range_eq,
    Set.image_univ, Scheme.Pullback.range_snd]
  simp
lemma IsBlowup.nonempty_of_support_ne_top (hπ : IsBlowup I π) (hI : I.support ≠ ⊤) :
    Nonempty B :=
  (complement_nonempty hI).map hπ.complementLift
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.ReesGrading
noncomputable section
open AlgebraicGeometry Polynomial
variable {R : Type} [CommRing R] (I : Ideal R)
public instance polynomial_isReduced [_root_.IsReduced R] : _root_.IsReduced R[X] where
  eq_zero p hp := by
    ext n
    exact (Polynomial.isNilpotent_iff.mp hp n).eq_zero
public instance affineBlowup_isReduced [_root_.IsReduced R] : IsReduced (affineBlowup I) := by
  let : _root_.IsReduced (reesAlgebra I) :=
    isReduced_of_injective (reesAlgebra I).val Subtype.val_injective
  exact ProjectiveGeometry.proj_isReduced (piece I)
public instance affineBlowup_isIntegral [IsDomain R] [Nonempty (affineBlowup I)] :
    IsIntegral (affineBlowup I) := by
  let : IsDomain (reesAlgebra I) :=
    Function.Injective.isDomain (reesAlgebra I).val Subtype.val_injective
  let : Nonempty (Proj (piece I)) := ‹Nonempty (affineBlowup I)›
  exact ProjectiveGeometry.proj_isIntegral (piece I)
end
end MaximalSeshadri.ReesGrading
namespace MaximalSeshadri.AffineBlowup
noncomputable section
open AlgebraicGeometry
variable {X : Scheme.{0}} [IsAffine X] (I : X.IdealSheafData)
public instance scheme_isReduced [IsReduced X] : IsReduced (scheme I) := by
  dsimp only [scheme]
  infer_instance
public instance scheme_isIntegral [IsIntegral X] [Nonempty (scheme I)] : IsIntegral (scheme I) := by
  dsimp only [scheme]
  infer_instance
end
end MaximalSeshadri.AffineBlowup
namespace MaximalSeshadri.BlowupGluing
noncomputable section
open AlgebraicGeometry
variable {X : Scheme.{0}} (I : X.IdealSheafData)
public instance scheme_isReduced [IsReduced X] : IsReduced (scheme I) := by
  let : ∀ U : (cover I).I₀, IsReduced ((cover I).X U) := fun U => by
    change IsReduced (localScheme I U)
    infer_instance
  exact IsReduced.of_openCover _ (cover I)
end
end MaximalSeshadri.BlowupGluing
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry TopologicalSpace
variable {X Y : Scheme.{0}} [IrreducibleSpace X] (I : X.IdealSheafData)
lemma support_comap_ne_top_of_open (hI : I.support ≠ ⊤) (j : Y ⟶ X)
    [IsOpenImmersion j] [Nonempty Y] : (I.comap j).support ≠ ⊤ := by
  have hc : (centreComplement I : Set X).Nonempty := by
    obtain ⟨x⟩ := complement_nonempty hI
    exact ⟨x.val, x.property⟩
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := nonempty_preirreducible_inter
    j.isOpenEmbedding.isOpen_range (centreComplement I).isOpen (Set.range_nonempty j) hc
  intro he
  have hyn : y ∈ (I.comap j).support := by rw [he]; trivial
  rw [Scheme.IdealSheafData.support_comap] at hyn
  exact hy hyn
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.BlowupGluing
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MaximalSeshadri.Geometry
variable {X : Scheme.{0}} [IsIntegral X] (I : X.IdealSheafData)
lemma localScheme_isIntegral (hI : I.support ≠ ⊤) (U : X.AffineZariskiSite)
    [Nonempty U.toOpens.toScheme] : IsIntegral (localScheme I U) := by
  let : IsIntegral U.toOpens.toScheme := isIntegral_of_isOpenImmersion U.toOpens.ι
  let : Nonempty (localScheme I U) := (local_isBlowup I U).nonempty_of_support_ne_top
    (support_comap_ne_top_of_open I hI U.toOpens.ι)
  infer_instance
omit [IsIntegral X] in
lemma cover_range (U : X.AffineZariskiSite) :
    Set.range ((cover I).f U) = projection I ⁻¹' (U.toOpens : Set X) := by
  have h := ((gluing I).preimage_toBase_eq_range_ι U).symm
  change Set.range ((cover I).f U) = projection I ⁻¹' Set.range U.toOpens.ι at h
  simpa only [Scheme.Opens.range_ι] using h
lemma complement_dense (hI : I.support ≠ ⊤) :
    Dense (projection I ⁻¹' (centreComplement I : Set X)) := by
  rw [dense_iff_inter_open]
  intro V hV ⟨y, hyV⟩
  obtain ⟨U, z, rfl⟩ := (cover I).exists_eq y
  let : Nonempty U.toOpens.toScheme := ⟨localProjection I U z⟩
  let : IsIntegral ((cover I).X U) := localScheme_isIntegral I hI U
  have hc : (centreComplement I : Set X).Nonempty := by
    obtain ⟨x⟩ := complement_nonempty hI
    exact ⟨x.val, x.property⟩
  have hU : (U.toOpens : Set X).Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty U.toOpens.toScheme›
    exact ⟨x.val, x.property⟩
  obtain ⟨x, hxU, hxc⟩ := nonempty_preirreducible_inter
    U.toOpens.isOpen (centreComplement I).isOpen hU hc
  let b : scheme I := (isBlowup I).complementLift ⟨x, hxc⟩
  have hpb : projection I b = x :=
    congrArg (fun f : (centreComplement I).toScheme ⟶ X => f ⟨x, hxc⟩)
      (isBlowup I).complementLift_comp
  have hbr : b ∈ Set.range ((cover I).f U) := by
    rw [cover_range I U]
    change projection I b ∈ U.toOpens
    rwa [hpb]
  obtain ⟨w, hw⟩ := hbr
  have hwc : (cover I).f U w ∈ projection I ⁻¹' (centreComplement I : Set X) := by
    change projection I ((cover I).f U w) ∈ centreComplement I
    rwa [hw, hpb]
  obtain ⟨q, hqV, hqc⟩ := nonempty_preirreducible_inter
    (hV.preimage ((cover I).f U).continuous)
    (((centreComplement I).isOpen.preimage (projection I).continuous).preimage
      ((cover I).f U).continuous) ⟨z, hyV⟩ ⟨w, hwc⟩
  exact ⟨(cover I).f U q, hqV, hqc⟩
lemma scheme_isIntegral (hI : I.support ≠ ⊤) : IsIntegral (scheme I) := by
  let : Nonempty (centreComplement I).toScheme := complement_nonempty hI
  let : IsIntegral (centreComplement I).toScheme :=
    isIntegral_of_isOpenImmersion (centreComplement I).ι
  have hi : IsIrreducible (Set.range (isBlowup I).complementLift) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (X := (centreComplement I).toScheme)).image
        (isBlowup I).complementLift (isBlowup I).complementLift.continuous.continuousOn
  have hd : Dense (Set.range (isBlowup I).complementLift) := by
    rw [Geometry.IsBlowup.complementLift_range]
    exact complement_dense I hI
  let : IrreducibleSpace (scheme I) := (irreducibleSpace_def _).mpr (by
    change IsIrreducible (Set.univ : Set (scheme I))
    rw [← hd.closure_eq]
    exact hi.closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced _
end
end MaximalSeshadri.BlowupGluing
end
end
section -- MOD 51: OAI.AlgebraicGeometry.Seshadri.Blowup.OrderContraction
section
namespace MaximalSeshadri.PlaneBlowup
noncomputable section
open MvPolynomial
variable (K : Type) [Field K]
public def chartExponent (i : Fin 2) : (Fin 2 →₀ ℕ) →+ (Fin 2 →₀ ℕ) where
  toFun d := Finsupp.equivFunOnFinite.symm (fun j => if j = i then d 0 + d 1 else d j)
  map_zero' := by ext j; simp
  map_add' d e := by
    ext j
    change (if j = i then (d + e) 0 + (d + e) 1 else (d + e) j) =
      (if j = i then d 0 + d 1 else d j) + (if j = i then e 0 + e 1 else e j)
    simp only [Finsupp.add_apply]
    split_ifs <;> omega
@[simp] lemma chartExponent_apply (i j : Fin 2) (d : Fin 2 →₀ ℕ) :
    chartExponent i d j = if j = i then d 0 + d 1 else d j := rfl
lemma chartExponent_injective (i : Fin 2) : Function.Injective (chartExponent i) := by
  intro d e h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  fin_cases i <;> simp [chartExponent_apply] at h0 h1
  all_goals ext j; fin_cases j <;> simpa using (by omega : _ )
lemma chartExponent_self (i : Fin 2) (d : Fin 2 →₀ ℕ) :
    chartExponent i d i = Finsupp.degree d := by
  simp only [chartExponent_apply, ite_true]
  rw [Finsupp.degree_eq_sum]
  simp
lemma chartSubstitution_eq_mapDomain (i : Fin 2) :
    chartSubstitution K i = AddMonoidAlgebra.mapDomainRingHom K (chartExponent i) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change chartSubstitution K i (C c) = _
    rw [substitution_C]
    change AddMonoidAlgebra.single 0 c =
      AddMonoidAlgebra.mapDomain (chartExponent i) (AddMonoidAlgebra.single 0 c)
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
  · intro j
    change chartSubstitution K i (X j) = _
    rw [chartSubstitution, MvPolynomial.eval₂Hom_X']
    change (if j = i then AddMonoidAlgebra.single (Finsupp.single i 1) 1 else
      AddMonoidAlgebra.single (Finsupp.single i 1) 1 *
        AddMonoidAlgebra.single (Finsupp.single j 1) 1) =
      AddMonoidAlgebra.mapDomain (chartExponent i)
        (AddMonoidAlgebra.single (Finsupp.single j 1) 1)
    rw [AddMonoidAlgebra.mapDomain_single]
    split_ifs with h
    · subst j
      congr 1
      ext j
      fin_cases i <;> fin_cases j <;> simp [chartExponent_apply]
    · rw [AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1
      ext q
      fin_cases i <;> fin_cases j <;> fin_cases q <;> simp_all [chartExponent_apply]
lemma chartSubstitution_injective (i : Fin 2) : Function.Injective (chartSubstitution K i) := by
  rw [chartSubstitution_eq_mapDomain]
  exact AddMonoidAlgebra.mapDomain_injective (chartExponent_injective i)
lemma variable_pow_dvd_iff {σ : Type} [DecidableEq σ]
    (i : σ) (m : ℕ) (p : MvPolynomial σ K) :
    X i ^ m ∣ p ↔ ∀ d : σ →₀ ℕ, d i < m → p.coeff d = 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_one_dvd_iff_modMonomial_eq_zero]
  constructor
  · intro h d hd
    have he : ¬ Finsupp.single i m ≤ d := by
      simpa only [Finsupp.single_le_iff] using (not_le.mpr hd)
    rw [← MvPolynomial.coeff_modMonomial_of_not_le p he, h, MvPolynomial.coeff_zero]
  · intro h
    ext d
    by_cases hd : Finsupp.single i m ≤ d
    · simp [MvPolynomial.coeff_modMonomial_of_le p hd]
    · rw [MvPolynomial.coeff_modMonomial_of_not_le p hd, MvPolynomial.coeff_zero]
      exact h d (by simpa only [Finsupp.single_le_iff, not_le] using hd)
lemma substitution_coeff (i : Fin 2) (p : PlaneRing K) (d : Fin 2 →₀ ℕ) :
    (chartSubstitution K i p).coeff (chartExponent i d) = p.coeff d := by
  rw [chartSubstitution_eq_mapDomain]
  exact Finsupp.mapDomain_apply (chartExponent_injective i)
    (AddMonoidAlgebra.coeff p) d
lemma substitution_coeff_outside (i : Fin 2) (p : PlaneRing K) (d : Fin 2 →₀ ℕ)
    (hd : d ∉ Set.range (chartExponent i)) :
    (chartSubstitution K i p).coeff d = 0 := by
  rw [chartSubstitution_eq_mapDomain]
  exact Finsupp.mapDomain_of_notMem_range (AddMonoidAlgebra.coeff p) d hd
lemma substitution_variable_pow_dvd_iff (i : Fin 2) (m : ℕ) (p : PlaneRing K) :
    X i ^ m ∣ chartSubstitution K i p ↔ p ∈ originIdeal K ^ m := by
  rw [variable_pow_dvd_iff, MvPolynomial.mem_pow_idealOfVars_iff']
  constructor
  · intro h d hd
    rw [← substitution_coeff K i p d]
    exact h _ (by simpa only [chartExponent_self] using hd)
  · intro h d hd
    by_cases he : d ∈ Set.range (chartExponent i)
    · obtain ⟨e, rfl⟩ := he
      rw [substitution_coeff]
      exact h e (by simpa only [chartExponent_self] using hd)
    · exact substitution_coeff_outside K i p d he
lemma chart_exceptional_pow_dvd_iff (i : Fin 2) (m : ℕ) (p : PlaneRing K) :
    (ReesGrading.chartBase (originIdeal K) (coordinate K i) (X i)) ^ m ∣
      ReesGrading.chartBase (originIdeal K) (coordinate K i) p ↔
        p ∈ originIdeal K ^ m := by
  have he := map_dvd_iff (chartEquiv K i)
    (a := (ReesGrading.chartBase (originIdeal K) (coordinate K i) (X i)) ^ m)
    (b := ReesGrading.chartBase (originIdeal K) (coordinate K i) p)
  rw [← he]
  change toPolynomial K i ((ReesGrading.chartBase (originIdeal K) (coordinate K i) (X i)) ^ m) ∣
    toPolynomial K i (ReesGrading.chartBase (originIdeal K) (coordinate K i) p) ↔ _
  rw [map_pow (toPolynomial K i)
    (ReesGrading.chartBase (originIdeal K) (coordinate K i) (X i)) m,
    toPolynomial_base, substitution_self, toPolynomial_base]
  exact substitution_variable_pow_dvd_iff K i m p
end
end MaximalSeshadri.PlaneBlowup
namespace MaximalSeshadri.FlatContraction
noncomputable section
open TensorProduct
variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Module.Flat R A]
theorem contraction (J : Ideal S) :
    (J.map (Algebra.TensorProduct.includeRight (R := R) (A := A))).comap
        (algebraMap A (A ⊗[R] S)) =
      (J.comap (algebraMap R S)).map (algebraMap R A) := by
  let I := J.comap (algebraMap R S)
  let q : R ⧸ I →ₐ[R] S ⧸ J := Ideal.quotientMapₐ J (Algebra.ofId R S) le_rfl
  have hq : Function.Injective q := Ideal.quotientMap_injective
  have ht := Module.Flat.lTensor_preserves_injective_linearMap
    (M := A) q.toLinearMap hq
  ext a
  change algebraMap A (A ⊗[R] S) a ∈ J.map _ ↔ a ∈ I.map (algebraMap R A)
  have hleft : algebraMap A (A ⊗[R] S) a ∈ J.map
      (Algebra.TensorProduct.includeRight (R := R) (A := A)) ↔
      a ⊗ₜ[R] (1 : S ⧸ J) = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    rw [← (Algebra.TensorProduct.tensorQuotientEquiv (R := R) A S A J).symm.map_eq_zero_iff]
    change (Algebra.TensorProduct.tensorQuotientEquiv (R := R) A S A J).symm
      (Ideal.Quotient.mk _ (a ⊗ₜ[R] (1 : S))) = 0 ↔ _
    simp
  have hright : a ∈ I.map (algebraMap R A) ↔ a ⊗ₜ[R] (1 : R ⧸ I) = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    rw [← (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I).map_eq_zero_iff]
    rfl
  rw [hleft, hright]
  constructor
  · intro h
    apply ht
    simpa using h
  · intro h
    have he := congrArg (q.toLinearMap.lTensor A) h
    simpa using he
end
end MaximalSeshadri.FlatContraction
namespace MaximalSeshadri.PlaneBlowup
noncomputable section
open MvPolynomial ReesGrading TensorProduct
variable (K : Type) [Field K]
public def exceptionalChartIdeal (i : Fin 2) : Ideal (chart (originIdeal K) (coordinate K i)) :=
  Ideal.span {chartBase (originIdeal K) (coordinate K i) (X i)}
lemma exceptionalChart_comap_pow (i : Fin 2) (m : ℕ) :
    ((exceptionalChartIdeal K i)^m).comap (chartBase (originIdeal K) (coordinate K i)) =
      (originIdeal K)^m := by
  ext p
  change chartBase (originIdeal K) (coordinate K i) p ∈
    (Ideal.span {chartBase (originIdeal K) (coordinate K i) (X i)})^m ↔ _
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact chart_exceptional_pow_dvd_iff K i m p
lemma flat_chart_order {A : Type} [CommRing A] [Algebra (PlaneRing K) A]
    [Module.Flat (PlaneRing K) A] (i : Fin 2) (m : ℕ) :
    letI : Algebra (PlaneRing K) (chart (originIdeal K) (coordinate K i)) :=
      (chartBase (originIdeal K) (coordinate K i)).toAlgebra
    (((exceptionalChartIdeal K i)^m).map
      (Algebra.TensorProduct.includeRight (R := PlaneRing K) (A := A))).comap
      (algebraMap A (A ⊗[PlaneRing K] chart (originIdeal K) (coordinate K i))) =
      ((originIdeal K).map (algebraMap (PlaneRing K) A))^m := by
  let : Algebra (PlaneRing K) (chart (originIdeal K) (coordinate K i)) :=
    (chartBase (originIdeal K) (coordinate K i)).toAlgebra
  rw [FlatContraction.contraction]
  change (((exceptionalChartIdeal K i)^m).comap
    (chartBase (originIdeal K) (coordinate K i))).map _ = _
  rw [exceptionalChart_comap_pow, Ideal.map_pow]
end
end MaximalSeshadri.PlaneBlowup
namespace MaximalSeshadri.IdealPullback
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
variable {X Y : Scheme}
lemma comap_pow (I : X.IdealSheafData) (f : Y ⟶ X) (m : ℕ) :
    (I^m).comap f = (I.comap f)^m := by
  have hc : ∀ y : Y, ∃ (U : Y.affineOpens) (V : X.affineOpens),
      y ∈ U.1 ∧ U.1 ≤ f ⁻¹ᵁ V.1 := by
    intro y
    obtain ⟨V, hV, hyV, _⟩ := exists_isAffineOpen_mem_and_subset
      (show f y ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨U, hU, hyU, hUV⟩ := exists_isAffineOpen_mem_and_subset
      (show y ∈ f ⁻¹ᵁ V from hyV)
    exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hyU, hUV⟩
  choose U V hy hUV using hc
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U
  · apply top_unique
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, hy y⟩
  · intro y
    rw [comap_ideal (I^m) f (U y) (V y) (hUV y)]
    change (I.ideal (V y)^m).map _ = ((I.comap f).ideal (U y))^m
    rw [Ideal.map_pow, comap_ideal I f (U y) (V y) (hUV y)]
lemma specIdeal_pow {R : Type} [CommRing R] (I : Ideal R) (m : ℕ) :
    specIdeal (I^m) = (specIdeal I)^m := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  simpa only [specIdeal_top, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply] using
    Ideal.map_pow (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I m
end
end MaximalSeshadri.IdealPullback
namespace MaximalSeshadri.InvertibleLocal
noncomputable section
open CategoryTheory AlgebraicGeometry
open MaximalSeshadri.Geometry
variable {X Y : Scheme}
lemma invertible_of_affine_equation [IsAffine Y] (I : X.IdealSheafData) (f : Y ⟶ X)
    (r : Γ(Y, ⊤)) (hr : IsRegular r)
    (hI : (I.comap f).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {r}) :
    InvertiblePullbackIdeal I f := by
  apply invertible_of_local_equations
  intro y
  let U : Y.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  refine ⟨U, trivial, U.1.topIso.inv r, ?_, ?_⟩
  · exact regular_map_flat U.1.topIso.inv.hom (RingHom.Flat.of_bijective
      (ConcreteCategory.bijective_of_isIso U.1.topIso.inv)) hr
  · rw [IdealPullback.comap_ι_top, hI, Ideal.map_span, Set.image_singleton]
lemma invertible_Spec_of_span_regular {R S : Type} [CommRing R] [CommRing S]
    (I : Ideal R) (f : R →+* S) (r : S) (hr : IsRegular r)
    (hI : I.map f = Ideal.span {r}) :
    InvertiblePullbackIdeal (IdealPullback.specIdeal I)
      (Spec.map (CommRingCat.ofHom f)) := by
  let e := Scheme.ΓSpecIso (CommRingCat.of S)
  apply invertible_of_affine_equation _ _ (e.inv r)
  · exact regular_map_flat e.inv.hom (RingHom.Flat.of_bijective
      (ConcreteCategory.bijective_of_isIso e.inv)) hr
  · rw [IdealPullback.specIdeal_comap, IdealPullback.specIdeal_top, hI,
      Ideal.map_span, Set.image_singleton]
end
end MaximalSeshadri.InvertibleLocal
namespace MaximalSeshadri.IdealPullback
noncomputable section
open CategoryTheory AlgebraicGeometry
lemma specIdeal_map {R S : Type} [CommRing R] [CommRing S]
    (J : Ideal S) (f : R →+* S) :
    (specIdeal J).map (Spec.map (CommRingCat.ofHom f)) = specIdeal (J.comap f) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [map_top, specIdeal_top, specIdeal_top]
  apply Ideal.comap_injective_of_surjective (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).surjective
  rw [Ideal.comap_comap, ← CommRingCat.hom_comp,
    ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f), CommRingCat.hom_comp,
    ← Ideal.comap_comap, Ideal.comap_map_of_bijective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of S)).inv),
    Ideal.comap_map_of_bijective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv)]
  rfl
end
end MaximalSeshadri.IdealPullback
namespace MaximalSeshadri.FlatContraction
noncomputable section
open TensorProduct
variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Module.Flat R A]
lemma includeRight_flat :
    (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := S)).Flat := by
  have he : (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := S)).toRingHom =
      (Algebra.TensorProduct.comm R S A).toRingHom.comp (algebraMap S (S ⊗[R] A)) := by
    ext x
    simp
  rw [he]
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance)
    (RingHom.Flat.of_bijective (Algebra.TensorProduct.comm R S A).bijective)
end
end MaximalSeshadri.FlatContraction
end
end
section -- MOD 52: OAI.AlgebraicGeometry.Seshadri.Blowup.PowerContraction
section
namespace MaximalSeshadri.PlaneBlowup
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct ReesGrading
open MaximalSeshadri.Geometry MaximalSeshadri.IdealPullback
variable (K : Type) [Field K]
theorem blowup_power_contraction {A : Type} [CommRing A] [Algebra (PlaneRing K) A]
    [Module.Flat (PlaneRing K) A]
    {B : Scheme} {π : B ⟶ Spec (CommRingCat.of A)}
    (hπ : IsBlowup (specIdeal ((originIdeal K).map (algebraMap (PlaneRing K) A))) π)
    (m : ℕ) :
    (((specIdeal ((originIdeal K).map (algebraMap (PlaneRing K) A))).comap π)^m).map π =
      specIdeal (((originIdeal K).map (algebraMap (PlaneRing K) A))^m) := by
  let J : Ideal A := (originIdeal K).map (algebraMap (PlaneRing K) A)
  let S := chart (originIdeal K) (coordinate K 0)
  let : Algebra (PlaneRing K) S := (chartBase (originIdeal K) (coordinate K 0)).toAlgebra
  let C := A ⊗[PlaneRing K] S
  let α : A →+* C := algebraMap A C
  let β : S →+* C := (Algebra.TensorProduct.includeRight (R := PlaneRing K) (A := A)).toRingHom
  have hcomm : α.comp (algebraMap (PlaneRing K) A) =
      β.comp (chartBase (originIdeal K) (coordinate K 0)) := by
    apply RingHom.ext
    intro x
    change (algebraMap (PlaneRing K) A) x ⊗ₜ[PlaneRing K] (1 : S) =
      (1 : A) ⊗ₜ[PlaneRing K] (algebraMap (PlaneRing K) S) x
    simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  have hmap : J.map α = (exceptionalChartIdeal K 0).map β := by
    change ((originIdeal K).map _).map _ = _
    rw [Ideal.map_map, hcomm, ← Ideal.map_map, map_ideal_principal]
    rfl
  have hf : InvertiblePullbackIdeal (specIdeal J) (Spec.map (CommRingCat.ofHom α)) := by
    apply InvertibleLocal.invertible_Spec_of_span_regular J α
      (β (chartBase (originIdeal K) (coordinate K 0) (MvPolynomial.X 0)))
    · exact InvertibleLocal.regular_map_flat β FlatContraction.includeRight_flat
        (chart_generator_regular (originIdeal K) (coordinate K 0))
    · rw [hmap]
      exact Ideal.map_span β {chartBase (originIdeal K) (coordinate K 0) (MvPolynomial.X 0)} |>.trans
        (by rw [Set.image_singleton])
  obtain ⟨e, he, _⟩ := hπ.2 _ _ hf
  have hcontract : ((J.map α)^m).comap α = J^m := by
    rw [hmap, ← Ideal.map_pow]
    exact flat_chart_order K 0 m
  apply le_antisymm
  · have hh := Scheme.IdealSheafData.map_mono π
      ((((specIdeal J).comap π)^m).le_map_comap e)
    dsimp only at hh
    rw [← Scheme.IdealSheafData.map_comp, he, comap_pow,
      ← Scheme.IdealSheafData.comap_comp, he, specIdeal_comap,
      ← specIdeal_pow, specIdeal_map, hcontract] at hh
    exact hh
  · rw [specIdeal_pow, ← comap_pow]
    exact ((specIdeal J)^m).le_map_comap π
end
end MaximalSeshadri.PlaneBlowup
namespace MaximalSeshadri.IdealPullback
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
variable {X Y X' Y' : Scheme}
lemma comap_map_le_of_commSq (I : X.IdealSheafData)
    (f : X ⟶ Y) (g : X' ⟶ X) (j : Y' ⟶ Y) (f' : X' ⟶ Y')
    (h : g ≫ f = f' ≫ j) :
    (I.map f).comap j ≤ (I.comap g).map f' := by
  rw [Scheme.IdealSheafData.le_map_iff_comap_le,
    ← Scheme.IdealSheafData.comap_comp, ← h, Scheme.IdealSheafData.comap_comp]
  exact Scheme.IdealSheafData.comap_mono g (I.comap_map_le f)
lemma le_of_openCover (C : Y.OpenCover) {I J : Y.IdealSheafData}
    (h : ∀ i, I.comap (C.f i) ≤ J.comap (C.f i)) : I ≤ J := by
  let U (i : Σ i : C.I₀, (C.X i).affineOpens) : Y.affineOpens :=
    ⟨C.f i.1 ''ᵁ i.2.1, i.2.2.image_of_isOpenImmersion (C.f i.1)⟩
  apply Scheme.IdealSheafData.le_of_iSup_eq_top U
  · apply top_unique
    intro y _
    obtain ⟨i, x, rfl⟩ := C.exists_eq y
    obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ (⊤ : (C.X i).Opens) from trivial)
    exact Opens.mem_iSup.mpr ⟨⟨i, ⟨V, hV⟩⟩, x, hxV, rfl⟩
  · intro i
    have hi := h i.1 i.2
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
      Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at hi
    exact Ideal.comap_le_comap_iff_of_surjective _
      (ConcreteCategory.bijective_of_isIso (C.f i.1 |>.appIso i.2).inv).surjective _ _ |>.mp hi
lemma power_contraction_of_openCover (I : Y.IdealSheafData) (f : X ⟶ Y)
    (C : Y.OpenCover) (m : ℕ)
    (h : ∀ i, (((I.comap (C.f i)).comap (pullback.fst (C.f i) f))^m).map
      (pullback.fst (C.f i) f) = (I.comap (C.f i))^m) :
    ((I.comap f)^m).map f = I^m := by
  apply le_antisymm
  · apply le_of_openCover C
    intro i
    have hi := comap_map_le_of_commSq ((I.comap f)^m) f
      (pullback.snd (C.f i) f) (C.f i) (pullback.fst (C.f i) f)
      (pullback.condition.symm)
    rw [comap_pow, ← Scheme.IdealSheafData.comap_comp, ← pullback.condition,
      Scheme.IdealSheafData.comap_comp, h i] at hi
    simpa only [comap_pow] using hi
  · rw [← comap_pow]
    exact (I^m).le_map_comap f
end
end MaximalSeshadri.IdealPullback
namespace MaximalSeshadri.PointBlowup
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MaximalSeshadri.Geometry MaximalSeshadri.AlgebraicJets MaximalSeshadri.IdealPullback
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
theorem point_power_contraction
    [Algebra.IsStandardSmoothOfRelativeDimension 2 K S] (ρ : S →ₐ[K] K)
    {B : Scheme} (π : B ⟶ Spec (.of S))
    (hπ : IsBlowup (specIdeal (RingHom.ker ρ)) π) (m : ℕ) :
    (((specIdeal (RingHom.ker ρ)).comap π)^m).map π =
      (specIdeal (RingHom.ker ρ))^m := by
  obtain ⟨x, s, hs, _, hj, hI⟩ := exists_centered_etale_point_chart 2 ρ
  let φ := (algebraMap S (Localization.Away s)).comp (MvPolynomial.aeval (R := K) x).toRingHom
  let a := Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away s)))
  let I := specIdeal (RingHom.ker ρ)
  let U : (Spec (.of S)).Opens := I.support.compl
  let obj : Bool → Scheme := fun b => if b then U.toScheme else Spec (.of (Localization.Away s))
  let map : (b : Bool) → obj b ⟶ Spec (.of S) := fun b => Bool.rec a U.ι b
  have cover : ∀ p : Spec (.of S), ∃ b y, map b y = p := by
    intro p
    by_cases hp : p ∈ (I.support : Set (Spec (.of S)))
    · have hq : RingHom.ker ρ ≤ p.asIdeal := by
        rw [show (I.support : Set (Spec (.of S))) = PrimeSpectrum.zeroLocus (RingHom.ker ρ)
          from specIdeal_support _] at hp
        exact (PrimeSpectrum.mem_zeroLocus p _).mp hp
      have hmax : (RingHom.ker ρ).IsMaximal := RingHom.ker_isMaximal_of_surjective ρ
        (fun c => ⟨algebraMap K S c, by simp⟩)
      have heq : p.asIdeal = RingHom.ker ρ := (hmax.eq_of_le p.isPrime.ne_top hq).symm
      have hm : s ∉ p.asIdeal := by simpa only [heq, RingHom.mem_ker] using hs
      have hp' : p ∈ Set.range a := by
        change p ∈ Set.range (PrimeSpectrum.comap (algebraMap S (Localization.Away s)))
        rw [PrimeSpectrum.localization_away_comap_range (Localization.Away s) s]
        exact hm
      obtain ⟨y, hy⟩ := hp'
      exact ⟨false, y, hy⟩
    · exact ⟨true, (⟨p, hp⟩ : U), rfl⟩
  let C : (Spec (.of S)).OpenCover := .mkOfCovers Bool obj map cover
    (by intro b; cases b <;> dsimp [map, obj] <;> infer_instance)
  apply power_contraction_of_openCover I π C m
  intro b
  cases b
  · change (((I.comap a).comap (pullback.fst a π))^m).map (pullback.fst a π) = (I.comap a)^m
    have he : I.comap a = specIdeal ((PlaneBlowup.originIdeal K).map φ) := by
      rw [specIdeal_comap]
      exact congrArg specIdeal hI
    rw [he]
    let : Algebra (PlaneBlowup.PlaneRing K) (Localization.Away s) := φ.toAlgebra
    have : Algebra.Etale (PlaneBlowup.PlaneRing K) (Localization.Away s) :=
      RingHom.etale_algebraMap.mp hj
    have hθ : IsBlowup (specIdeal ((PlaneBlowup.originIdeal K).map φ)) (pullback.fst a π) := by
      have hb : IsBlowup (I.comap a) (pullback.fst a π) := hπ.flat_baseChange a
      rwa [he] at hb
    rw [← specIdeal_pow]
    exact PlaneBlowup.blowup_power_contraction K hθ m
  · change (((I.comap U.ι).comap (pullback.fst U.ι π))^m).map (pullback.fst U.ι π) =
      (I.comap U.ι)^m
    have he : I.comap U.ι = ⊤ := by
      apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
      rw [Scheme.IdealSheafData.support_comap]
      ext p
      exact iff_false_intro p.property
    rw [he, Scheme.IdealSheafData.comap_top]
    simp only [← Scheme.IdealSheafData.one_eq_top, one_pow]
    exact Scheme.IdealSheafData.map_top (pullback.fst U.ι π)
end
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MaximalSeshadri.Geometry
variable {K : Type} [Field K] {X B : Scheme}
theorem rational_point_power_contraction (f : X ⟶ Spec (.of K))
    [SmoothOfRelativeDimension 2 f] (p : Spec (.of K) ⟶ X)
    (hp : p ≫ f = 𝟙 _) (π : B ⟶ X) (hπ : IsBlowup p.ker π) (m : ℕ) :
    ((p.ker.comap π)^m).map π = p.ker^m := by
  let point : Spec (.of K) := ⟨⊥, Ideal.isPrime_bot⟩
  let := isClosedImmersion_of_comp_eq_id f p hp
  obtain ⟨U, hU, V, hV, hxV, e, hg⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := 2) (f := f) (p point)
  have hUtop : U = ⊤ := by
    apply top_unique
    intro y _
    have hy : y = f (p point) := Subsingleton.elim _ _
    rw [hy]
    exact e hxV
  subst U
  let A := Γ(X, V)
  let g : CommRingCat.of K ⟶ A :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ V e
  have hng : RingHom.IsStandardSmoothOfRelativeDimension 2 g.hom := by
    let e₀ : K ≃+* Γ(Spec (CommRingCat.of K), ⊤) :=
      RingEquiv.ofBijective (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv)
    convert hg.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv e₀) using 1
    rfl
  algebraize [g.hom]
  let : Algebra.IsStandardSmoothOfRelativeDimension 2 K A := hng.toAlgebra
  let j := hV.fromSpec
  have hmap : Spec.map g = j ≫ f := by
    dsimp only [g]
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
    exact IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV e
  have hps : Set.range p ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    rw [show z = point from Subsingleton.elim _ _]
    rwa [hV.range_fromSpec]
  let l := IsOpenImmersion.lift j p hps
  have hlj : l ≫ j = p := IsOpenImmersion.lift_fac j p hps
  let q := Spec.preimage l
  have hq : Spec.map q = l := Spec.map_preimage l
  have hqg : g ≫ q = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hq, hmap, ← Category.assoc, hlj, hp, Spec.map_id]
  let ρ : A →ₐ[K] K :=
    { q.hom with commutes' := fun c => CategoryTheory.congr_fun hqg c }
  have hker : p.ker.comap j = IdealPullback.specIdeal (RingHom.ker ρ) := by
    have sq := IsOpenImmersion.isPullback_lift_id p j hps
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion p j,
      ← Scheme.Hom.ker_comp_of_isIso sq.isoPullback.hom,
      sq.isoPullback_hom_fst]
    change l.ker = _
    rw [← hq]
    exact IdealPullback.specMap_ker q.hom
  let W : X.Opens := p.ker.support.compl
  let obj : Bool → Scheme := fun b => if b then W.toScheme else Spec A
  let map : (b : Bool) → obj b ⟶ X := fun b => Bool.rec j W.ι b
  have cover : ∀ x : X, ∃ b y, map b y = x := by
    intro x
    by_cases hx : x ∈ (p.ker.support : Set X)
    · rw [Scheme.Hom.support_ker, p.isClosedEmbedding.isClosed_range.closure_eq] at hx
      obtain ⟨y, hy⟩ := hps hx
      exact ⟨false, y, hy⟩
    · exact ⟨true, (⟨x, hx⟩ : W), rfl⟩
  let C : X.OpenCover := .mkOfCovers Bool obj map cover
    (by intro b; cases b <;> dsimp [map, obj] <;> infer_instance)
  apply IdealPullback.power_contraction_of_openCover p.ker π C m
  intro b
  cases b
  · change (((p.ker.comap j).comap (pullback.fst j π))^m).map (pullback.fst j π) =
      (p.ker.comap j)^m
    rw [hker]
    exact point_power_contraction ρ _ (by simpa only [hker] using hπ.flat_baseChange j) m
  · change (((p.ker.comap W.ι).comap (pullback.fst W.ι π))^m).map (pullback.fst W.ι π) =
      (p.ker.comap W.ι)^m
    have he : p.ker.comap W.ι = ⊤ := by
      apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
      rw [Scheme.IdealSheafData.support_comap]
      ext x
      exact iff_false_intro x.property
    rw [he, Scheme.IdealSheafData.comap_top]
    simp only [← Scheme.IdealSheafData.one_eq_top, one_pow]
    exact Scheme.IdealSheafData.map_top (pullback.fst W.ι π)
end
end MaximalSeshadri.PointBlowup
end
end
section -- MOD 53: OAI.AlgebraicGeometry.Seshadri.Blowup.FiniteCenters
section
namespace MaximalSeshadri.FinitePointBlowup
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Geometry
variable {K : Type} [Field K] {X B : Scheme.{0}}
lemma comap_mul_open {Y : Scheme.{0}} (I J : X.IdealSheafData)
    (f : Y ⟶ X) [IsOpenImmersion f] :
    (I * J).comap f = I.comap f * J.comap f := by
  ext U : 2
  let V : X.affineOpens := ⟨f ''ᵁ U.1, U.2.image_of_isOpenImmersion f⟩
  have e : U.1 ≤ f ⁻¹ᵁ V.1 := fun x hx => ⟨x, hx, rfl⟩
  rw [IdealPullback.comap_ideal _ f U V e]
  change ((I.ideal V) * (J.ideal V)).map _ = _
  rw [Ideal.map_mul]
  simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
    IdealPullback.comap_ideal _ f U V e]
lemma comap_prod_open {Y : Scheme.{0}} {α : Type} (s : Finset α)
    (I : α → X.IdealSheafData) (f : Y ⟶ X) [IsOpenImmersion f] :
    (∏ i ∈ s, I i).comap f = ∏ i ∈ s, (I i).comap f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.prod_insert ha, comap_mul_open, ih]
lemma comap_eq_top_of_disjoint (I : X.IdealSheafData) (U : X.Opens)
    (h : Disjoint (I.support : Set X) U) : I.comap U.ι = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  rw [Scheme.IdealSheafData.support_comap]
  ext x
  change x.val ∈ I.support ↔ False
  exact iff_false_intro (fun hx => Set.disjoint_left.mp h hx x.property)
variable {α : Type} [Fintype α]
variable (p : α → (Spec (.of K) ⟶ X))
public def pointCentre : X.IdealSheafData := ∏ i, (p i).ker
public def pointOpen (i : α) : X.Opens :=
  (⨆ j : {j : α // j ≠ i}, (p j).ker.support).compl
public def outsideOpen : X.Opens := (pointCentre p).support.compl
omit [Fintype α] in
lemma pointOpen_comap_other (i j : α) (hji : j ≠ i) :
    (p j).ker.comap (pointOpen p i).ι = ⊤ := by
  apply comap_eq_top_of_disjoint
  apply Set.disjoint_left.mpr
  intro x hx hxU
  exact hxU (show x ∈ (⨆ j : {j : α // j ≠ i}, (p j).ker.support) from
    (le_iSup (fun j : {j : α // j ≠ i} => (p j).ker.support) ⟨j, hji⟩) hx)
lemma pointOpen_comap_centre (i : α) :
    (pointCentre p).comap (pointOpen p i).ι = (p i).ker.comap (pointOpen p i).ι := by
  classical
  rw [pointCentre, comap_prod_open]
  exact Finset.prod_eq_single i (fun j _ hji => by
    simpa only [Scheme.IdealSheafData.one_eq_top] using pointOpen_comap_other p i j hji)
    (by simp)
lemma outside_comap_centre : (pointCentre p).comap (outsideOpen p).ι = ⊤ := by
  apply comap_eq_top_of_disjoint
  exact disjoint_compl_right
lemma mem_finite_iSup_closed {β : Type} [Finite β] (C : β → Closeds X) (x : X) :
    x ∈ (⨆ i, C i) ↔ ∃ i, x ∈ C i := by
  let D : Closeds X := ⟨⋃ i, (C i : Set X), isClosed_iUnion_of_finite fun i => (C i).isClosed⟩
  have he : (⨆ i, C i) = D := by
    apply le_antisymm
    · exact iSup_le (fun i y hy => Set.mem_iUnion.mpr ⟨i, hy⟩)
    · intro y hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      exact (le_iSup C i) hi
  rw [he]
  exact Set.mem_iUnion
lemma mem_pointOpen (i : α) (x : X) :
    x ∈ pointOpen p i ↔ ∀ j, j ≠ i → x ∉ (p j).ker.support := by
  change (¬ x ∈ (⨆ j : {j : α // j ≠ i}, (p j).ker.support)) ↔ _
  rw [mem_finite_iSup_closed]
  simp
lemma mem_centre_support (x : X) :
    x ∈ (pointCentre p).support ↔ ∃ i, x ∈ (p i).ker.support := by
  classical
  suffices h : ∀ s : Finset α, x ∈ (∏ i ∈ s, (p i).ker).support ↔
      ∃ i ∈ s, x ∈ (p i).ker.support by
    simpa only [Finset.mem_univ, true_and, pointCentre] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    change False ↔ ∃ i ∈ (∅ : Finset α), x ∈ (p i).ker.support
    simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul]
    change (x ∈ (p a).ker.support ∨ x ∈ (∏ i ∈ s, (p i).ker).support) ↔ _
    rw [ih]
    constructor
    · rintro (h | ⟨i, hi, hx⟩)
      · exact ⟨a, Finset.mem_insert_self .., h⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, hx⟩
    · rintro ⟨i, hi, hx⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inl hx
      · exact Or.inr ⟨i, hi, hx⟩
variable (f : X ⟶ Spec (.of K)) (hp : ∀ i, p i ≫ f = 𝟙 _)
include hp
omit [Fintype α] in
lemma point_support (i : α) : ((p i).ker.support : Set X) =
    {p i (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of K))} := by
  let : IsClosedImmersion (p i) := isClosedImmersion_of_comp_eq_id f (p i) (hp i)
  rw [Scheme.Hom.support_ker, (p i).isClosedEmbedding.isClosed_range.closure_eq]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact congrArg (p i) (Subsingleton.elim _ _)
  · rintro rfl
    exact ⟨_, rfl⟩
variable (hd : Function.Injective (fun i =>
  p i (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of K))))
include hd
lemma point_mem_own_open (i : α) (z : Spec (.of K)) : p i z ∈ pointOpen p i := by
  rw [mem_pointOpen]
  intro j hji
  change p i z ∉ ((p j).ker.support : Set X)
  rw [point_support p f hp j]
  intro h
  apply hji
  apply hd
  exact (show p i (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of K)) = p j _ from
    (congrArg (p i) (Subsingleton.elim _ z)).trans h).symm
public def pointCover : X.OpenCover :=
  .mkOfCovers (Option α)
    (fun i => (i.elim (outsideOpen p) (pointOpen p)).toScheme)
    (fun i => (i.elim (outsideOpen p) (pointOpen p)).ι)
    (by
      intro x
      by_cases hx : x ∈ (pointCentre p).support
      · obtain ⟨i, hi⟩ := (mem_centre_support p x).mp hx
        change x ∈ ((p i).ker.support : Set X) at hi
        rw [point_support p f hp i] at hi
        subst x
        exact ⟨some i, ⟨_, point_mem_own_open p f hp hd i _⟩, rfl⟩
      · exact ⟨none, ⟨x, hx⟩, rfl⟩)
    (by intro i; exact inferInstance)
theorem smooth_finite_point_blowup [SmoothOfRelativeDimension 2 f]
    (π : B ⟶ X) (hπ : IsBlowup (pointCentre p) π) :
    SmoothOfRelativeDimension 2 (π ≫ f) := by
  let C := pointCover p f hp hd
  let : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 2) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (@RingHom.IsStandardSmoothOfRelativeDimension 2))
  apply IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension.{0} 2)
    (C.pullback₁ π)
  change ∀ a : Option α, SmoothOfRelativeDimension 2
    (pullback.fst π (C.f a) ≫ π ≫ f)
  intro a
  cases a with
  | none =>
    change SmoothOfRelativeDimension 2
      (pullback.fst π (outsideOpen p).ι ≫ π ≫ f)
    rw [← Category.assoc, pullback.condition, Category.assoc]
    have : IsIso (pullback.fst (outsideOpen p).ι π) := hπ.isIso_over_complement
    have : IsIso (pullback.snd π (outsideOpen p).ι) := by
      rw [← pullbackSymmetry_hom_comp_fst π (outsideOpen p).ι]
      infer_instance
    have : SmoothOfRelativeDimension 2 ((outsideOpen p).ι ≫ f) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 2) _)
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 2) _)
  | some i =>
    let U := pointOpen p i
    have hps : Set.range (p i) ⊆ Set.range U.ι := by
      rintro _ ⟨z, rfl⟩
      exact ⟨⟨_, point_mem_own_open p f hp hd i z⟩, rfl⟩
    let l := IsOpenImmersion.lift U.ι (p i) hps
    have hlj : l ≫ U.ι = p i := IsOpenImmersion.lift_fac U.ι (p i) hps
    have hl : l ≫ (U.ι ≫ f) = 𝟙 _ := by rw [← Category.assoc, hlj, hp]
    have : IsClosedImmersion (p i) := isClosedImmersion_of_comp_eq_id f (p i) (hp i)
    have hker : (p i).ker.comap U.ι = l.ker := by
      have sq := IsOpenImmersion.isPullback_lift_id (p i) U.ι hps
      rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (p i) U.ι,
        ← Scheme.Hom.ker_comp_of_isIso sq.isoPullback.hom,
        sq.isoPullback_hom_fst]
    have : SmoothOfRelativeDimension 2 (U.ι ≫ f) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 2) _)
    have hs : SmoothOfRelativeDimension 2 (pullback.fst U.ι π ≫ U.ι ≫ f) := by
      apply PointBlowup.smooth_rational_point_blowup (U.ι ≫ f) l hl
      have he : (pointCentre p).comap U.ι = l.ker :=
        (pointOpen_comap_centre p i).trans hker
      simpa only [he] using hπ.open_baseChange U.ι
    change SmoothOfRelativeDimension 2 (pullback.fst π U.ι ≫ π ≫ f)
    rw [← Category.assoc, pullback.condition, Category.assoc,
      ← pullbackSymmetry_hom_comp_fst π U.ι, Category.assoc]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 2) _)
theorem exceptional_invertible (π : B ⟶ X) (hπ : IsBlowup (pointCentre p) π) (i : α) :
    InvertiblePullbackIdeal (p i).ker π := by
  let C := pointCover p f hp hd
  apply InvertibleLocal.invertible_of_cover (p i).ker π (C.pullback₁ π)
  change ∀ a : Option α, InvertiblePullbackIdeal (p i).ker
    (pullback.fst π (C.f a) ≫ π)
  intro a
  have : IsOpenImmersion (C.f a) := C.map_prop a
  have hInv : InvertiblePullbackIdeal (pointCentre p) (pullback.fst π (C.f a) ≫ π) :=
    InvertibleLocal.invertible_restrict_general _ π hπ.1 (pullback.fst π (C.f a))
  cases a with
  | none =>
    change InvertiblePullbackIdeal (p i).ker (pullback.fst π (outsideOpen p).ι ≫ π)
    have he : (p i).ker.comap (outsideOpen p).ι = ⊤ := by
      apply comap_eq_top_of_disjoint
      apply Set.disjoint_left.mpr
      intro x hx hxU
      exact hxU ((mem_centre_support p x).mpr ⟨i, hx⟩)
    apply (InvertibleLocal.invertible_congr (I' := ⊤)
      (f' := pullback.fst π (outsideOpen p).ι ≫ π) ?_).mpr
      (invertible_top _)
    rw [pullback.condition, Scheme.IdealSheafData.comap_comp, he]
    simp
  | some j =>
    change InvertiblePullbackIdeal (p i).ker (pullback.fst π (pointOpen p j).ι ≫ π)
    by_cases hij : i = j
    · subst j
      apply (InvertibleLocal.invertible_congr (I' := pointCentre p)
        (f' := pullback.fst π (pointOpen p i).ι ≫ π) ?_).mpr hInv
      rw [pullback.condition, Scheme.IdealSheafData.comap_comp,
        Scheme.IdealSheafData.comap_comp, pointOpen_comap_centre]
    · apply (InvertibleLocal.invertible_congr (I' := ⊤)
        (f' := pullback.fst π (pointOpen p j).ι ≫ π) ?_).mpr
        (invertible_top _)
      rw [pullback.condition, Scheme.IdealSheafData.comap_comp,
        pointOpen_comap_other p j i hij]
      simp
end
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Geometry
variable {K : Type} [Field K] {X B : Scheme.{0}}
variable {α : Type} [Fintype α]
variable (p : α → (Spec (.of K) ⟶ X))
variable (f : X ⟶ Spec (.of K)) (hp : ∀ i, p i ≫ f = 𝟙 _)
variable (hd : Function.Injective (fun i =>
  p i (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of K))))
include hp hd
theorem finite_point_power_contraction [SmoothOfRelativeDimension 2 f]
    (π : B ⟶ X) (hπ : IsBlowup (pointCentre p) π) (m : ℕ) :
    (((pointCentre p).comap π)^m).map π = (pointCentre p)^m := by
  let C := pointCover p f hp hd
  apply IdealPullback.power_contraction_of_openCover (pointCentre p) π C m
  intro a
  cases a with
  | none =>
    change ((((pointCentre p).comap (outsideOpen p).ι).comap
      (pullback.fst (outsideOpen p).ι π))^m).map (pullback.fst (outsideOpen p).ι π) =
      ((pointCentre p).comap (outsideOpen p).ι)^m
    rw [outside_comap_centre, Scheme.IdealSheafData.comap_top]
    simp only [← Scheme.IdealSheafData.one_eq_top, one_pow]
    exact Scheme.IdealSheafData.map_top (pullback.fst (outsideOpen p).ι π)
  | some i =>
    let U := pointOpen p i
    have hps : Set.range (p i) ⊆ Set.range U.ι := by
      rintro _ ⟨z, rfl⟩
      exact ⟨⟨_, point_mem_own_open p f hp hd i z⟩, rfl⟩
    let l := IsOpenImmersion.lift U.ι (p i) hps
    have hlj : l ≫ U.ι = p i := IsOpenImmersion.lift_fac U.ι (p i) hps
    have hl : l ≫ (U.ι ≫ f) = 𝟙 _ := by rw [← Category.assoc, hlj, hp]
    have : IsClosedImmersion (p i) := isClosedImmersion_of_comp_eq_id f (p i) (hp i)
    have hker : (p i).ker.comap U.ι = l.ker := by
      have sq := IsOpenImmersion.isPullback_lift_id (p i) U.ι hps
      rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (p i) U.ι,
        ← Scheme.Hom.ker_comp_of_isIso sq.isoPullback.hom,
        sq.isoPullback_hom_fst]
    have he : (pointCentre p).comap U.ι = l.ker :=
      (pointOpen_comap_centre p i).trans hker
    have : SmoothOfRelativeDimension 2 (U.ι ≫ f) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 2) _)
    change ((((pointCentre p).comap U.ι).comap (pullback.fst U.ι π))^m).map
      (pullback.fst U.ι π) = ((pointCentre p).comap U.ι)^m
    rw [he]
    exact PointBlowup.rational_point_power_contraction (U.ι ≫ f) l hl _
      (by simpa only [he] using hπ.open_baseChange U.ι) m
end
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Geometry
variable {K : Type} [Field K] {X B : Scheme.{0}}
variable {α : Type} [Fintype α]
variable (p : α → (Spec (.of K) ⟶ X))
variable (f : X ⟶ Spec (.of K)) (hp : ∀ i, p i ≫ f = 𝟙 _)
variable (hd : Function.Injective (fun i =>
  p i (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of K))))
include hp hd in
omit [Fintype α] in
lemma point_ideals_sup (i j : α) (hij : i ≠ j) : (p i).ker ⊔ (p j).ker = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  rw [Scheme.IdealSheafData.support_sup]
  ext x
  change (x ∈ ((p i).ker.support : Set X) ∧ x ∈ ((p j).ker.support : Set X)) ↔ False
  rw [point_support p f hp i, point_support p f hp j]
  exact iff_false_intro (fun h => hij (hd (h.1.symm.trans h.2)))
public def idealEvaluation (U : X.affineOpens) : X.IdealSheafData →* Ideal Γ(X, U.1) where
  toFun I := I.ideal U
  map_one' := by simp only [Scheme.IdealSheafData.one_eq_top,
    Scheme.IdealSheafData.ideal_top, Pi.top_apply, Ideal.one_eq_top]
  map_mul' _ _ := rfl
include hp hd in
theorem point_powers_prod_eq_inf (m : α → ℕ) :
    (∏ i, (p i).ker ^ m i) = ⨅ i, (p i).ker ^ m i := by
  classical
  ext U : 2
  change idealEvaluation U (∏ i, (p i).ker ^ m i) = _
  rw [map_prod]
  change (∏ i, ((p i).ker^m i).ideal U) = (⨅ i, (p i).ker^m i).ideal U
  simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  apply (Ideal.prod_eq_iInf_of_pairwise_isCoprime ?_).trans (by simp)
  intro i _ j _ hij
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply Ideal.pow_sup_pow_eq_top
  exact congrArg (fun I : X.IdealSheafData => I.ideal U) (point_ideals_sup p f hp hd i j hij)
include hp hd in
theorem point_centre_power_eq_inf (m : ℕ) :
    (pointCentre p)^m = ⨅ i, (p i).ker^m := by
  rw [pointCentre, ← Finset.prod_pow]
  exact point_powers_prod_eq_inf p f hp hd (fun _ => m)
end
end MaximalSeshadri.FinitePointBlowup
namespace MaximalSeshadri.IdealPullback
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
variable {X Y : Scheme}
lemma comap_mul (I J : X.IdealSheafData) (f : Y ⟶ X) :
    (I*J).comap f = (I.comap f)*(J.comap f) := by
  have hc : ∀ y : Y, ∃ (U : Y.affineOpens) (V : X.affineOpens),
      y ∈ U.1 ∧ U.1 ≤ f ⁻¹ᵁ V.1 := by
    intro y
    obtain ⟨V, hV, hyV, _⟩ := exists_isAffineOpen_mem_and_subset
      (show f y ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨U, hU, hyU, hUV⟩ := exists_isAffineOpen_mem_and_subset
      (show y ∈ f ⁻¹ᵁ V from hyV)
    exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hyU, hUV⟩
  choose U V hy hUV using hc
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U
  · apply top_unique
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, hy y⟩
  · intro y
    rw [comap_ideal (I*J) f (U y) (V y) (hUV y)]
    change (I.ideal (V y)*J.ideal (V y)).map _ =
      ((I.comap f).ideal (U y))*((J.comap f).ideal (U y))
    rw [Ideal.map_mul, comap_ideal I f (U y) (V y) (hUV y),
      comap_ideal J f (U y) (V y) (hUV y)]
lemma comap_prod {α : Type*} (s : Finset α) (I : α → X.IdealSheafData) (f : Y ⟶ X) :
    (∏ i ∈ s, I i).comap f = ∏ i ∈ s, (I i).comap f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.prod_insert ha, comap_mul, ih]
end
end MaximalSeshadri.IdealPullback
namespace MaximalSeshadri.FinitePointBlowup
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Geometry
variable {K : Type} [Field K] {X B : Scheme.{0}}
variable {α : Type} [Fintype α]
variable (p : α → (Spec (.of K) ⟶ X))
lemma pointOpen_comap_weighted (m : α → ℕ) (i : α) :
    (∏ j, (p j).ker ^ m j).comap (pointOpen p i).ι =
      ((p i).ker.comap (pointOpen p i).ι) ^ m i := by
  classical
  rw [comap_prod_open]
  simp only [IdealPullback.comap_pow]
  apply Finset.prod_eq_single i
  · intro j _ hji
    rw [pointOpen_comap_other p i j hji]
    exact one_pow _
  · simp
lemma outside_comap_point (i : α) : (p i).ker.comap (outsideOpen p).ι = ⊤ := by
  apply comap_eq_top_of_disjoint
  apply Set.disjoint_left.mpr
  intro x hxi hxo
  exact hxo ((mem_centre_support p x).mpr ⟨i, hxi⟩)
lemma outside_comap_weighted (m : α → ℕ) :
    (∏ i, (p i).ker ^ m i).comap (outsideOpen p).ι = ⊤ := by
  rw [comap_prod_open]
  simp only [IdealPullback.comap_pow, outside_comap_point,
    ← Scheme.IdealSheafData.one_eq_top, one_pow, Finset.prod_const_one]
variable (f : X ⟶ Spec (.of K)) (hp : ∀ i, p i ≫ f = 𝟙 _)
variable (hd : Function.Injective (fun i =>
  p i (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of K))))
include hp hd in
theorem weighted_power_contraction [SmoothOfRelativeDimension 2 f]
    (π : B ⟶ X) (hπ : IsBlowup (pointCentre p) π) (m : α → ℕ) :
    (∏ i, ((p i).ker.comap π) ^ m i).map π = ⨅ i, (p i).ker ^ m i := by
  classical
  let I : X.IdealSheafData := ∏ i, (p i).ker ^ m i
  have hI : (I.comap π).map π = I := by
    let C := pointCover p f hp hd
    suffices hh : ((I.comap π)^1).map π = I^1 by simpa only [pow_one] using hh
    apply IdealPullback.power_contraction_of_openCover I π C 1
    dsimp only [C, pointCover]
    intro a
    cases a with
    | none =>
      suffices hh : (((I.comap (outsideOpen p).ι).comap
        (pullback.fst (outsideOpen p).ι π))^1).map (pullback.fst (outsideOpen p).ι π) =
          (I.comap (outsideOpen p).ι)^1 by exact hh
      rw [pow_one, pow_one, show I.comap (outsideOpen p).ι = ⊤ from
        outside_comap_weighted p m, Scheme.IdealSheafData.comap_top]
      exact Scheme.IdealSheafData.map_top (pullback.fst (outsideOpen p).ι π)
    | some i =>
      let U := pointOpen p i
      have hps : Set.range (p i) ⊆ Set.range U.ι := by
        rintro _ ⟨z, rfl⟩
        exact ⟨⟨_, point_mem_own_open p f hp hd i z⟩, rfl⟩
      let l := IsOpenImmersion.lift U.ι (p i) hps
      have hlj : l ≫ U.ι = p i := IsOpenImmersion.lift_fac U.ι (p i) hps
      have hl : l ≫ (U.ι ≫ f) = 𝟙 _ := by rw [← Category.assoc, hlj, hp]
      have : IsClosedImmersion (p i) := isClosedImmersion_of_comp_eq_id f (p i) (hp i)
      have hker : (p i).ker.comap U.ι = l.ker := by
        have sq := IsOpenImmersion.isPullback_lift_id (p i) U.ι hps
        rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (p i) U.ι,
          ← Scheme.Hom.ker_comp_of_isIso sq.isoPullback.hom,
          sq.isoPullback_hom_fst]
      have he : (pointCentre p).comap U.ι = l.ker :=
        (pointOpen_comap_centre p i).trans hker
      have : SmoothOfRelativeDimension 2 (U.ι ≫ f) :=
        inferInstanceAs (SmoothOfRelativeDimension (0 + 2) _)
      suffices hh : (((I.comap U.ι).comap (pullback.fst U.ι π))^1).map
        (pullback.fst U.ι π) = (I.comap U.ι)^1 by exact hh
      rw [pow_one, pow_one, show I.comap U.ι = (l.ker)^m i from
        (pointOpen_comap_weighted p m i).trans (congrArg (fun J => J^m i) hker),
        IdealPullback.comap_pow]
      exact PointBlowup.rational_point_power_contraction (U.ι ≫ f) l hl _
        (by simpa only [he] using hπ.open_baseChange U.ι) (m i)
  have he : I.comap π = ∏ i, ((p i).ker.comap π)^m i := by
    rw [show I = ∏ i, (p i).ker^m i from rfl, IdealPullback.comap_prod]
    simp only [IdealPullback.comap_pow]
  rw [← he, hI]
  exact point_powers_prod_eq_inf p f hp hd m
end
end MaximalSeshadri.FinitePointBlowup
end
end
section -- MOD 54: OAI.AlgebraicGeometry.Seshadri.Configurations.SmoothRationalPoints
section
noncomputable section
section
namespace MaximalSeshadri
noncomputable section
open Cardinal
theorem algebraic_of_countable_presentation
    {F E σ : Type} [Field F] [Uncountable F] [Field E] [Algebra F E]
    [Countable σ] (φ : MvPolynomial σ F →ₐ[F] E) (hφ : Function.Surjective φ) :
    Algebra.IsAlgebraic F E := by
  constructor
  intro x
  by_contra hx
  have hLI := (show Transcendental F x from hx).linearIndependent_sub_inv
  have hrank : Module.rank F E ≤ ℵ₀ := by
    calc
      _ ≤ Module.rank F (MvPolynomial σ F) :=
        LinearMap.rank_le_of_surjective φ.toLinearMap hφ
      _ = #(σ →₀ ℕ) := MvPolynomial.rank_eq
      _ ≤ ℵ₀ := Cardinal.mk_le_aleph0
  exact (not_le_of_gt (Cardinal.aleph0_lt_mk (α := F)))
    (hLI.cardinal_le_rank.trans hrank)
theorem point_of_countable_presentation
    {F A σ : Type} [Field F] [IsAlgClosed F] [Uncountable F]
    [CommRing A] [Nontrivial A] [Algebra F A] [Countable σ]
    (φ : MvPolynomial σ F →ₐ[F] A) (hφ : Function.Surjective φ) :
    Nonempty (A →ₐ[F] F) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let : m.IsMaximal := hm
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let q : A →ₐ[F] A ⧸ m := Ideal.Quotient.mkₐ F m
  let ψ : MvPolynomial σ F →ₐ[F] A ⧸ m := q.comp φ
  have hψ : Function.Surjective ψ :=
    (Ideal.Quotient.mk_surjective).comp hφ
  let : Algebra.IsAlgebraic F (A ⧸ m) :=
    algebraic_of_countable_presentation ψ hψ
  exact ⟨(IsAlgClosed.lift : (A ⧸ m) →ₐ[F] F).comp q⟩
theorem point_avoiding_sequence_of_countable_presentation
    {F A σ : Type} [Field F] [IsAlgClosed F] [Uncountable F]
    [CommRing A] [IsDomain A] [Algebra F A] [Countable σ]
    (φ : MvPolynomial σ F →ₐ[F] A) (hφ : Function.Surjective φ)
    (a : ℕ → A) (ha : ∀ n, a n ≠ 0) :
    ∃ f : A →ₐ[F] F, ∀ n, f (a n) ≠ 0 := by
  classical
  let S : Submonoid A := Submonoid.closure (Set.range a)
  have hcount : (S : Set A).Countable := by
    change ((Submonoid.closure (Set.range a) : Submonoid A) : Set A).Countable
    rw [← FreeMonoid.mrange_lift, MonoidHom.coe_mrange]
    exact Set.countable_range _
  let : Countable S := hcount.to_subtype
  have hden : S ≤ nonZeroDivisors A := by
    apply Submonoid.closure_le.mpr
    rintro b ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (ha n)
  let B := Localization S
  let : IsDomain B := IsLocalization.isDomain_localization hden
  let j : A →ₐ[F] B := IsScalarTower.toAlgHom F A B
  let vals : σ ⊕ S → B := Sum.elim (fun i => j (φ (MvPolynomial.X i)))
    (fun s => IsLocalization.mk' B 1 s)
  let ψ : MvPolynomial (σ ⊕ S) F →ₐ[F] B := MvPolynomial.aeval vals
  have hre : ψ.comp (MvPolynomial.rename Sum.inl) = j.comp φ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [ψ, vals]
  have hψ : Function.Surjective ψ := by
    intro z
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq S z
    obtain ⟨p, rfl⟩ := hφ b
    refine ⟨MvPolynomial.rename Sum.inl p * MvPolynomial.X (Sum.inr s), ?_⟩
    rw [map_mul]
    have he := DFunLike.congr_fun hre p
    change ψ (MvPolynomial.rename Sum.inl p) = j (φ p) at he
    rw [he]
    simp only [ψ, MvPolynomial.aeval_X, vals, Sum.elim_inr]
    exact (IsLocalization.mk'_eq_mul_mk'_one _ _).symm
  obtain ⟨g⟩ := point_of_countable_presentation ψ hψ
  refine ⟨g.comp j, fun n => ?_⟩
  let s : S := ⟨a n, Submonoid.subset_closure ⟨n, rfl⟩⟩
  exact ((IsLocalization.map_units B s).map g.toMonoidHom).ne_zero
theorem point_avoiding_sequence
    {F A : Type} [Field F] [IsAlgClosed F] [Uncountable F]
    [CommRing A] [IsDomain A] [Algebra F A] [Algebra.FiniteType F A]
    (a : ℕ → A) (ha : ∀ n, a n ≠ 0) :
    ∃ f : A →ₐ[F] F, ∀ n, f (a n) ≠ 0 := by
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType F A)
  exact point_avoiding_sequence_of_countable_presentation φ hφ a ha
theorem rational_point_outside_countable_closed
    {F A : Type} [Field F] [IsAlgClosed F] [Uncountable F]
    [CommRing A] [IsDomain A] [Algebra F A] [Algebra.FiniteType F A]
    (Z : ℕ → Set (PrimeSpectrum A)) (hclosed : ∀ n, IsClosed (Z n))
    (hproper : ∀ n, Z n ≠ Set.univ) :
    ∃ f : A →ₐ[F] F, ∀ n,
      (⟨RingHom.ker f, RingHom.ker_isPrime f⟩ : PrimeSpectrum A) ∉ Z n := by
  classical
  choose I hI using fun n => (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (Z n)).mp
    (hclosed n)
  have hIbot (n : ℕ) : I n ≠ ⊥ := by
    intro heq
    apply hproper n
    rw [hI n, heq, PrimeSpectrum.zeroLocus_bot]
  have hex (n : ℕ) : ∃ a, a ∈ I n ∧ a ≠ 0 := by
    by_contra h
    apply hIbot n
    apply le_antisymm _ bot_le
    intro a ha
    simp only [Ideal.mem_bot]
    by_contra hn
    exact h ⟨a, ha, hn⟩
  choose a ha hane using hex
  obtain ⟨f, hf⟩ := point_avoiding_sequence (F := F) a hane
  refine ⟨f, fun n hn => hf n ?_⟩
  rw [hI n] at hn
  exact hn (ha n)
end
noncomputable section
open scoped TensorProduct
lemma smooth_positive_dimension_nontrivial_kernel
    {F A : Type} [Field F] [CommRing A] [Nontrivial A] [Algebra F A]
    (n : ℕ) (hn : 0 < n) [Algebra.IsStandardSmoothOfRelativeDimension n F A]
    (p : A →ₐ[F] F) : ∃ a : A, a ≠ 0 ∧ p a = 0 := by
  classical
  by_contra h
  have hi : Function.Injective p := by
    intro a b hab
    apply sub_eq_zero.mp
    by_contra hab'
    exact h ⟨a - b, hab', by simp [hab]⟩
  have hs : Function.Surjective p := fun a => ⟨algebraMap F A a, p.commutes a⟩
  let e : A ≃ₐ[F] F := AlgEquiv.ofBijective p ⟨hi, hs⟩
  let : Algebra.FormallyUnramified F A := Algebra.FormallyUnramified.of_equiv e.symm
  have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := F) (S := A) n
  rw [rank_subsingleton'] at hr
  have : n = 0 := by exact_mod_cast hr.symm
  omega
theorem smooth_affine_uncountable_rational_points
    {F A : Type} [Field F] [IsAlgClosed F] [Uncountable F]
    [CommRing A] [IsDomain A] [Algebra F A]
    (n : ℕ) (hn : 0 < n) [Algebra.IsStandardSmoothOfRelativeDimension n F A] :
    Uncountable (A →ₐ[F] F) := by
  classical
  let : Algebra.IsStandardSmooth F A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  let : Algebra.FiniteType F A := inferInstance
  obtain ⟨p, _⟩ := point_avoiding_sequence (F := F) (A := A) (fun _ => 1)
    (fun _ => one_ne_zero)
  let : Nonempty (A →ₐ[F] F) := ⟨p⟩
  apply not_countable_iff.mp
  intro hcount
  let := hcount
  obtain ⟨q, hq⟩ := exists_surjective_nat (A →ₐ[F] F)
  choose a hane ha using fun k => smooth_positive_dimension_nontrivial_kernel n hn (q k)
  obtain ⟨p', hp'⟩ := point_avoiding_sequence (F := F) a hane
  obtain ⟨k, rfl⟩ := hq p'
  exact hp' k (ha k)
theorem rational_kernel_injective {F A : Type} [Field F] [CommRing A] [Algebra F A] :
    Function.Injective (fun p : A →ₐ[F] F => RingHom.ker p.toRingHom) := by
  intro p q h
  ext a
  have hzero : a - algebraMap F A (q a) ∈ RingHom.ker q.toRingHom := by
    simp
  change RingHom.ker p.toRingHom = RingHom.ker q.toRingHom at h
  rw [← h] at hzero
  simpa [sub_eq_zero] using hzero
end
end MaximalSeshadri
namespace MaximalSeshadri
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
public def fieldPoint (F : Type) [Field F] : Spec (CommRingCat.of F) :=
  ⟨⊥, Ideal.isPrime_bot⟩
theorem smooth_scheme_uncountable_rational_points
    {F : Type} [Field F] [IsAlgClosed F] [Uncountable F]
    {X : Scheme} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of F))
    (n : ℕ) (hn : 0 < n) [SmoothOfRelativeDimension n f] :
    ¬ (Set.range fun p : {p : Spec (CommRingCat.of F) ⟶ X // p ≫ f = 𝟙 _} =>
      p.val (fieldPoint F)).Countable := by
  classical
  let x : X := Classical.ofNonempty
  obtain ⟨U, hU, V, hV, hxV, e, hg⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := n) (f := f) x
  have hUtop : U = ⊤ := by
    apply top_unique
    intro y _
    have hy : y = f x := Subsingleton.elim _ _
    simpa only [Scheme.Hom.mem_preimage, hy] using e hxV
  subst U
  let : Nonempty V := ⟨⟨x, hxV⟩⟩
  let A := Γ(X, V)
  let g : CommRingCat.of F ⟶ A :=
    (Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ f.appLE ⊤ V e
  have hng : RingHom.IsStandardSmoothOfRelativeDimension n g.hom := by
    let e₀ : F ≃+* Γ(Spec (CommRingCat.of F), ⊤) :=
      RingEquiv.ofBijective (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of F)).inv)
    have he := RingHom.IsStandardSmoothOfRelativeDimension.equiv e₀
    exact (by rw [show g.hom = (f.appLE ⊤ V e).hom.comp e₀.toRingHom from rfl]; simpa [Nat.add_zero] using hg.comp he)
  algebraize [g.hom]
  let : Algebra.IsStandardSmoothOfRelativeDimension n F A := hng.toAlgebra
  let : Uncountable (A →ₐ[F] F) := smooth_affine_uncountable_rational_points n hn
  have hmap : Spec.map g = hV.fromSpec ≫ f := by
    dsimp only [g]
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
    exact IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV e
  let p (φ : A →ₐ[F] F) : {p : Spec (CommRingCat.of F) ⟶ X // p ≫ f = 𝟙 _} :=
    ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hV.fromSpec, by
      rw [Category.assoc, ← hmap, ← Spec.map_comp, ← Spec.map_id]
      congr 1
      apply CommRingCat.hom_ext
      exact φ.comp_algebraMap⟩
  have hi : Function.Injective (fun φ : A →ₐ[F] F => (p φ).val (fieldPoint F)) := by
    intro φ ψ h
    apply rational_kernel_injective
    have heq :
        (⟨RingHom.ker φ.toRingHom, RingHom.ker_isPrime φ.toRingHom⟩ : PrimeSpectrum A) =
        (⟨RingHom.ker ψ.toRingHom, RingHom.ker_isPrime ψ.toRingHom⟩ : PrimeSpectrum A) :=
      hV.fromSpec.isOpenEmbedding.injective h
    exact congrArg PrimeSpectrum.asIdeal heq
  intro hcount
  let : Countable (Set.range fun q : {q : Spec (CommRingCat.of F) ⟶ X // q ≫ f = 𝟙 _} =>
      q.val (fieldPoint F)) := hcount.to_subtype
  let j (φ : A →ₐ[F] F) :
      Set.range (fun q : {q : Spec (CommRingCat.of F) ⟶ X // q ≫ f = 𝟙 _} =>
        q.val (fieldPoint F)) := ⟨(p φ).val (fieldPoint F), ⟨p φ, rfl⟩⟩
  have hij : Function.Injective j := by
    intro φ ψ h
    apply hi
    have heq := congrArg (fun z : Set.range (fun q :
      {q : Spec (CommRingCat.of F) ⟶ X // q ≫ f = 𝟙 _} =>
        q.val (fieldPoint F)) => (z : X)) h
    exact heq
  exact not_countable hij.countable
end
end MaximalSeshadri
end
end
end
end
section -- MOD 55: OAI.AlgebraicGeometry.Seshadri.Geometry.SmoothAffineRefinement
section
noncomputable section
namespace MaximalSeshadri.ProjectiveBertini
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
variable {K : Type 0} [Field K] {X : Scheme.{0}}
lemma openScalars_restrict (g : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens}
    (e : U ≤ V) :
    (X.presheaf.map (homOfLE e).op).hom.comp (openScalars g V) = openScalars g U := by
  exact congrArg (fun morphism : Γ(Spec (CommRingCat.of K), ⊤) ⟶ Γ(X, U) =>
    morphism.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
    (Scheme.Hom.appLE_map g (show V ≤ g ⁻¹ᵁ ⊤ from by simp) (homOfLE e).op)
lemma spec_openScalars (g : X ⟶ Spec (CommRingCat.of K)) (U : X.affineOpens) :
    Spec.map (CommRingCat.ofHom (openScalars g U.1)) = U.2.fromSpec ≫ g := by
  rw [openScalars, CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom,
    CommRingCat.ofHom_hom]
  rw [← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
  exact IsAffineOpen.SpecMap_appLE_fromSpec g (isAffineOpen_top _) U.2 _
theorem exists_standard_smooth_affine_inside
    (g : X ⟶ Spec (CommRingCat.of K)) (n : ℕ) [SmoothOfRelativeDimension n g]
    (W : X.Opens) (x : X) (hx : x ∈ W) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ U.1 ≤ W ∧
      RingHom.IsStandardSmoothOfRelativeDimension n (openScalars g U.1) := by
  obtain ⟨B, hB, V, hV, hxV, e, hg⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := n) (f := g) x
  have hBtop : B = ⊤ := by
    apply top_unique
    intro y _
    have hy : y = g x := Subsingleton.elim _ _
    rw [hy]
    exact e hxV
  subst B
  let e₀ : K ≃+* Γ(Spec (CommRingCat.of K), ⊤) :=
    RingEquiv.ofBijective (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv)
  have hstd : RingHom.IsStandardSmoothOfRelativeDimension n (openScalars g V) := by
    have heq : (g.appLE ⊤ V e).hom.comp e₀.toRingHom = openScalars g V := rfl
    rw [← heq]
    exact hg.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv e₀)
  obtain ⟨f, hfW, hxf⟩ := hV.exists_basicOpen_le ⟨x, hx⟩ hxV
  refine ⟨⟨X.basicOpen f, hV.basicOpen f⟩, hxf, hfW, ?_⟩
  let : IsLocalization.Away f Γ(X, X.basicOpen f) := hV.isLocalization_basicOpen f
  have hs := (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway n).right
    (Γ(X, X.basicOpen f)) f (openScalars g V) hstd
  convert hs using 1
  exact (openScalars_restrict g (X.basicOpen_le f)).symm
end
end MaximalSeshadri.ProjectiveBertini
end
end
end
section -- MOD 56: OAI.AlgebraicGeometry.Seshadri.Configurations.AffinePointParameters
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.ProjectiveBertini
lemma spec_openScalars {X : Scheme} (f : X ⟶ complexBase) (U : X.affineOpens) :
    Spec.map (CommRingCat.ofHom (openScalars f U.1)) = U.2.fromSpec ≫ f := by
  change Spec.map ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ U.1 (by simp)) = _
  rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
  exact IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) U.2 (by simp)
public def affineComplexPoint {X : Scheme} (f : X ⟶ complexBase) (U : X.affineOpens)
    (ρ : letI := (openScalars f U.1).toAlgebra; Γ(X,U.1) →ₐ[ℂ] ℂ) :
    Over.mk (𝟙 complexBase) ⟶ Over.mk f := by
  letI := (openScalars f U.1).toAlgebra
  refine Over.homMk (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ U.2.fromSpec) ?_
  rw [Category.assoc,← spec_openScalars,← Spec.map_comp,← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  exact ρ.comp_algebraMap
lemma affineComplexPoint_factor {X : Scheme} (f : X ⟶ complexBase) (U : X.affineOpens)
    (p : Over.mk (𝟙 complexBase) ⟶ Over.mk f)
    (hp : p.left (fieldPoint ℂ) ∈ U.1) :
    ∃ ρ : letI := (openScalars f U.1).toAlgebra; Γ(X,U.1) →ₐ[ℂ] ℂ,
      affineComplexPoint f U ρ = p := by
  let := (openScalars f U.1).toAlgebra
  have : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
  have hr : Set.range p.left ⊆ Set.range U.2.fromSpec := by
    rintro _ ⟨z,rfl⟩
    change Spec (CommRingCat.of ℂ) at z
    rw [show z = fieldPoint ℂ from Subsingleton.elim _ _,U.2.range_fromSpec]
    exact hp
  let l := IsOpenImmersion.lift U.2.fromSpec p.left hr
  let q := Spec.preimage l
  have hq : Spec.map q ≫ U.2.fromSpec = p.left := by
    rw [Spec.map_preimage]
    exact IsOpenImmersion.lift_fac _ _ hr
  have hg : CommRingCat.ofHom (openScalars f U.1) ≫ q = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp,spec_openScalars,← Category.assoc,hq,Spec.map_id]
    exact p.w
  let ρ : Γ(X,U.1) →ₐ[ℂ] ℂ :=
    { q.hom with commutes' := fun c => CategoryTheory.congr_fun hg c }
  refine ⟨ρ,?_⟩
  apply Over.OverMorphism.ext
  exact hq
lemma affineComplexPoint_image_injective {X : Scheme} (f : X ⟶ complexBase)
    (U : X.affineOpens) :
    Function.Injective (fun ρ : letI := (openScalars f U.1).toAlgebra; Γ(X,U.1) →ₐ[ℂ] ℂ =>
      (affineComplexPoint f U ρ).left (fieldPoint ℂ)) := by
  let := (openScalars f U.1).toAlgebra
  have : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
  intro ρ σ h
  apply rational_kernel_injective
  exact congrArg PrimeSpectrum.asIdeal (U.2.fromSpec.isOpenEmbedding.injective h)
public def affineMapAlgHom {X Y : Scheme} (f : X ⟶ complexBase) (g : Y ⟶ complexBase)
    (h : X ⟶ Y) (hh : h ≫ g = f) (U : Y.affineOpens) (V : X.affineOpens)
    (hVU : V.1 ≤ h ⁻¹ᵁ U.1) :
    letI := (openScalars f V.1).toAlgebra
    letI := (openScalars g U.1).toAlgebra
    Γ(Y,U.1) →ₐ[ℂ] Γ(X,V.1) := by
  letI := (openScalars f V.1).toAlgebra
  letI := (openScalars g U.1).toAlgebra
  have he : CommRingCat.ofHom (openScalars g U.1) ≫ h.appLE U.1 V.1 hVU =
      CommRingCat.ofHom (openScalars f V.1) := by
    apply Spec.map_injective
    rw [Spec.map_comp,spec_openScalars,spec_openScalars,
      ← Category.assoc,IsAffineOpen.SpecMap_appLE_fromSpec h U.2 V.2 hVU,
      Category.assoc,hh]
  exact { (h.appLE U.1 V.1 hVU).hom with
    commutes' := fun c => CategoryTheory.congr_fun he c }
lemma affineMapAlgHom_point {X Y : Scheme}
    (f : X ⟶ complexBase) (g : Y ⟶ complexBase)
    (h : X ⟶ Y) (hh : h ≫ g = f) (U : Y.affineOpens) (V : X.affineOpens)
    (hVU : V.1 ≤ h ⁻¹ᵁ U.1)
    (ρ : letI := (openScalars f V.1).toAlgebra; Γ(X,V.1) →ₐ[ℂ] ℂ) :
    letI := (openScalars f V.1).toAlgebra
    letI := (openScalars g U.1).toAlgebra
    (affineComplexPoint g U (ρ.comp (affineMapAlgHom f g h hh U V hVU))).left =
      (affineComplexPoint f V ρ).left ≫ h := by
  let := (openScalars f V.1).toAlgebra
  let := (openScalars g U.1).toAlgebra
  change Spec.map (CommRingCat.ofHom (ρ.comp (affineMapAlgHom f g h hh U V hVU)).toRingHom) ≫
    U.2.fromSpec = (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ V.2.fromSpec) ≫ h
  rw [show CommRingCat.ofHom (ρ.comp (affineMapAlgHom f g h hh U V hVU)).toRingHom =
    h.appLE U.1 V.1 hVU ≫ CommRingCat.ofHom ρ.toRingHom from rfl,
    Spec.map_comp,Category.assoc,IsAffineOpen.SpecMap_appLE_fromSpec h U.2 V.2 hVU,
    Category.assoc]
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 57: OAI.AlgebraicGeometry.Seshadri.Projective.ProjectiveCoordinates
section
noncomputable section
namespace MaximalSeshadri.ProjectiveBertini
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Projective
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {X : Scheme} {σ : Type}
lemma affine_restriction_etale (U V : X.affineOpens) (e : U.1 ≤ V.1) :
    (X.presheaf.map (homOfLE e).op).hom.Etale := by
  have hU : IsAffineOpen U.1 := U.2
  have hV : IsAffineOpen V.1 := V.2
  have he := hV.map_fromSpec hU (homOfLE e).op
  have : IsOpenImmersion (Spec.map (X.presheaf.map (homOfLE e).op) ≫ hV.fromSpec) := by
    rw [he]
    infer_instance
  let : IsOpenImmersion (Spec.map (X.presheaf.map (homOfLE e).op)) :=
    IsOpenImmersion.of_comp _ hV.fromSpec
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp inferInstance
lemma awayToSection_awayι (i : σ) :
    Spec.map (Proj.awayToSection (PolyGrade K σ) (MvPolynomial.X i)) ≫
      Proj.awayι (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide) =
      (Proj.isAffineOpen_basicOpen (PolyGrade K σ) _ (poly_X_mem i) (by decide)).fromSpec := by
  let hV := Proj.isAffineOpen_basicOpen (PolyGrade K σ) _ (poly_X_mem i) (by decide)
  rw [← cancel_epi hV.isoSpec.hom, ← Category.assoc, hV.isoSpec_hom]
  change Proj.basicOpenToSpec _ _ ≫ _ = _
  rw [← Proj.basicOpenIsoSpec_hom _ _ (poly_X_mem i) (by decide),
    Proj.awayι, Iso.hom_inv_id_assoc]
  exact hV.toSpecΓ_fromSpec.symm
theorem closed_projective_affine_surjective (h : X ⟶ Proj (PolyGrade K σ))
    [IsClosedImmersion h] (i : σ) :
    ∃ (U : X.affineOpens) (φ : PolyChart (R := K) i →+* Γ(X, U.1)),
      U.1 = h ⁻¹ᵁ Proj.basicOpen (PolyGrade K σ) (MvPolynomial.X i) ∧
      Function.Surjective φ ∧
      Spec.map (CommRingCat.ofHom φ) ≫
        Proj.awayι (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide) =
          U.2.fromSpec ≫ h := by
  let V := Proj.basicOpen (PolyGrade K σ) (MvPolynomial.X i)
  have hV : IsAffineOpen V := Proj.isAffineOpen_basicOpen _ _ (poly_X_mem i) (by decide)
  let U : X.affineOpens := ⟨h ⁻¹ᵁ V, hV.preimage h⟩
  let e := Proj.basicOpenIsoAway (PolyGrade K σ) _ (poly_X_mem i) (by decide)
  let φ : PolyChart (R := K) i →+* Γ(X, U.1) := (h.app V).hom.comp e.hom.hom
  refine ⟨U, φ, rfl, ?_, ?_⟩
  · exact (h.app_surjective V hV).comp (ConcreteCategory.bijective_of_isIso e.hom).surjective
  · change Spec.map (e.hom ≫ h.app V) ≫ _ = _
    rw [Spec.map_comp, Category.assoc]
    have he : e.hom = Proj.awayToSection (PolyGrade K σ) (MvPolynomial.X i) := rfl
    rw [he, awayToSection_awayι]
    rw [Scheme.Hom.app_eq_appLE]
    exact hV.SpecMap_appLE_fromSpec h U.2 le_rfl
open KaehlerDifferential MaximalSeshadri.AlgebraicJets
lemma differentials_span_projective_chart {A : Type} [CommRing A] [Algebra K A]
    (i : σ) (φ : PolyChart (R := K) i →+* A) (hφ : Function.Surjective φ)
    (hconst : ∀ c, φ (chartConstants i c) = algebraMap K A c) :
    Submodule.span A (Set.range (fun j : ChartVariables i =>
      D K A (-φ (chartCoordinate i j.1)))) = ⊤ := by
  have he : (MvPolynomial.aeval (R := K)
      (fun j : ChartVariables i => φ (chartCoordinate i j.1))).toRingHom =
      φ.comp (polyToChart i) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.aeval _ (MvPolynomial.C c) = φ (polyToChart i (MvPolynomial.C c))
      rw [MvPolynomial.aeval_C]
      simpa only [polyToChart, MvPolynomial.eval₂Hom_C] using (hconst c).symm
    · intro j
      change MvPolynomial.aeval _ (MvPolynomial.X j) = φ (polyToChart i (MvPolynomial.X j))
      rw [MvPolynomial.aeval_X, polyToChart, MvPolynomial.eval₂Hom_X']
  have hp : Function.Surjective (MvPolynomial.aeval (R := K)
      (fun j : ChartVariables i => φ (chartCoordinate i j.1))) := by
    change Function.Surjective (MvPolynomial.aeval _).toRingHom
    rw [he]
    exact hφ.comp (polynomialChartEquiv (R := K) i).symm.surjective
  have hs := differentials_span_of_generators _ hp
  have hr : Set.range (fun j : ChartVariables i => D K A (-φ (chartCoordinate i j.1))) =
      -(Set.range (fun j : ChartVariables i => D K A (φ (chartCoordinate i j.1)))) := by
    ext x
    simp only [Set.mem_range, Set.mem_neg, map_neg, neg_eq_iff_eq_neg]
  rw [hr, Submodule.span_neg]
  exact hs
end
end MaximalSeshadri.ProjectiveBertini
end
end
end
section -- MOD 58: OAI.AlgebraicGeometry.Seshadri.Projective.ProjectiveRefinement
section
noncomputable section
namespace MaximalSeshadri.ProjectiveBertini
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open MaximalSeshadri.Projective MaximalSeshadri.AlgebraicJets
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {X : Scheme} {σ : Type}
public structure EtaleProjectiveChart (g : X ⟶ Spec (CommRingCat.of K))
    (h : X ⟶ Proj (PolyGrade K σ)) where
  U : X.affineOpens
  coord : σ
  nonempty : Nonempty U.1
  φ : PolyChart (R := K) coord →+* Γ(X, U.1)
  factor : Spec.map (CommRingCat.ofHom φ) ≫
    Proj.awayι (PolyGrade K σ) (MvPolynomial.X coord) (poly_X_mem coord) (by decide) =
      U.2.fromSpec ≫ h
  κ : Type
  finite : Finite κ
  a : κ → ChartVariables coord
  card : Nat.card κ = 2
  etale : (MvPolynomial.eval₂Hom (openScalars g U.1)
    (fun k => -φ (chartCoordinate coord (a k).1))).Etale
lemma restrict_projective_factor (h : X ⟶ Proj (PolyGrade K σ))
    (U V : X.affineOpens) (e : U.1 ≤ V.1) (i : σ)
    (φ : PolyChart (R := K) i →+* Γ(X, V.1))
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide) =
        V.2.fromSpec ≫ h) :
    Spec.map (CommRingCat.ofHom ((X.presheaf.map (homOfLE e).op).hom.comp φ)) ≫
      Proj.awayι (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide) =
        U.2.fromSpec ≫ h := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hφ, ← Category.assoc,
    CommRingCat.ofHom_hom, V.2.map_fromSpec U.2]
lemma etale_aeval_equiv {A B ι : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (v : ι → A)
    (hv : (MvPolynomial.aeval (R := K) v).toRingHom.Etale) :
    (MvPolynomial.aeval (R := K) (fun i => e (v i))).toRingHom.Etale := by
  have hh := RingHom.Etale.respectsIso.1 _ e.toRingEquiv hv
  change (e.toAlgHom.comp (MvPolynomial.aeval (R := K) v)).toRingHom.Etale at hh
  rw [MvPolynomial.comp_aeval] at hh
  exact hh
theorem exists_etale_projective_chart [IsIntegral X]
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    (h : X ⟶ Proj (PolyGrade K σ)) [IsClosedImmersion h]
    (hbase : h ≫ projectiveToSpec = g)
    (i : σ) (W : X.Opens) (x : X) (hxW : x ∈ W)
    (hxi : h x ∈ Proj.basicOpen (PolyGrade K σ) (MvPolynomial.X i)) :
    ∃ C : EtaleProjectiveChart g h, x ∈ C.U.1 ∧ C.U.1 ≤ W ∧ C.coord = i := by
  classical
  obtain ⟨V, φ, hV, hsurj, hφ⟩ := closed_projective_affine_surjective h i
  have hxV : x ∈ V.1 := by rwa [hV]
  obtain ⟨U, hxU, hUW, hstd⟩ := exists_standard_smooth_affine_inside g 2
    (W ⊓ V.1) x ⟨hxW, hxV⟩
  have e : U.1 ≤ V.1 := hUW.trans inf_le_right
  let : Nonempty V.1 := ⟨⟨x, hxV⟩⟩
  let : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
  let : Algebra K Γ(X, V.1) := (openScalars g V.1).toAlgebra
  let : Algebra K Γ(X, U.1) := (openScalars g U.1).toAlgebra
  let r : Γ(X, V.1) →+* Γ(X, U.1) := (X.presheaf.map (homOfLE e).op).hom
  let : Algebra Γ(X, V.1) Γ(X, U.1) := r.toAlgebra
  let : IsScalarTower K Γ(X, V.1) Γ(X, U.1) :=
    IsScalarTower.of_algebraMap_eq' (openScalars_restrict g e).symm
  let : Algebra.Etale Γ(X, V.1) Γ(X, U.1) := affine_restriction_etale U V e
  have hconst := projective_affine_constants h g hbase V (spec_openScalars g V) i φ hφ
  have hspan := differentials_span_projective_chart i φ hsurj hconst
  have hs := differentials_span_of_formallyEtale (T := Γ(X, U.1))
    (fun j : ChartVariables i => -φ (chartCoordinate i j.1)) hspan
  let φU := r.comp φ
  let : Algebra.IsStandardSmoothOfRelativeDimension 2 K Γ(X, U.1) := hstd
  let p : PrimeSpectrum Γ(X, U.1) := U.2.isoSpec.hom ⟨x, hxU⟩
  obtain ⟨f, hfp, κ, hκ, a, hcard, het⟩ := exists_local_etale_from_spanning 2
    (fun j : ChartVariables i => -φU (chartCoordinate i j.1))
    (by simpa only [φU, RingHom.comp_apply, map_neg, RingHom.algebraMap_toAlgebra] using hs) p.asIdeal
  let T : X.affineOpens := ⟨X.basicOpen f, U.2.basicOpen f⟩
  have hxf : x ∈ T.1 := by
    have hp : U.2.fromSpec p = x := by
      change (U.2.isoSpec.hom ≫ U.2.fromSpec) ⟨x, hxU⟩ = x
      rw [U.2.isoSpec_hom_fromSpec]
      rfl
    have hm : p ∈ PrimeSpectrum.basicOpen f := hfp
    rw [← U.2.fromSpec_preimage_basicOpen f] at hm
    change U.2.fromSpec p ∈ X.basicOpen f at hm
    rwa [hp] at hm
  let r' : Γ(X, U.1) →+* Γ(X, T.1) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
  let : Algebra K Γ(X, T.1) := (openScalars g T.1).toAlgebra
  let : IsScalarTower K Γ(X, U.1) Γ(X, T.1) :=
    IsScalarTower.of_algebraMap_eq' (openScalars_restrict g (X.basicOpen_le f)).symm
  let : IsLocalization.Away f Γ(X, T.1) := U.2.isLocalization_basicOpen f
  let ρ := (IsLocalization.algEquiv (Submonoid.powers f)
    (Localization.Away f) Γ(X, T.1)).restrictScalars K
  have het' := etale_aeval_equiv ρ _ het
  let φT := r'.comp φU
  have hφU := restrict_projective_factor h U V e i φ hφ
  refine ⟨{ U := T
            coord := i
            nonempty := ⟨⟨x, hxf⟩⟩
            φ := φT
            factor := restrict_projective_factor h T U (X.basicOpen_le f) i φU hφU
            κ := κ
            finite := hκ
            a := a
            card := hcard
            etale := ?_ }, hxf,
      (X.basicOpen_le f).trans (hUW.trans inf_le_left), rfl⟩
  convert het' using 1
  apply MvPolynomial.ringHom_ext
  · intro c
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c) =
      MvPolynomial.aeval _ (MvPolynomial.C c)
    rw [MvPolynomial.eval₂Hom_C, MvPolynomial.aeval_C]
    rfl
  · intro k
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X k) =
      MvPolynomial.aeval _ (MvPolynomial.X k)
    rw [MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
    change -r' (φU (chartCoordinate i (a k).1)) =
      ρ (algebraMap Γ(X, U.1) (Localization.Away f) (-φU (chartCoordinate i (a k).1)))
    rw [← map_neg]
    exact ((IsLocalization.algEquiv (Submonoid.powers f)
      (Localization.Away f) Γ(X, T.1)).commutes
      (-φU (chartCoordinate i (a k).1))).symm
end
end MaximalSeshadri.ProjectiveBertini
end
end
end
section -- MOD 59: OAI.AlgebraicGeometry.Seshadri.Projective.FiniteAtlas
section
noncomputable section
namespace MaximalSeshadri.ProjectiveBertini
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open MaximalSeshadri.Projective
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {X : Scheme} {σ : Type}
lemma projective_standard_cover :
    (⨆ i : σ, Proj.basicOpen (PolyGrade K σ) (MvPolynomial.X i)) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn p hp
  change p ∈ idealOfVars σ K
  rw [← pow_one (idealOfVars σ K), mem_pow_idealOfVars_iff]
  intro d hd
  change 1 ≤ d.sum fun _ v => v
  rw [Finsupp.sum, ← hp.degree_eq_sum_deg_support hd]
  exact hn
 theorem exists_etale_projective_neighborhood [IsIntegral X]
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    (h : X ⟶ Proj (PolyGrade K σ)) [IsClosedImmersion h]
    (hbase : h ≫ projectiveToSpec = g)
    (W : X.Opens) (x : X) (hxW : x ∈ W) :
    ∃ C : EtaleProjectiveChart g h, x ∈ C.U.1 ∧ C.U.1 ≤ W := by
  have hx : h x ∈ ⨆ i : σ, Proj.basicOpen (PolyGrade K σ) (MvPolynomial.X i) := by
    rw [projective_standard_cover]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  obtain ⟨C, hxC, hCW, _⟩ := exists_etale_projective_chart g h hbase i W x hxW hi
  exact ⟨C, hxC, hCW⟩
public structure OverlappingEtaleProjectiveAtlas
    (g : X ⟶ Spec (CommRingCat.of K)) (h : X ⟶ Proj (PolyGrade K σ)) where
  ι : Type
  finite : Finite ι
  chart : ι → EtaleProjectiveChart g h
  cover : ∀ x : X, ∃ j, x ∈ (chart j).U.1
  base : ι
  overlap : ι → ι
  left : ∀ j, (chart (overlap j)).U.1 ≤ (chart base).U.1
  right : ∀ j, (chart (overlap j)).U.1 ≤ (chart j).U.1
 theorem exists_finite_etale_projective_atlas [IsIntegral X] [CompactSpace X]
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    (h : X ⟶ Proj (PolyGrade K σ)) [IsClosedImmersion h]
    (hbase : h ≫ projectiveToSpec = g) :
    Nonempty (OverlappingEtaleProjectiveAtlas g h) := by
  classical
  choose C hC using (fun x : X => exists_etale_projective_neighborhood g h hbase ⊤ x
    (show x ∈ (⊤ : X.Opens) from trivial))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X => ((C x).U.1 : Set X))
    (fun x => (C x).U.1.isOpen) (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, (hC x).1⟩)
  have hcover : ∀ x : X, ∃ j : s, x ∈ (C j.1).U.1 := by
    intro x
    obtain ⟨j, hj, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨j, hj⟩, hx⟩
  let x₀ : X := Classical.arbitrary X
  obtain ⟨j₀, _⟩ := hcover x₀
  have hov (j : s) : ∃ D : EtaleProjectiveChart g h,
      D.U.1 ≤ (C j₀.1).U.1 ∧ D.U.1 ≤ (C j.1).U.1 := by
    have hne (k : s) : ((C k.1).U.1 : Set X).Nonempty :=
      Set.nonempty_coe_sort.mp (C k.1).nonempty
    obtain ⟨x, hx₀, hx⟩ := nonempty_preirreducible_inter
      (C j₀.1).U.1.isOpen (C j.1).U.1.isOpen (hne j₀) (hne j)
    obtain ⟨D, _, hD⟩ := exists_etale_projective_neighborhood g h hbase
      ((C j₀.1).U.1 ⊓ (C j.1).U.1) x ⟨hx₀, hx⟩
    exact ⟨D, hD.trans inf_le_left, hD.trans inf_le_right⟩
  choose D hD₀ hD using hov
  refine ⟨{ ι := s ⊕ s
            finite := inferInstance
            chart := Sum.elim (fun j => C j.1) D
            cover := ?_
            base := Sum.inl j₀
            overlap := fun j => Sum.inr (Sum.elim id id j)
            left := ?_
            right := ?_ }⟩
  · intro x
    obtain ⟨j, hj⟩ := hcover x
    exact ⟨Sum.inl j, hj⟩
  · intro j
    cases j with
    | inl j => exact hD₀ j
    | inr j => exact hD₀ j
  · intro j
    cases j with
    | inl j => exact hD j
    | inr j => exact le_rfl
end
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Projective MaximalSeshadri.BertiniIntegral
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
theorem exists_smooth_integral_projective_hyperplane
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    {n : ℕ} (X : Scheme) [IsIntegral X] [CompactSpace X]
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    (h : X ⟶ Proj (PolyGrade K (Option (Fin n)))) [IsClosedImmersion h]
    (hbase : h ≫ projectiveToSpec = g)
    (q : MvPolynomial (Option (Fin n)) K) (hq : q ≠ 0) :
    ∃ t : Option (Fin n) → K, MvPolynomial.aeval t q ≠ 0 ∧
      IsIntegral (projectiveHyperplane h t).subscheme ∧
      Smooth ((projectiveHyperplane h t).subschemeι ≫ g) := by
  classical
  let A := Classical.choice (exists_finite_etale_projective_atlas g h hbase)
  let C := A.chart
  let : Finite A.ι := A.finite
  let : ∀ j, Nonempty (C j).U.1 := fun j => (C j).nonempty
  let : ∀ j, IsDomain Γ(X, (C j).U.1) := fun j => inferInstance
  let : ∀ j, Algebra K Γ(X, (C j).U.1) :=
    fun j => (openScalars g (C j).U.1).toAlgebra
  let : ∀ j, Finite (C j).κ := fun j => (C j).finite
  let : ∀ j, Algebra (MvPolynomial (C j).κ K) Γ(X, (C j).U.1) :=
    fun j => (MvPolynomial.eval₂Hom (openScalars g (C j).U.1)
      (fun k => -(C j).φ (chartCoordinate (C j).coord ((C j).a k).1))).toAlgebra
  let : ∀ j, IsScalarTower K (MvPolynomial (C j).κ K) Γ(X, (C j).U.1) := by
    intro j
    apply IsScalarTower.of_algebraMap_eq'
    ext k
    exact (MvPolynomial.eval₂Hom_C _ _ k).symm
  let : ∀ j, Algebra.Etale (MvPolynomial (C j).κ K) Γ(X, (C j).U.1) :=
    fun j => (C j).etale
  let : ∀ j, Algebra.FiniteType K Γ(X, (C j).U.1) := fun j =>
    Algebra.FiniteType.trans (R := K) (S := MvPolynomial (C j).κ K)
      (A := Γ(X, (C j).U.1)) inferInstance inferInstance
  let δ (j : A.ι) : Fin n ≃ ChartVariables (C j).coord :=
    Equiv.optionSubtype (C j).coord ⟨Equiv.swap none (C j).coord, by simp⟩
  let e (j : A.ι) : Option (Fin n) ≃ Option (Fin n) :=
    ((Equiv.optionSubtype (C j).coord).symm (δ j)).1
  have hp (j : A.ι) : ∃ a b : (C j).κ, a ≠ b := by
    let : Fintype (C j).κ := Fintype.ofFinite _
    have hcard : Fintype.card (C j).κ = 2 := by
      rw [← Nat.card_eq_fintype_card]
      exact (C j).card
    let : Nontrivial (C j).κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact exists_pair_ne _
  choose a b hab using hp
  apply smooth_integral_hyperplane_of_etale_atlas X g h hbase
    (fun j => (C j).U) A.cover (fun j => spec_openScalars g (C j).U)
    e (fun j => (C j).φ) (fun j => (C j).factor) (fun j => (C j).κ)
    (fun j => (δ j).symm ((C j).a (a j)))
    (fun j => (δ j).symm ((C j).a (b j))) a b hab ?_ ?_
    A.base A.overlap A.left A.right q hq
  · intro j
    change -(C j).φ (chartCoordinate (C j).coord (δ j ((δ j).symm ((C j).a (a j)))).1) =
      MvPolynomial.eval₂Hom _ _ (MvPolynomial.X (a j))
    rw [Equiv.apply_symm_apply, MvPolynomial.eval₂Hom_X']
  · intro j
    change -(C j).φ (chartCoordinate (C j).coord (δ j ((δ j).symm ((C j).a (b j)))).1) =
      MvPolynomial.eval₂Hom _ _ (MvPolynomial.X (b j))
    rw [Equiv.apply_symm_apply, MvPolynomial.eval₂Hom_X']
end
end MaximalSeshadri.ProjectiveBertini
noncomputable section
open CategoryTheory
open CategoryTheory.Category CategoryTheory.Functor
universe v u v₁ v₂ u₁ u₂
end
end
end
end
section -- MOD 60: OAI.AlgebraicGeometry.Seshadri.Projective.SectionMaps
section
noncomputable section
noncomputable section
open CategoryTheory
open CategoryTheory.Category CategoryTheory.Functor
universe v u v₁ v₂ u₁ u₂
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
variable {A R σ : Type 0} [CommRing A] [CommRing R] [SetLike σ A]
  [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
  (f : A →+* R)
public def evalAway (s : A) (hs : IsUnit (f s)) : Away 𝒜 s →+* R :=
  (IsLocalization.Away.lift s hs : Localization.Away s →+* R).comp
    (algebraMap (Away 𝒜 s) (Localization.Away s))
lemma evalAway_val (s : A) (hs : IsUnit (f s)) (x : Away 𝒜 s) :
    evalAway f s hs x = IsLocalization.Away.lift s hs x.val := rfl
lemma evalAway_transition {s t : A} {d : ℕ} (ht : t ∈ 𝒜 d)
    (hs : IsUnit (f s)) (hst : IsUnit (f (s * t))) :
    (evalAway f (s * t) hst).comp (awayMap 𝒜 ht rfl) = evalAway f s hs := by
  have hunit : IsUnit (algebraMap A (Localization.Away (s * t)) s) :=
    IsLocalization.Away.isUnit_of_dvd (s * t) (dvd_mul_right s t)
  have H : (IsLocalization.Away.lift (s * t) hst : Localization.Away (s * t) →+* R).comp
      (Localization.awayLift (algebraMap A (Localization.Away (s * t))) s hunit) =
      (IsLocalization.Away.lift s hs : Localization.Away s →+* R) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    ext a
    simp
  apply RingHom.ext
  intro x
  simpa only [RingHom.comp_apply, evalAway_val, val_awayMap] using RingHom.congr_fun H x.val
lemma evalAway_natural {T : Type 0} [CommRing T] (g : R →+* T)
    (s : A) (hs : IsUnit (f s)) :
    g.comp (evalAway (𝒜 := 𝒜) f s hs) = evalAway (g.comp f) s (hs.map g) := by
  have H : g.comp (IsLocalization.Away.lift s hs : Localization.Away s →+* R) =
      (IsLocalization.Away.lift (g := g.comp f) s (hs.map g) : Localization.Away s →+* T) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    ext a
    simp
  exact congrArg (fun h : Localization.Away s →+* T =>
    h.comp (algebraMap (Away 𝒜 s) (Localization.Away s))) H
lemma evalAway_mk_clear {s : A} {d : ℕ} (hs : s ∈ 𝒜 d) (hu : IsUnit (f s))
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)) :
    evalAway f s hu (Away.mk 𝒜 hs n a ha) * f s ^ n = f a := by
  rw [evalAway_val, Away.val_mk, Localization.mk_eq_mk']
  have H := IsLocalization.mk'_spec (Localization.Away s) a
    (⟨s ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers s)
  apply_fun (IsLocalization.Away.lift s hu : Localization.Away s →+* R) at H
  simpa only [map_mul, IsLocalization.Away.lift_eq, map_pow] using H
lemma evalAway_scale {s : A} {d : ℕ} (hs : s ∈ 𝒜 d) (hu : IsUnit (f s))
    (g : A →+* R) (hv : IsUnit (g s)) (c : Rˣ)
    (hscale : ∀ n a, a ∈ 𝒜 n → g a = (c : R) ^ n * f a) :
    evalAway (𝒜 := 𝒜) f s hu = evalAway g s hv := by
  apply RingHom.ext
  intro x
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hs x
  apply (hv.pow n).mul_right_cancel
  have Hf := evalAway_mk_clear f hs hu n a ha
  have Hg := evalAway_mk_clear g hs hv n a ha
  rw [Hg, hscale d s hs, hscale _ a ha, mul_pow, ← pow_mul]
  rw [smul_eq_mul, Nat.mul_comm n d]
  calc
    _ = (c : R) ^ (d * n) * (evalAway f s hu (Away.mk 𝒜 hs n a ha) * f s ^ n) := by ring
    _ = _ := by rw [Hf]
public def fromUnitCoordinate {s : A} {d : ℕ} (hd : 0 < d) (hs : s ∈ 𝒜 d)
    (hu : IsUnit (f s)) : Spec (CommRingCat.of R) ⟶ Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom (evalAway f s hu)) ≫ Proj.awayι 𝒜 s hs hd
lemma fromUnitCoordinate_mul {s t : A} {d e : ℕ} (hd : 0 < d)
    (hs : s ∈ 𝒜 d) (ht : t ∈ 𝒜 e) (hu : IsUnit (f s))
    (hut : IsUnit (f (s * t))) :
    fromUnitCoordinate f hd hs hu =
      fromUnitCoordinate f (Nat.add_pos_left hd e) (SetLike.mul_mem_graded hs ht) hut := by
  unfold fromUnitCoordinate
  rw [← Proj.SpecMap_awayMap_awayι 𝒜 hs hd ht rfl, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, evalAway_transition f ht hu hut]

lemma fromUnitCoordinate_natural {T : Type 0} [CommRing T] (g : R →+* T)
    {s : A} {d : ℕ} (hd : 0 < d) (hs : s ∈ 𝒜 d) (hu : IsUnit (f s)) :
    Spec.map (CommRingCat.ofHom g) ≫ fromUnitCoordinate f hd hs hu =
      fromUnitCoordinate (g.comp f) hd hs (hu.map g) := by
  unfold fromUnitCoordinate
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, evalAway_natural]
lemma fromUnitCoordinate_scale {s : A} {d : ℕ} (hd : 0 < d)
    (hs : s ∈ 𝒜 d) (hu : IsUnit (f s)) (g : A →+* R) (hv : IsUnit (g s))
    (c : Rˣ) (hscale : ∀ n a, a ∈ 𝒜 n → g a = (c : R) ^ n * f a) :
    fromUnitCoordinate f hd hs hu = fromUnitCoordinate g hd hs hv := by
  unfold fromUnitCoordinate
  rw [evalAway_scale f hs hu g hv c hscale]
lemma fromUnitCoordinate_preimage {s t : A} {e : ℕ} (hs : s ∈ 𝒜 1)
    (hu : IsUnit (f s)) (hsone : f s = 1) (he : 0 < e) (ht : t ∈ 𝒜 e) :
    fromUnitCoordinate f (by decide) hs hu ⁻¹ᵁ Proj.basicOpen 𝒜 t =
      PrimeSpectrum.basicOpen (f t) := by
  rw [fromUnitCoordinate, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen 𝒜 hs (by decide) ht he, SpecMap_preimage_basicOpen]
  congr 1
  change evalAway f s hu (Away.isLocalizationElem hs ht) = f t
  have H := evalAway_mk_clear f hs hu e (t ^ 1)
    (show t ^ 1 ∈ 𝒜 (e • 1) from by simpa using ht)
  simpa only [Away.isLocalizationElem, hsone, one_pow, mul_one, pow_one] using H
theorem fromUnitCoordinate_eq {s t : A} {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hs : s ∈ 𝒜 d) (ht : t ∈ 𝒜 e) (hu : IsUnit (f s)) (hv : IsUnit (f t)) :
    fromUnitCoordinate f hd hs hu = fromUnitCoordinate f he ht hv := by
  have huv : IsUnit (f (s * t)) := by rw [map_mul]; exact hu.mul hv
  have hvu : IsUnit (f (t * s)) := by rw [map_mul]; exact hv.mul hu
  rw [fromUnitCoordinate_mul f hd hs ht hu huv,
    fromUnitCoordinate_mul f he ht hs hv hvu]
  congr 1 <;> ac_rfl
open MvPolynomial
end
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TopologicalSpace
variable {K σ : Type 0} [CommRing K]
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
lemma coordinates_X_mem (i : σ) : MvPolynomial.X i ∈ homogeneousSubmodule σ K 1 :=
  isHomogeneous_X K i
public def coordinatesMap (X : Scheme.{0}) (k : K →+* Γ(X, ⊤)) (a : σ → Γ(X, ⊤))
    (i : σ) (hi : a i = 1) : X ⟶ Proj (homogeneousSubmodule σ K) :=
  X.toSpecΓ ≫ fromUnitCoordinate (eval₂Hom k a) (by decide)
    (coordinates_X_mem (K := K) i) (by simpa only [eval₂Hom_X', hi] using isUnit_one)
lemma coordinates_eval_natural {R T : Type 0} [CommRing R] [CommRing T]
    (g : R →+* T) (k : K →+* R) (a : σ → R) :
    g.comp (eval₂Hom k a) = eval₂Hom (g.comp k) (fun j => g (a j)) := by
  apply MvPolynomial.ringHom_ext <;> intro j <;> simp

lemma coordinatesMap_natural {X Y : Scheme.{0}} (φ : Y ⟶ X)
    (k : K →+* Γ(X, ⊤)) (a : σ → Γ(X, ⊤)) (i : σ) (hi : a i = 1) :
    φ ≫ coordinatesMap X k a i hi =
      coordinatesMap Y (φ.appTop.hom.comp k) (fun j => φ.appTop (a j)) i
        (by simp only [hi, map_one]) := by
  unfold coordinatesMap
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc,
    ]
  congr 1
  change Spec.map (CommRingCat.ofHom φ.appTop.hom) ≫ _ = _
  rw [fromUnitCoordinate_natural]
  congr 1
  exact coordinates_eval_natural φ.appTop.hom k a
lemma coordinatesMap_scale (X : Scheme.{0}) (k : K →+* Γ(X, ⊤))
    (a b : σ → Γ(X, ⊤)) (i j : σ) (hi : a i = 1) (hj : b j = 1)
    (c : Γ(X, ⊤)ˣ) (hscale : ∀ q, b q = (c : Γ(X, ⊤)) * a q) :
    coordinatesMap X k a i hi = coordinatesMap X k b j hj := by
  let f := eval₂Hom k a
  let g := eval₂Hom k b
  have hf : IsUnit (f (MvPolynomial.X (R := K) i)) := by
    simpa only [f, eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : Γ(X, ⊤)))
  have hg : IsUnit (g (MvPolynomial.X (R := K) i)) := by
    simpa only [g, eval₂Hom_X', hscale i, hi, mul_one] using c.isUnit
  have hg' : IsUnit (g (MvPolynomial.X (R := K) j)) := by
    simpa only [g, eval₂Hom_X', hj] using (isUnit_one : IsUnit (1 : Γ(X, ⊤)))
  have H : ∀ n p, p ∈ homogeneousSubmodule σ K n →
      g p = (c : Γ(X, ⊤)) ^ n * f p := by
    intro n p hp
    change eval₂ k b p = _
    have hb : b = fun q => (c : Γ(X, ⊤)) * a q := funext hscale
    rw [hb]
    exact homogeneous_eval₂_scale hp k a c
  unfold coordinatesMap
  congr 1
  exact (fromUnitCoordinate_scale (𝒜 := homogeneousSubmodule σ K) (d := 1) f (by decide) (coordinates_X_mem (K := K) i)
    hf g hg c H).trans
      (fromUnitCoordinate_eq (𝒜 := homogeneousSubmodule σ K) (d := 1) (e := 1) g (by decide) (by decide)
        (coordinates_X_mem (K := K) i) (coordinates_X_mem (K := K) j) hg hg')
lemma coordinatesMap_preimage (X : Scheme.{0}) (k : K →+* Γ(X, ⊤))
    (a : σ → Γ(X, ⊤)) (i : σ) (hi : a i = 1) (j : σ) :
    coordinatesMap X k a i hi ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule σ K) (MvPolynomial.X j) = X.basicOpen (a j) := by
  rw [coordinatesMap, Scheme.Hom.comp_preimage,
    fromUnitCoordinate_preimage _ (coordinates_X_mem (K := K) i) _
      (by simpa only [eval₂Hom_X'] using hi) (by decide) (coordinates_X_mem (K := K) j),
    eval₂Hom_X', Scheme.toSpecΓ_preimage_basicOpen]
public structure CoordinateAtlas (X : Scheme.{0}) where
  cover : X.OpenCover
  scalars : ∀ i : cover.I₀, K →+* Γ(cover.X i, ⊤)
  coordinates : ∀ i : cover.I₀, σ → Γ(cover.X i, ⊤)
  index : cover.I₀ → σ
  normalized : ∀ i, coordinates i (index i) = 1
  scalarOverlap : ∀ i j,
    (pullback.fst (cover.f i) (cover.f j)).appTop.hom.comp (scalars i) =
      (pullback.snd (cover.f i) (cover.f j)).appTop.hom.comp (scalars j)
  coordinateOverlap : ∀ i j,
    ∃ c : Γ(pullback (cover.f i) (cover.f j), ⊤)ˣ, ∀ q,
      (pullback.snd (cover.f i) (cover.f j)).appTop (coordinates j q) =
        (c : Γ(pullback (cover.f i) (cover.f j), ⊤)) *
          (pullback.fst (cover.f i) (cover.f j)).appTop (coordinates i q)
variable {X : Scheme.{0}} (D : CoordinateAtlas (K := K) (σ := σ) X)
public def CoordinateAtlas.localMap (i : D.cover.I₀) :
    D.cover.X i ⟶ Proj (homogeneousSubmodule σ K) :=
  coordinatesMap _ (D.scalars i) (D.coordinates i) (D.index i) (D.normalized i)
lemma CoordinateAtlas.compatible (i j : D.cover.I₀) :
    pullback.fst (D.cover.f i) (D.cover.f j) ≫ D.localMap i =
      pullback.snd (D.cover.f i) (D.cover.f j) ≫ D.localMap j := by
  unfold CoordinateAtlas.localMap
  rw [coordinatesMap_natural, coordinatesMap_natural]
  obtain ⟨c, hc⟩ := D.coordinateOverlap i j
  simpa only [D.scalarOverlap i j] using
    coordinatesMap_scale _
      ((pullback.fst (D.cover.f i) (D.cover.f j)).appTop.hom.comp (D.scalars i))
      _ _ (D.index i) (D.index j)
      (by simp only [D.normalized, map_one])
      (by simp only [D.normalized, map_one]) c hc
public def CoordinateAtlas.morphism : X ⟶ Proj (homogeneousSubmodule σ K) :=
  D.cover.glueMorphisms D.localMap D.compatible
@[simp]
lemma CoordinateAtlas.cover_morphism (i : D.cover.I₀) :
    D.cover.f i ≫ D.morphism = D.localMap i :=
  D.cover.ι_glueMorphisms _ _ i
end
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type 0} [CommRing K] {X : Scheme.{0}}
public def atlasOfFramedSections {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (𝒰 : X.OpenCover)
    (e : ∀ i, M.restrict (𝒰.f i) ≅ O (𝒰.X i)) (index : 𝒰.I₀ → σ)
    (hnorm : ∀ i, coefficient (e i) (restrictSection (𝒰.f i) (s (index i))) = 1) :
    CoordinateAtlas (K := K) (σ := σ) X where
  cover := 𝒰
  scalars i := (𝒰.f i).appTop.hom.comp k
  coordinates i q := coefficient (e i) (restrictSection (𝒰.f i) (s q))
  index := index
  normalized := hnorm
  scalarOverlap i j := by
    rw [← RingHom.comp_assoc, ← RingHom.comp_assoc]
    congr 1
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
      congrArg (fun f : pullback (𝒰.f i) (𝒰.f j) ⟶ X => f.appTop.hom)
        (pullback.condition (f := 𝒰.f i) (g := 𝒰.f j))
  coordinateOverlap i j := by
    obtain ⟨c, hc⟩ := overlap_coefficients (𝒰.f i) (𝒰.f j)
      (pullback.fst (𝒰.f i) (𝒰.f j)) (pullback.snd (𝒰.f i) (𝒰.f j))
      (pullback.condition (f := 𝒰.f i) (g := 𝒰.f j)) (e i) (e j)
    exact ⟨c, fun q => hc (s q)⟩
public def sectionFrame {M : X.Modules} (s : O X ⟶ M) :
    M.restrict (SectionOpens.isoOpen s).ι ≅ O (SectionOpens.isoOpen s).toScheme := by
  letI := SectionOpens.isIso_restrict_isoOpen s
  exact (asIso ((Scheme.Modules.restrictFunctor (SectionOpens.isoOpen s).ι).map s)).symm ≪≫
    Scheme.Modules.restrictUnitIso (SectionOpens.isoOpen s).ι
lemma sectionFrame_normalized {M : X.Modules} (s : O X ⟶ M) :
    coefficient (sectionFrame s) (restrictSection (SectionOpens.isoOpen s).ι s) = 1 := by
  exact coefficient_frame (sectionFrame s)
public def sectionsMorphism {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hcover : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) :
    X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K) :=
  (atlasOfFramedSections k s
    (X.openCoverOfIsOpenCover (fun i => SectionOpens.isoOpen (s i)) hcover)
    (fun i => sectionFrame (s i)) id (fun i => sectionFrame_normalized (s i))).morphism
end
end MaximalSeshadri.Projective
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames
variable {K σ : Type 0} [CommRing K] {X : Scheme.{0}}
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
lemma sectionsMorphism_local {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hcover : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (i : σ) :
    (SectionOpens.isoOpen (s i)).ι ≫ sectionsMorphism k s hcover =
      coordinatesMap (SectionOpens.isoOpen (s i)).toScheme
        ((SectionOpens.isoOpen (s i)).ι.appTop.hom.comp k)
        (fun j => coefficient (sectionFrame (s i))
          (restrictSection (SectionOpens.isoOpen (s i)).ι (s j))) i
        (sectionFrame_normalized (s i)) := by
  exact CoordinateAtlas.cover_morphism
    (atlasOfFramedSections k s
      (X.openCoverOfIsOpenCover (fun a => SectionOpens.isoOpen (s a)) hcover)
      (fun a => sectionFrame (s a)) id (fun a => sectionFrame_normalized (s a))) i
theorem sectionsMorphism_preimage {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hcover : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (j : σ) :
    sectionsMorphism k s hcover ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ K) (MvPolynomial.X j) =
      SectionOpens.isoOpen (s j) := by
  ext x
  have hx : x ∈ ⨆ i, SectionOpens.isoOpen (s i) := by rw [hcover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  let U := SectionOpens.isoOpen (s i)
  have H : U.ι ⁻¹ᵁ (sectionsMorphism k s hcover ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ K) (MvPolynomial.X j)) =
      U.ι ⁻¹ᵁ SectionOpens.isoOpen (s j) := by
    rw [← Scheme.Hom.comp_preimage, sectionsMorphism_local,
      coordinatesMap_preimage, preimage_isoOpen (s j) U.ι (sectionFrame (s i))]
  exact Set.ext_iff.mp (congrArg SetLike.coe H) (⟨x, hi⟩ : U.toScheme)
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 61: OAI.AlgebraicGeometry.Seshadri.Divisors.SectionNaturality
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [CommRing K] {X Y : Scheme}
lemma sectionsMorphism_frame {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (φ : Y ⟶ X) [IsOpenImmersion φ] (e : M.restrict φ ≅ O Y)
    (i : σ) (hi : coefficient e (restrictSection φ (s i)) = 1) :
    φ ≫ sectionsMorphism k s hs =
      coordinatesMap Y (φ.appTop.hom.comp k)
        (fun j => coefficient e (restrictSection φ (s j))) i hi := by
  let U := SectionOpens.isoOpen (s i)
  have hp : φ ⁻¹ᵁ U = ⊤ := by
    rw [show U = SectionOpens.isoOpen (s i) from rfl, preimage_isoOpen (s i) φ e, hi]
    exact (isUnit_iff_basicOpen_top _).mp isUnit_one
  have hr : Set.range φ ⊆ Set.range U.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have h : y ∈ φ ⁻¹ᵁ U := by rw [hp]; trivial
    exact h
  let l := IsOpenImmersion.lift U.ι φ hr
  have hl : l ≫ U.ι = φ := IsOpenImmersion.lift_fac U.ι φ hr
  let : IsOpenImmersion l := IsOpenImmersion.of_comp l U.ι
  obtain ⟨c, hc⟩ := overlap_coefficients φ U.ι (𝟙 Y) l (by simpa using hl.symm)
    e (sectionFrame (s i))
  have hci : (c : Γ(Y, ⊤)) = 1 := by
    have h := hc (s i)
    simpa only [U, sectionFrame_normalized, map_one, hi, Scheme.Hom.id_appTop,
      CommRingCat.id_apply, mul_one] using h.symm
  have hc' (j : σ) : l.appTop (coefficient (sectionFrame (s i))
      (restrictSection U.ι (s j))) = coefficient e (restrictSection φ (s j)) := by
    simpa only [hci, Scheme.Hom.id_appTop, CommRingCat.id_apply, one_mul] using hc (s j)
  conv_lhs => rw [← hl, Category.assoc, sectionsMorphism_local, coordinatesMap_natural]
  congr 1
  · rw [← RingHom.comp_assoc, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, hl]
  · exact funext hc'
lemma restricted_sections_cover {M : X.Modules} (s : σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (φ : Y ⟶ X) [IsOpenImmersion φ] :
    (⨆ i, SectionOpens.isoOpen (restrictSection φ (s i))) = ⊤ := by
  simp_rw [isoOpen_restrictSection]
  rw [← Scheme.Hom.preimage_iSup, hs, Scheme.Hom.preimage_top]
lemma coefficient_composite_frame {Z : Scheme} {M : X.Modules}
    (φ : Y ⟶ X) (ψ : Z ⟶ Y) [IsOpenImmersion φ] [IsOpenImmersion ψ]
    (e : (M.restrict φ).restrict ψ ≅ O Z) (s : O X ⟶ M) :
    coefficient ((Scheme.Modules.restrictFunctorComp ψ φ).app M ≪≫ e)
      (restrictSection (ψ ≫ φ) s) = coefficient e (restrictSection ψ (restrictSection φ s)) := by
  rw [coefficient_transport]
  change coefficient e (restrictSection (ψ ≫ φ) s ≫
    (Scheme.Modules.restrictFunctorComp ψ φ).hom.app M) = _
  rw [restrictSection_comp]
lemma sectionsMorphism_restrict {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (φ : Y ⟶ X) [IsOpenImmersion φ] :
    φ ≫ sectionsMorphism k s hs =
      sectionsMorphism (φ.appTop.hom.comp k) (fun i => restrictSection φ (s i))
        (restricted_sections_cover s hs φ) := by
  let t (i : σ) := restrictSection φ (s i)
  let ht := restricted_sections_cover s hs φ
  apply (Y.openCoverOfIsOpenCover (fun i => SectionOpens.isoOpen (t i)) ht).hom_ext
  intro i
  change σ at i
  let U := SectionOpens.isoOpen (t i)
  let e := (Scheme.Modules.restrictFunctorComp U.ι φ).app M ≪≫ sectionFrame (t i)
  have he (j : σ) : coefficient e (restrictSection (U.ι ≫ φ) (s j)) =
      coefficient (sectionFrame (t i)) (restrictSection U.ι (t j)) :=
    coefficient_composite_frame φ U.ι (sectionFrame (t i)) (s j)
  have hi : coefficient e (restrictSection (U.ι ≫ φ) (s i)) = 1 := by
    rw [he, sectionFrame_normalized]
  change U.ι ≫ (φ ≫ sectionsMorphism k s hs) =
    U.ι ≫ sectionsMorphism (φ.appTop.hom.comp k) t ht
  rw [← Category.assoc, sectionsMorphism_frame k s hs (U.ι ≫ φ) e i hi,
    sectionsMorphism_local]
  congr 1
  exact funext he
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 62: OAI.AlgebraicGeometry.Seshadri.Projective.ClosedEmbedding
section
noncomputable section
noncomputable section
open CategoryTheory
open CategoryTheory.Category CategoryTheory.Functor
universe v u v₁ v₂ u₁ u₂
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry
open MvPolynomial HomogeneousLocalization
variable {K σ R : Type 0} [CommRing K] [CommRing R]
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
lemma polynomial_irrelevant_le :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule σ K)).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X (R := K) : σ → MvPolynomial σ K)) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn p hp
  change p ∈ idealOfVars σ K
  rw [← pow_one (idealOfVars σ K), mem_pow_idealOfVars_iff]
  intro d hd
  change 1 ≤ d.sum fun _ v => v
  rw [Finsupp.sum, ← hp.degree_eq_sum_deg_support hd]
  exact hn
lemma projective_coordinate_cover :
    (⨆ i : σ, Proj.basicOpen (homogeneousSubmodule σ K) (X i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ _ polynomial_irrelevant_le
public def projectiveCoordinateCover : (Proj (homogeneousSubmodule σ K)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan _ (X (R := K))
    (m := fun _ => 1) (fun i => isHomogeneous_X K i) (fun _ => by decide)
    polynomial_irrelevant_le
lemma normalized_evalAway_surjective (k : K →+* R) (a : σ → R)
    (i : σ) (hi : a i = 1) (h : Function.Surjective (eval₂Hom k a)) :
    Function.Surjective (evalAway (𝒜 := homogeneousSubmodule σ K) (eval₂Hom k a)
      (X i) (by simpa only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : R)))) := by
  let F := evalAway (𝒜 := homogeneousSubmodule σ K) (eval₂Hom k a)
    (X i) (by simpa only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : R)))
  have hC (r : K) : C r ∈ homogeneousSubmodule σ K (0 • 1) := by simp
  have hX (j : σ) : X j ∈ homogeneousSubmodule σ K (1 • 1) := by
    simpa using isHomogeneous_X K j
  let c : K →+* Away (homogeneousSubmodule σ K) (X i) :=
    (HomogeneousLocalization.fromZeroRingHom _ _).comp
      { toFun := fun r => ⟨C r, isHomogeneous_C _ _⟩
        map_one' := Subtype.ext C_1
        map_mul' := fun _ _ => Subtype.ext C_mul
        map_zero' := Subtype.ext C_0
        map_add' := fun _ _ => Subtype.ext C_add }
  let b (j : σ) := Away.mk _ (isHomogeneous_X K i) 1 (X j) (hX j)
  have hc (r : K) : F (c r) = k r := by
    change F (Away.mk _ (isHomogeneous_X K i) 0 (C r) (hC r)) = k r
    have H := evalAway_mk_clear (eval₂Hom k a) (isHomogeneous_X K i)
      (show IsUnit ((eval₂Hom k a) (X i)) by simpa only [eval₂Hom_X', hi] using
        (isUnit_one : IsUnit (1 : R))) 0 (C r) (hC r)
    simpa only [F, eval₂Hom_C, eval₂Hom_X', pow_zero, mul_one] using H
  have hb (j : σ) : F (b j) = a j := by
    have H := evalAway_mk_clear (eval₂Hom k a) (isHomogeneous_X K i)
      (show IsUnit ((eval₂Hom k a) (X i)) by simpa only [eval₂Hom_X', hi] using
        (isUnit_one : IsUnit (1 : R))) 1 (X j) (hX j)
    simpa only [F, b, eval₂Hom_X', hi, one_pow, mul_one] using H
  have H : F.comp (eval₂Hom c b) = eval₂Hom k a := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simpa only [RingHom.comp_apply, eval₂Hom_C] using hc r
    · intro j
      simpa only [RingHom.comp_apply, eval₂Hom_X'] using hb j
  intro r
  obtain ⟨p, hp⟩ := h r
  exact ⟨eval₂Hom c b p, (RingHom.congr_fun H p).trans hp⟩
lemma normalized_coordinates_closed {X : Scheme.{0}} [IsAffine X]
    (k : K →+* Γ(X, ⊤)) (a : σ → Γ(X, ⊤)) (i : σ) (hi : a i = 1)
    (h : Function.Surjective (eval₂Hom k a)) :
    IsClosedImmersion (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (evalAway (𝒜 := homogeneousSubmodule σ K) (eval₂Hom k a) (MvPolynomial.X i)
        (by simpa only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : Γ(X, ⊤))))))) := by
  have := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (evalAway (𝒜 := homogeneousSubmodule σ K) (eval₂Hom k a)
      (MvPolynomial.X i) (by simpa only [eval₂Hom_X', hi] using
        (isUnit_one : IsUnit (1 : Γ(X, ⊤))))))
    (normalized_evalAway_surjective k a i hi h)
  infer_instance
end
end MaximalSeshadri.Projective
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames MvPolynomial
variable {K σ : Type 0} [CommRing K] {X : Scheme.{0}}
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
theorem sectionsMorphism_isClosedImmersion {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hcover : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (haff : ∀ i, IsAffine (SectionOpens.isoOpen (s i)).toScheme)
    (hgen : ∀ i, Function.Surjective
      (eval₂Hom (((SectionOpens.isoOpen (s i)).ι.appTop.hom).comp k)
        (fun j => coefficient (sectionFrame (s i))
          (restrictSection (SectionOpens.isoOpen (s i)).ι (s j))))) :
    IsClosedImmersion (sectionsMorphism k s hcover) := by
  let V := projectiveCoordinateCover (K := K) (σ := σ)
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) V.openCover
  intro i
  change σ at i
  let U := SectionOpens.isoOpen (s i)
  let : IsAffine U.toScheme := haff i
  let k' := U.ι.appTop.hom.comp k
  let a : σ → Γ(U.toScheme, ⊤) := fun j => coefficient (sectionFrame (s i)) (restrictSection U.ι (s j))
  have hi : a i = 1 := sectionFrame_normalized (s i)
  let g := U.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (evalAway (𝒜 := homogeneousSubmodule σ K) (eval₂Hom k' a) (MvPolynomial.X i)
      (by simpa only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : Γ(U.toScheme, ⊤))))))
  have hg : IsClosedImmersion g := normalized_coordinates_closed k' a i hi (hgen i)
  let chart := Proj.awayι (homogeneousSubmodule σ K) (MvPolynomial.X i)
    (isHomogeneous_X K i) (show 0 < 1 by decide)
  have : IsOpenImmersion chart := V.map_prop i
  have H : IsPullback g U.ι chart (sectionsMorphism k s hcover) := by
    apply IsOpenImmersion.isPullback
    · exact (sectionsMorphism_local k s hcover i).trans (Category.assoc _ _ _).symm
    · have hrange : chart.opensRange =
          Proj.basicOpen (homogeneousSubmodule σ K) (MvPolynomial.X i) :=
        Proj.opensRange_awayι _ _ (isHomogeneous_X K i) (show 0 < 1 by decide)
      rw [hrange, sectionsMorphism_preimage, Scheme.Opens.opensRange_ι]
  change IsClosedImmersion (pullback.snd (sectionsMorphism k s hcover) chart)
  rw [← H.flip.isoPullback_inv_snd]
  infer_instance
end
end MaximalSeshadri.Projective
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
variable {X Y : Scheme.{0}} {ι : Type 0}
theorem closedImmersion_of_source_charts (f : X ⟶ Y) [UniversallyClosed f]
    (U : ι → X.Opens) (V : ι → Y.Opens)
    (hU : (⨆ i, U i) = ⊤) (g : ∀ i, (U i).toScheme ⟶ (V i).toScheme)
    (hg : ∀ i, IsClosedImmersion (g i))
    (hcomm : ∀ i, (U i).ι ≫ f = g i ≫ (V i).ι)
    (hpre : ∀ i, f ⁻¹ᵁ V i = U i) : IsClosedImmersion f := by
  have hinj : Function.Injective f := by
    intro x y hxy
    have hx : x ∈ ⨆ i, U i := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    have hy : y ∈ U i := by
      rw [← hpre i]
      change f y ∈ V i
      rw [← hxy]
      change x ∈ f ⁻¹ᵁ V i
      rw [hpre]
      exact hi
    have he (z : (U i).toScheme) : (g i z).val = f z.val :=
      (congrArg (fun a : (U i).toScheme ⟶ Y => a z) (hcomm i)).symm
    have hz : g i ⟨x, hi⟩ = g i ⟨y, hy⟩ := by
      apply Subtype.ext
      exact (he ⟨x, hi⟩).trans (hxy.trans (he ⟨y, hy⟩).symm)
    have := (g i).isClosedEmbedding.injective hz
    exact congrArg Subtype.val this
  have hstalk : SurjectiveOnStalks f := by
    apply IsZariskiLocalAtSource.of_openCover (P := @SurjectiveOnStalks)
      (X.openCoverOfIsOpenCover U hU)
    intro i
    change ι at i
    change SurjectiveOnStalks ((U i).ι ≫ f)
    rw [hcomm]
    have := hg i
    infer_instance
  exact ⟨Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap f.continuous hinj f.isClosedMap⟩
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open scoped AlgebraicGeometry
variable {K σ : Type 0} [CommRing K]
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
public def projectiveBase : Proj (homogeneousSubmodule σ K) ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (projectiveConstants (σ := σ)))
lemma evalAway_constants {R : Type 0} [CommRing R] (k : K →+* R) (a : σ → R)
    (i : σ) (hi : a i = 1) :
    (evalAway (𝒜 := homogeneousSubmodule σ K) (eval₂Hom k a) (X i)
      (by simpa only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : R)))).comp
      ((fromZeroRingHom (homogeneousSubmodule σ K) (.powers (X i))).comp
        projectiveConstants) = k := by
  apply RingHom.ext
  intro c
  change IsLocalization.Away.lift (X i)
    (by simpa only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : R)))
    (HomogeneousLocalization.fromZeroRingHom (homogeneousSubmodule σ K)
      (.powers (X i)) (projectiveConstants c)).val = k c
  change IsLocalization.Away.lift (X i)
    (by simpa only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : R)))
    (algebraMap (MvPolynomial σ K) (Localization.Away (X i)) (C c)) = k c
  rw [IsLocalization.Away.lift_eq, eval₂Hom_C]

theorem coordinatesMap_over {X : Scheme.{0}} (k : K →+* Γ(X, ⊤))
    (a : σ → Γ(X, ⊤)) (i : σ) (hi : a i = 1) :
    coordinatesMap X k a i hi ≫ projectiveBase =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom k) := by
  simp only [coordinatesMap, fromUnitCoordinate, projectiveBase, Category.assoc,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact congrArg CommRingCat.ofHom (evalAway_constants k a i hi)

theorem sectionsMorphism_over {X : Scheme.{0}} {M : X.Modules}
    (k : K →+* Γ(X, ⊤)) (s : σ → (MaximalSeshadri.Frames.O X ⟶ M))
    (hcover : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) :
    sectionsMorphism k s hcover ≫ projectiveBase =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom k) := by
  apply (X.openCoverOfIsOpenCover (fun i => SectionOpens.isoOpen (s i)) hcover).hom_ext
  intro i
  change σ at i
  change (SectionOpens.isoOpen (s i)).ι ≫ _ = _
  rw [← Category.assoc, sectionsMorphism_local, coordinatesMap_over]
  change _ = (SectionOpens.isoOpen (s i)).ι ≫ X.toSpecΓ ≫ _
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp]
  rfl
end
end MaximalSeshadri.Projective
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames
variable {K σ ι : Type 0} [CommRing K] {X : Scheme.{0}}
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
theorem sectionsMorphism_closed_on_cover {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hcover : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [UniversallyClosed (sectionsMorphism k s hcover)]
    (a : ι → σ) (hsub : (⨆ i, SectionOpens.isoOpen (s (a i))) = ⊤)
    (haff : ∀ i, IsAffine (SectionOpens.isoOpen (s (a i))).toScheme)
    (hgen : ∀ i, Function.Surjective
      (eval₂Hom (((SectionOpens.isoOpen (s (a i))).ι.appTop.hom).comp k)
        (fun j => coefficient (sectionFrame (s (a i)))
          (restrictSection (SectionOpens.isoOpen (s (a i))).ι (s j))))) :
    IsClosedImmersion (sectionsMorphism k s hcover) := by
  let U (i : ι) := SectionOpens.isoOpen (s (a i))
  let V (i : ι) := Proj.basicOpen (homogeneousSubmodule σ K) (MvPolynomial.X (a i))
  let k' (i : ι) := (U i).ι.appTop.hom.comp k
  let b (i : ι) (j : σ) := coefficient (sectionFrame (s (a i)))
    (restrictSection (U i).ι (s j))
  have hb (i : ι) : b i (a i) = 1 := sectionFrame_normalized (s (a i))
  let g (i : ι) := (U i).toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (evalAway (𝒜 := homogeneousSubmodule σ K) (eval₂Hom (k' i) (b i)) (MvPolynomial.X (a i))
      (by simpa only [eval₂Hom_X', hb] using (isUnit_one : IsUnit (1 : Γ((U i).toScheme, ⊤))))))
  let e (i : ι) := Proj.basicOpenIsoSpec (homogeneousSubmodule σ K) (MvPolynomial.X (a i))
    (isHomogeneous_X K (a i)) (by decide : 0 < (1 : ℕ))
  apply MaximalSeshadri.Geometry.closedImmersion_of_source_charts
    (sectionsMorphism k s hcover) U V hsub (fun i => g i ≫ (e i).inv)
  · intro i
    let : IsAffine (U i).toScheme := haff i
    have : IsClosedImmersion (g i) := normalized_coordinates_closed (k' i) (b i) (a i) (hb i) (hgen i)
    infer_instance
  · intro i
    rw [sectionsMorphism_local]
    rfl
  · intro i
    exact sectionsMorphism_preimage k s hcover (a i)
end
end MaximalSeshadri.Projective
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames
variable {K σ : Type 0} [CommRing K] {X : Scheme.{0}}
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
public instance projectiveBase_separated : IsSeparated (projectiveBase (K := K) (σ := σ)) := by
  unfold projectiveBase
  infer_instance
public instance sectionsMorphism_proper {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hcover : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsProper (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom k))] :
    IsProper (sectionsMorphism k s hcover) := by
  have : IsProper (sectionsMorphism k s hcover ≫ projectiveBase) := by
    rw [sectionsMorphism_over]
    infer_instance
  exact IsProper.of_comp _ projectiveBase
lemma toSpec_scalarMap (p : X ⟶ Spec (CommRingCat.of K)) :
    X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)) = p := by
  change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop) = p
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality]
  simp
end
end MaximalSeshadri.Projective
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped AlgebraicGeometry
lemma finiteType_coordinates {K R : Type 0} [CommRing K] [CommRing R]
    (k : K →+* R) (hk : k.FiniteType) :
    ∃ n : ℕ, ∃ a : Fin n → R, Function.Surjective (eval₂Hom k a) := by
  let := k.toAlgebra
  have : Algebra.FiniteType K R := hk
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType K R)
  refine ⟨n, fun i => f (X i), ?_⟩
  have heq : eval₂Hom k (fun i => f (X i)) = f.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact (eval₂Hom_C _ _ _).trans (f.commutes c).symm
    · intro i
      exact eval₂Hom_X' _ _ _
  rw [heq]
  exact hf
theorem affine_coordinate_generators {K : Type 0} [CommRing K] {X : Scheme.{0}}
    [IsAffine X] (p : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p] :
    ∃ n : ℕ, ∃ a : Fin n → Γ(X, ⊤), Function.Surjective
      (eval₂Hom (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) a) := by
  have hp : p.appTop.hom.FiniteType :=
    HasRingHomProperty.appTop (P := @LocallyOfFiniteType) _ inferInstance
  have he : (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv).surjective
  exact finiteType_coordinates _ (hp.comp he)
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 63: OAI.AlgebraicGeometry.Seshadri.Divisors.LinearSections
section
noncomputable section
section
namespace MaximalSeshadri.Frames
noncomputable section
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{0}}
lemma coefficient_add {M : X.Modules} (e : M ≅ O X) (s t : O X ⟶ M) :
    coefficient e (s + t) = coefficient e s + coefficient e t := by
  simp [coefficient, endValue, Preadditive.add_comp]
  rfl
lemma coefficient_zero {M : X.Modules} (e : M ≅ O X) :
    coefficient e (0 : O X ⟶ M) = 0 := by
  simp [coefficient, endValue]
  rfl
lemma coefficient_sum {M : X.Modules} (e : M ≅ O X) {ι : Type*}
    (s : ι → (O X ⟶ M)) (T : Finset ι) :
    coefficient e (∑ i ∈ T, s i) = ∑ i ∈ T, coefficient e (s i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [coefficient_zero]
  | @insert i T hi ih => simp [Finset.sum_insert, hi, coefficient_add, ih]
lemma restrictSection_add (φ : Y ⟶ X) [IsOpenImmersion φ] {M : X.Modules}
    (s t : O X ⟶ M) : restrictSection φ (s + t) = restrictSection φ s + restrictSection φ t := by
  ext U a
  rfl
lemma restrictSection_zero (φ : Y ⟶ X) [IsOpenImmersion φ] {M : X.Modules} :
    restrictSection φ (0 : O X ⟶ M) = 0 := by
  ext U value
  rfl
lemma restrictSection_sum (φ : Y ⟶ X) [IsOpenImmersion φ] {M : X.Modules}
    {ι : Type*} (s : ι → (O X ⟶ M)) (T : Finset ι) :
    restrictSection φ (∑ i ∈ T, s i) = ∑ i ∈ T, restrictSection φ (s i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [restrictSection_zero]
  | @insert i T hi ih => simp [Finset.sum_insert, hi, restrictSection_add, ih]
lemma coefficient_scalar_comp {M : X.Modules} (e : M ≅ O X)
    (a : Γ(X, ⊤)) (s : O X ⟶ M) :
    coefficient e (scalarEnd a ≫ s) = a * coefficient e s := by
  rw [coefficient, Category.assoc, endValue_comp, endValue_scalarEnd]
  rfl
lemma coefficient_restrict_scalar_comp (φ : Y ⟶ X) [IsOpenImmersion φ]
    {M : X.Modules} (e : M.restrict φ ≅ O Y) (a : Γ(X, ⊤)) (s : O X ⟶ M) :
    coefficient e (restrictSection φ (scalarEnd a ≫ s)) =
      φ.appTop a * coefficient e (restrictSection φ s) := by
  have h : restrictSection φ (scalarEnd a ≫ s) =
      (restrictSection φ (scalarEnd a) ≫ (Scheme.Modules.restrictUnitIso φ).hom) ≫
        restrictSection φ s := by
    let restriction : X.Modules ⥤ Y.Modules := Scheme.Modules.restrictFunctor φ
    let unitIso : restriction.obj (O X) ≅ O Y := Scheme.Modules.restrictUnitIso φ
    change unitIso.inv ≫ restriction.map (scalarEnd a ≫ s) =
      (unitIso.inv ≫ restriction.map (scalarEnd a) ≫ unitIso.hom) ≫
        unitIso.inv ≫ restriction.map s
    simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
  rw [h]
  calc
    _ = endValue ((restrictSection φ (scalarEnd a) ≫
        (Scheme.Modules.restrictUnitIso φ).hom) ≫ (restrictSection φ s ≫ e.hom)) :=
      congrArg endValue (Category.assoc _ _ _)
    _ = endValue (restrictSection φ (scalarEnd a) ≫
        (Scheme.Modules.restrictUnitIso φ).hom) * coefficient e (restrictSection φ s) :=
      endValue_comp _ _
    _ = _ := by rw [endValue_restrict, endValue_scalarEnd]
end
end MaximalSeshadri.Frames
end
end
end
end
section -- MOD 64: OAI.AlgebraicGeometry.Seshadri.Projective.HyperplaneSection
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
universe u
variable {K σ : Type 0} [CommRing K] [Fintype σ] {X : Scheme.{0}}
lemma coordinatesMap_hyperplane (k : K →+* Γ(X, ⊤))
    (a : σ → Γ(X, ⊤)) (i : σ) (hi : a i = 1) (t : σ → K) :
    coordinatesMap X k a i hi ⁻¹ᵁ Proj.basicOpen (PolyGrade K σ) (linearEquation t) =
      X.basicOpen (∑ j, k (t j) * a j) := by
  rw [coordinatesMap, Scheme.Hom.comp_preimage,
    fromUnitCoordinate_preimage _ (coordinates_X_mem (K := K) i) _
      (by simpa only [MvPolynomial.eval₂Hom_X'] using hi) (by decide)
      (linearEquation_homogeneous t)]
  simp only [linearEquation, map_sum, map_mul, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', Scheme.toSpecΓ_preimage_basicOpen]
public def sectionCombination {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (t : σ → K) : O X ⟶ M :=
  ∑ j, scalarEnd (k (t j)) ≫ s j
theorem sectionsMorphism_hyperplane {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hcover : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (t : σ → K) :
    sectionsMorphism k s hcover ⁻¹ᵁ Proj.basicOpen (PolyGrade K σ) (linearEquation t) =
      SectionOpens.isoOpen (sectionCombination k s t) := by
  classical
  ext x
  have hx : x ∈ ⨆ i, SectionOpens.isoOpen (s i) := by rw [hcover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  let U := SectionOpens.isoOpen (s i)
  have H : U.ι ⁻¹ᵁ (sectionsMorphism k s hcover ⁻¹ᵁ
      Proj.basicOpen (PolyGrade K σ) (linearEquation t)) =
      U.ι ⁻¹ᵁ SectionOpens.isoOpen (sectionCombination k s t) := by
    rw [← Scheme.Hom.comp_preimage, sectionsMorphism_local,
      coordinatesMap_hyperplane, preimage_isoOpen (sectionCombination k s t) U.ι
        (sectionFrame (s i))]
    congr 1
    simp only [sectionCombination, restrictSection_sum, coefficient_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact (coefficient_restrict_scalar_comp U.ι (sectionFrame (s i)) (k (t j)) (s j)).symm
  exact Set.ext_iff.mp (congrArg SetLike.coe H) (⟨x, hi⟩ : U.toScheme)
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 65: OAI.AlgebraicGeometry.Seshadri.Divisors.SectionChart
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [CommRing K] {X : Scheme}
lemma projective_factor_open (h : X ⟶ Proj (PolyGrade K σ)) (U : X.affineOpens)
    (i : σ) (φ : PolyChart (R := K) i →+* Γ(X, U.1))
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide) =
        U.2.fromSpec ≫ h) :
    U.1 ≤ h ⁻¹ᵁ Proj.basicOpen (PolyGrade K σ) (MvPolynomial.X i) := by
  intro x hx
  have hx' : x ∈ (U.1 : Set X) := hx
  rw [← U.2.range_fromSpec] at hx'
  obtain ⟨y, rfl⟩ := hx'
  change h (U.2.fromSpec y) ∈ Proj.basicOpen (PolyGrade K σ) (MvPolynomial.X i)
  rw [← Scheme.Hom.comp_apply, ← hφ]
  have hh : (Spec.map (CommRingCat.ofHom φ) ≫
    Proj.awayι (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide)) y ∈
    (Proj.awayι (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide)).opensRange :=
      ⟨_, rfl⟩
  rwa [Proj.opensRange_awayι] at hh
public def sectionFrameOn {M : X.Modules} (s : O X ⟶ M) (U : X.Opens)
    (hU : U ≤ SectionOpens.isoOpen s) : M.restrict U.ι ≅ O U.toScheme :=
  (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι hU).symm).app M ≪≫
    (Scheme.Modules.restrictFunctorComp (X.homOfLE hU) (SectionOpens.isoOpen s).ι).app M ≪≫
      restrictFrame (X.homOfLE hU) (sectionFrame s)
lemma sectionFrameOn_coefficient {M : X.Modules} (s t : O X ⟶ M) (U : X.Opens)
    (hU : U ≤ SectionOpens.isoOpen s) :
    coefficient (sectionFrameOn s U hU) (restrictSection U.ι t) =
      (X.homOfLE hU).appTop (coefficient (sectionFrame s)
        (restrictSection (SectionOpens.isoOpen s).ι t)) := by
  unfold sectionFrameOn
  rw [coefficient_transport]
  change coefficient
    ((Scheme.Modules.restrictFunctorComp (X.homOfLE hU) (SectionOpens.isoOpen s).ι).app M ≪≫
      restrictFrame (X.homOfLE hU) (sectionFrame s))
    (restrictSection U.ι t ≫ (Scheme.Modules.restrictFunctorCongr
      (X.homOfLE_ι hU).symm).hom.app M) = _
  rw [restrictSection_congr, coefficient_restrict_comp]
lemma sectionFrameOn_normalized {M : X.Modules} (s : O X ⟶ M) (U : X.Opens)
    (hU : U ≤ SectionOpens.isoOpen s) :
    coefficient (sectionFrameOn s U hU) (restrictSection U.ι s) = 1 := by
  rw [sectionFrameOn_coefficient, sectionFrame_normalized, map_one]
lemma sectionsMorphism_on {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hcover : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (i : σ) (U : X.Opens) (hU : U ≤ SectionOpens.isoOpen (s i)) :
    U.ι ≫ sectionsMorphism k s hcover =
      coordinatesMap U.toScheme (U.ι.appTop.hom.comp k)
        (fun j => coefficient (sectionFrameOn (s i) U hU) (restrictSection U.ι (s j)))
        i (sectionFrameOn_normalized (s i) U hU) := by
  conv_lhs => rw [← X.homOfLE_ι hU, Category.assoc, sectionsMorphism_local,
    coordinatesMap_natural]
  congr 1
  · rw [← RingHom.comp_assoc, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, X.homOfLE_ι]
  · funext j
    exact (sectionFrameOn_coefficient (s i) (s j) U hU).symm
lemma affine_coordinates_factor (U : X.affineOpens) (k : K →+* Γ(U.1.toScheme, ⊤))
    (a : σ → Γ(U.1.toScheme, ⊤)) (i : σ) (hi : a i = 1) :
    U.2.isoSpec.inv ≫ coordinatesMap U.1.toScheme k a i hi =
      fromUnitCoordinate (MvPolynomial.eval₂Hom (U.1.topIso.hom.hom.comp k)
        (fun j => U.1.topIso.hom (a j))) (by decide) (coordinates_X_mem i)
        (by simpa only [MvPolynomial.eval₂Hom_X', hi, map_one] using
          (isUnit_one : IsUnit (1 : Γ(X, U.1)))) := by
  rw [coordinatesMap, ← Category.assoc]
  have he : U.2.isoSpec.inv ≫ U.1.toScheme.toSpecΓ = Spec.map U.1.topIso.hom := by
    let : IsAffine U.1.toScheme := U.2
    change (Spec.map U.1.topIso.hom ≫ U.1.toScheme.isoSpec.inv) ≫ _ = _
    simp only [Category.assoc, Scheme.isoSpec_inv_toSpecΓ, Category.comp_id]
  rw [he]
  change Spec.map (CommRingCat.ofHom U.1.topIso.hom.hom) ≫ _ = _
  rw [fromUnitCoordinate_natural]
  congr 1
  exact coordinates_eval_natural _ _ _
lemma evalAway_coordinate {R : Type} [CommRing R] (k : K →+* R) (a : σ → R)
    (i : σ) (hi : a i = 1) (j : σ) :
    evalAway (MvPolynomial.eval₂Hom k a) (MvPolynomial.X i)
      (by simpa only [MvPolynomial.eval₂Hom_X', hi] using
        (isUnit_one : IsUnit (1 : R))) (chartCoordinate i j) = a j := by
  have hh := evalAway_mk_clear (MvPolynomial.eval₂Hom k a) (poly_X_mem i)
    (by simpa only [MvPolynomial.eval₂Hom_X', hi] using
        (isUnit_one : IsUnit (1 : R))) 1 (MvPolynomial.X j)
      (by simpa using (poly_X_mem (R := K) j))
  simpa only [chartCoordinate, MvPolynomial.eval₂Hom_X', hi, one_pow, mul_one] using hh
theorem sectionsMorphism_affine_equation [Fintype σ] {M : X.Modules}
    (k : K →+* Γ(X, ⊤)) (s : σ → (O X ⟶ M))
    (hcover : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (U : X.affineOpens) (i : σ) (φ : PolyChart (R := K) i →+* Γ(X, U.1))
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide) =
        U.2.fromSpec ≫ sectionsMorphism k s hcover) :
    ∃ e : M.restrict U.1.ι ≅ O U.1.toScheme, ∀ t : σ → K,
      U.1.topIso.hom (coefficient e (restrictSection U.1.ι (sectionCombination k s t))) =
        ∑ j, φ (chartConstants i (t j)) * φ (chartCoordinate i j) := by
  have hU := projective_factor_open (sectionsMorphism k s hcover) U i φ hφ
  rw [sectionsMorphism_preimage] at hU
  let e := sectionFrameOn (s i) U.1 hU
  let a (j : σ) : Γ(X, U.1) :=
    U.1.topIso.hom (coefficient e (restrictSection U.1.ι (s j)))
  let kU : K →+* Γ(X, U.1) := U.1.topIso.hom.hom.comp (U.1.ι.appTop.hom.comp k)
  have hai : a i = 1 := by simp only [a, e, sectionFrameOn_normalized, map_one]
  have hφ' : φ = evalAway (MvPolynomial.eval₂Hom kU a) (MvPolynomial.X i)
      (by simpa only [MvPolynomial.eval₂Hom_X', hai] using
        (isUnit_one : IsUnit (1 : Γ(X, U.1)))) := by
    apply_fun CommRingCat.ofHom
    · apply Spec.map_injective
      rw [← cancel_mono (Proj.awayι (PolyGrade K σ) (MvPolynomial.X i)
        (poly_X_mem i) (by decide))]
      rw [hφ, ← U.2.isoSpec_inv_ι, Category.assoc, sectionsMorphism_on k s hcover i U.1 hU,
        affine_coordinates_factor]
      rfl
    · exact fun _ _ hh => congrArg CommRingCat.Hom.hom hh
  have hcoord (j : σ) : φ (chartCoordinate i j) = a j := by
    rw [hφ']
    exact evalAway_coordinate kU a i hai j
  have hconst (c : K) : φ (chartConstants i c) = kU c := by
    rw [hφ']
    exact RingHom.congr_fun (evalAway_constants kU a i hai) c
  refine ⟨e, fun t => ?_⟩
  simp only [sectionCombination, restrictSection_sum, coefficient_sum, map_sum, hconst, hcoord]
  apply Finset.sum_congr rfl
  intro j hj
  rw [coefficient_restrict_scalar_comp, map_mul]
  rfl
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 66: OAI.AlgebraicGeometry.Seshadri.Projective.HyperplanePullback
section
noncomputable section
section
namespace MaximalSeshadri.IdealPullback
noncomputable section
open AlgebraicGeometry CategoryTheory
variable {X : Scheme} {R : Type} [CommRing R]
lemma specIdeal_injective : Function.Injective (specIdeal (R := R)) := by
  intro I J h
  have hh := congrArg (fun A => A.ideal ⟨⊤, isAffineOpen_top (Spec (.of R))⟩) h
  simp only [specIdeal_top] at hh
  have hh' := congrArg (Ideal.map (Scheme.ΓSpecIso (.of R)).hom.hom) hh
  have he : (Scheme.ΓSpecIso (.of R)).hom.hom.comp
      (Scheme.ΓSpecIso (.of R)).inv.hom = RingHom.id R := by
    exact congrArg CommRingCat.Hom.hom (Iso.inv_hom_id (Scheme.ΓSpecIso (.of R)))
  simpa only [Ideal.map_map, he, Ideal.map_id] using hh'
lemma comap_fromSpec (I : X.IdealSheafData) (U : X.affineOpens) :
    I.comap U.2.fromSpec = specIdeal (I.ideal U) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [← U.2.isoSpec_inv_ι, Scheme.IdealSheafData.comap_comp, comap_top,
    comap_ι_top, U.2.isoSpec_inv_appTop, specIdeal_top]
  rw [Ideal.map_map]
  congr 1
  simp only [← CommRingCat.hom_comp, Iso.inv_hom_id_assoc]
  rfl
end
end MaximalSeshadri.IdealPullback
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open MaximalSeshadri.Frames MaximalSeshadri.IdealPullback
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [Field K] [Fintype σ] {X : Scheme}
lemma ambientHyperplane_comap_equation
    (h : X ⟶ Proj (PolyGrade K σ)) (v : σ → K) (U : X.affineOpens) (i : σ)
    (φ : PolyChart (R := K) i →+* Γ(X, U.1))
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide) =
        U.2.fromSpec ≫ h) :
    ((ambientHyperplane v).comap h).ideal U =
      Ideal.span {∑ j, φ (chartConstants i (v j)) * φ (chartCoordinate i j)} := by
  apply specIdeal_injective
  rw [← comap_fromSpec, ← Scheme.IdealSheafData.comap_comp, ← hφ,
    Scheme.IdealSheafData.comap_comp, ambientHyperplane_chart, specIdeal_comap,
    Ideal.map_span, Set.image_singleton]
  simp only [map_sum, map_mul]
lemma section_hyperplane_equation {M : X.Modules}
    (k : K →+* Γ(X, ⊤)) (s : σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : σ → K) (U : X.affineOpens) (i : σ)
    (φ : PolyChart (R := K) i →+* Γ(X, U.1))
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide) =
        U.2.fromSpec ≫ sectionsMorphism k s hs) :
    ∃ e : M.restrict U.1.ι ≅ O U.1.toScheme,
      ((ambientHyperplane v).comap (sectionsMorphism k s hs)).ideal U =
        Ideal.span {U.1.topIso.hom (coefficient e
          (restrictSection U.1.ι (sectionCombination k s v)))} := by
  obtain ⟨e, he⟩ := sectionsMorphism_affine_equation k s hs U i φ hφ
  exact ⟨e, (ambientHyperplane_comap_equation _ v U i φ hφ).trans
    (congrArg (fun f => Ideal.span ({f} : Set Γ(X, U.1))) (he v).symm)⟩
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 67: OAI.AlgebraicGeometry.Seshadri.Divisors.SectionIdeal
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open MaximalSeshadri.Frames MaximalSeshadri.IdealPullback
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [Field K] [Fintype σ] {X : Scheme}
public def sectionIdeal {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : σ → K) : X.IdealSheafData :=
  (ambientHyperplane v).comap (sectionsMorphism k s hs)
lemma sectionIdeal_restrict {Y : Scheme} {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : σ → K) (φ : Y ⟶ X) [IsOpenImmersion φ] :
    (sectionIdeal k s hs v).comap φ = sectionIdeal (φ.appTop.hom.comp k)
      (fun i => restrictSection φ (s i)) (restricted_sections_cover s hs φ) v := by
  rw [sectionIdeal, ← Scheme.IdealSheafData.comap_comp, sectionsMorphism_restrict]
  rfl
lemma sectionIdeal_on {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : σ → K) (U : X.affineOpens) (i : σ)
    (hU : U.1 ≤ SectionOpens.isoOpen (s i)) :
    (sectionIdeal k s hs v).ideal U = Ideal.span
      {U.1.topIso.hom (coefficient (sectionFrameOn (s i) U.1 hU)
        (restrictSection U.1.ι (sectionCombination k s v)))} := by
  let e := sectionFrameOn (s i) U.1 hU
  let kU := U.1.topIso.hom.hom.comp (U.1.ι.appTop.hom.comp k)
  let a (j : σ) := U.1.topIso.hom (coefficient e (restrictSection U.1.ι (s j)))
  have hai : a i = 1 := by simp only [a, e, sectionFrameOn_normalized, map_one]
  let φ : PolyChart (R := K) i →+* Γ(X, U.1) :=
    evalAway (eval₂Hom kU a) (MvPolynomial.X i)
      (by simpa only [eval₂Hom_X', hai] using (isUnit_one : IsUnit (1 : Γ(X, U.1))))
  have hφ : Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide) =
        U.2.fromSpec ≫ sectionsMorphism k s hs := by
    rw [← U.2.isoSpec_inv_ι, Category.assoc, sectionsMorphism_on k s hs i U.1 hU,
      affine_coordinates_factor]
    rfl
  have hcoord (j : σ) : φ (chartCoordinate i j) = a j := evalAway_coordinate kU a i hai j
  have hconst (c : K) : φ (chartConstants i c) = kU c :=
    RingHom.congr_fun (evalAway_constants kU a i hai) c
  rw [sectionIdeal, ambientHyperplane_comap_equation _ v U i φ hφ]
  congr 2
  simp only [sectionCombination, restrictSection_sum, coefficient_sum, map_sum,
    hconst, hcoord]
  apply Finset.sum_congr rfl
  intro j hj
  rw [coefficient_restrict_scalar_comp, map_mul]
  rfl
lemma coefficient_span_frame {M : X.Modules} (e f : M ≅ O X) (s : O X ⟶ M)
    {R : Type} [CommRing R] (ρ : Γ(X, ⊤) →+* R) :
    Ideal.span ({ρ (coefficient e s)} : Set R) =
      Ideal.span {ρ (coefficient f s)} := by
  rw [coefficient_change e f, map_mul, ← Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_eq_top.mpr ((frameChange e f).isUnit.map ρ), Ideal.top_mul]
lemma sectionIdeal_on_frame {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : σ → K) (U : X.affineOpens) (i : σ)
    (hU : U.1 ≤ SectionOpens.isoOpen (s i))
    (e : M.restrict U.1.ι ≅ O U.1.toScheme) :
    (sectionIdeal k s hs v).ideal U = Ideal.span
      {U.1.topIso.hom (coefficient e (restrictSection U.1.ι (sectionCombination k s v)))} := by
  rw [sectionIdeal_on k s hs v U i hU]
  exact coefficient_span_frame _ e _ U.1.topIso.hom.hom
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 68: OAI.AlgebraicGeometry.Seshadri.Divisors.SectionTransport
section
noncomputable section
section
namespace MaximalSeshadri.Frames
noncomputable section
open AlgebraicGeometry CategoryTheory
variable {X Y : Scheme} {M N : X.Modules}
lemma restrictSection_postcomp (φ : Y ⟶ X) [IsOpenImmersion φ]
    (s : O X ⟶ M) (f : M ⟶ N) :
    restrictSection φ (s ≫ f) = restrictSection φ s ≫
      (Scheme.Modules.restrictFunctor φ).map f := by
  exact (congrArg (fun morphism => (Scheme.Modules.restrictUnitIso φ).inv ≫ morphism)
    ((Scheme.Modules.restrictFunctor φ).map_comp s f)).trans (Category.assoc _ _ _).symm
public def restrictEndIso (φ : Y ⟶ X) [IsOpenImmersion φ] (a : O X ≅ O X) : O Y ≅ O Y :=
  (Scheme.Modules.restrictUnitIso φ).symm ≪≫
    (Scheme.Modules.restrictFunctor φ).mapIso a ≪≫ Scheme.Modules.restrictUnitIso φ
lemma restrictSection_precomp (φ : Y ⟶ X) [IsOpenImmersion φ]
    (a : O X ≅ O X) (s : O X ⟶ M) :
    restrictSection φ (a.hom ≫ s) = (restrictEndIso φ a).hom ≫ restrictSection φ s := by
  let restriction := Scheme.Modules.restrictFunctor φ
  let unitIso := Scheme.Modules.restrictUnitIso φ
  change unitIso.inv ≫ restriction.map (a.hom ≫ s) =
    (unitIso.inv ≫ restriction.map a.hom ≫ unitIso.hom) ≫
      unitIso.inv ≫ restriction.map s
  exact (restrictSection_postcomp φ a.hom s).trans
    ((congrArg (fun morphism => (unitIso.inv ≫ restriction.map a.hom) ≫ morphism)
      (unitIso.hom_inv_id_assoc (restriction.map s)).symm).trans
        ((Category.assoc (unitIso.inv ≫ restriction.map a.hom) unitIso.hom
          (unitIso.inv ≫ restriction.map s)).symm.trans
            (congrArg (fun morphism => morphism ≫ unitIso.inv ≫ restriction.map s)
              (Category.assoc unitIso.inv (restriction.map a.hom) unitIso.hom))))
lemma coefficient_precomp {M : X.Modules} (e : M ≅ O X)
    (a : O X ⟶ O X) (s : O X ⟶ M) :
    coefficient e (a ≫ s) = endValue a * coefficient e s := by
  exact (congrArg endValue (Category.assoc a s e.hom)).trans (endValue_comp _ _)
public def endUnit (a : O X ≅ O X) : Γ(X, ⊤)ˣ := frameChange (Iso.refl _) a
@[simp] lemma endUnit_val (a : O X ≅ O X) : (endUnit a : Γ(X, ⊤)) = endValue a.hom := by
  simp [endUnit, frameChange]
end
end MaximalSeshadri.Frames
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [CommRing K] {X : Scheme}
lemma twistedSections_cover {M N : X.Modules} (a : O X ≅ O X) (e : M ≅ N)
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) :
    (⨆ i, SectionOpens.isoOpen (a.hom ≫ s i ≫ e.hom)) = ⊤ := by
  simpa only [← Category.assoc, SectionOpens.isoOpen_postcomp,
    SectionOpens.isoOpen_precomp] using hs
lemma sectionsMorphism_twist {M N : X.Modules} (k : K →+* Γ(X, ⊤))
    (a : O X ≅ O X) (e : M ≅ N) (s : σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) :
    sectionsMorphism k (fun i => a.hom ≫ s i ≫ e.hom) (twistedSections_cover a e s hs) =
      sectionsMorphism k s hs := by
  let t (i : σ) := a.hom ≫ s i ≫ e.hom
  apply (X.openCoverOfIsOpenCover (fun i => SectionOpens.isoOpen (s i)) hs).hom_ext
  intro i
  let U := SectionOpens.isoOpen (s i)
  have hU : U ≤ SectionOpens.isoOpen (t i) := by
    simp only [t, ← Category.assoc, SectionOpens.isoOpen_postcomp,
      SectionOpens.isoOpen_precomp]
    exact le_rfl
  let f := (Scheme.Modules.restrictFunctor U.ι).mapIso e.symm ≪≫ sectionFrame (s i)
  let b := sectionFrameOn (t i) U hU
  let c := frameChange f b * endUnit (restrictEndIso U.ι a)
  have hc (j : σ) : coefficient b (restrictSection U.ι (t j)) =
      (c : Γ(U.toScheme, ⊤)) * coefficient (sectionFrame (s i)) (restrictSection U.ι (s j)) := by
    rw [coefficient_change f b]
    have hh : coefficient f (restrictSection U.ι (t j)) =
        endValue (restrictEndIso U.ι a).hom *
          coefficient (sectionFrame (s i)) (restrictSection U.ι (s j)) := by
      dsimp only [f]
      rw [coefficient_transport]
      change coefficient (sectionFrame (s i))
        (restrictSection U.ι (a.hom ≫ s j ≫ e.hom) ≫
          (Scheme.Modules.restrictFunctor U.ι).map e.inv) = _
      rw [← Category.assoc a.hom, restrictSection_postcomp, Category.assoc,
        ← (Scheme.Modules.restrictFunctor U.ι).map_comp, Iso.hom_inv_id,
        (Scheme.Modules.restrictFunctor U.ι).map_id, Category.comp_id,
        restrictSection_precomp, coefficient_precomp]
    rw [hh]
    simp only [c, Units.val_mul, endUnit_val, mul_assoc]
  change U.ι ≫ sectionsMorphism k t _ = U.ι ≫ sectionsMorphism k s hs
  exact (sectionsMorphism_on k t _ i U hU).trans
    ((coordinatesMap_scale _ _ _ _ i i (sectionFrame_normalized (s i))
      (sectionFrameOn_normalized (t i) U hU) c hc).symm.trans
        (sectionsMorphism_local k s hs i).symm)
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 69: OAI.AlgebraicGeometry.Seshadri.Cohomology.SectionIdealExt
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.IdealPullback
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ τ : Type} [Field K] [Fintype σ] [Fintype τ] {X : Scheme}
lemma idealSheaf_ext_local {I J : X.IdealSheafData}
    (h : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ I.ideal U = J.ideal U) : I = J := by
  choose U hx hU using h
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U _ hU
  exact top_unique (fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩)
lemma sectionIdeal_eq_of_combination {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (t : τ → (O X ⟶ M)) (ht : (⨆ i, SectionOpens.isoOpen (t i)) = ⊤)
    (v : σ → K) (w : τ → K) (heq : sectionCombination k s v = sectionCombination k t w) :
    sectionIdeal k s hs v = sectionIdeal k t ht w := by
  apply idealSheaf_ext_local
  intro x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hs.ge (Set.mem_univ x))
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (ht.ge (Set.mem_univ x))
  let W := SectionOpens.isoOpen (s i) ⊓ SectionOpens.isoOpen (t j)
  obtain ⟨_, ⟨U, hUa, rfl⟩, hx, hU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ W from ⟨hi, hj⟩) W.isOpen
  let A : X.affineOpens := ⟨U, hUa⟩
  have hUs : U ≤ SectionOpens.isoOpen (s i) := le_trans hU inf_le_left
  have hUt : U ≤ SectionOpens.isoOpen (t j) := le_trans hU inf_le_right
  let e := sectionFrameOn (s i) U hUs
  refine ⟨A, hx, ?_⟩
  rw [sectionIdeal_on_frame k s hs v A i hUs e,
    sectionIdeal_on_frame k t ht w A j hUt e, heq]
lemma sectionIdeal_twist {M N : X.Modules} (k : K →+* Γ(X, ⊤))
    (a : O X ≅ O X) (e : M ≅ N) (s : σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (v : σ → K) :
    sectionIdeal k (fun i => a.hom ≫ s i ≫ e.hom) (twistedSections_cover a e s hs) v =
      sectionIdeal k s hs v := by
  unfold sectionIdeal
  rw [sectionsMorphism_twist]
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 70: OAI.AlgebraicGeometry.Seshadri.Divisors.PrincipalSectionIdeal
section
noncomputable section
section
namespace MaximalSeshadri.Frames
noncomputable section
open AlgebraicGeometry CategoryTheory
variable {X Y : Scheme}
lemma restrictSection_scalar (φ : Y ⟶ X) [IsOpenImmersion φ]
    {M : X.Modules} (a : Γ(X, ⊤)) (s : O X ⟶ M) :
    restrictSection φ (scalarEnd a ≫ s) = scalarEnd (φ.appTop a) ≫ restrictSection φ s := by
  have h : restrictSection φ (scalarEnd a) ≫ (Scheme.Modules.restrictUnitIso φ).hom =
      scalarEnd (φ.appTop a) := by
    apply endValue_injective
    exact (endValue_restrict φ (scalarEnd a)).trans
      ((congrArg φ.appTop (endValue_scalarEnd a)).trans (endValue_scalarEnd _).symm)
  rw [← h]
  let restriction : X.Modules ⥤ Y.Modules := Scheme.Modules.restrictFunctor φ
  let unitIso : restriction.obj (O X) ≅ O Y := Scheme.Modules.restrictUnitIso φ
  change unitIso.inv ≫ restriction.map (scalarEnd a ≫ s) =
    (unitIso.inv ≫ restriction.map (scalarEnd a) ≫ unitIso.hom) ≫
      unitIso.inv ≫ restriction.map s
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
end
end MaximalSeshadri.Frames
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.IdealPullback
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [Field K] [Fintype σ] {X : Scheme}
lemma sectionCombination_restrict {Y : Scheme} {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (v : σ → K) (φ : Y ⟶ X) [IsOpenImmersion φ] :
    restrictSection φ (sectionCombination k s v) =
      sectionCombination (φ.appTop.hom.comp k) (fun i => restrictSection φ (s i)) v := by
  simp only [sectionCombination, restrictSection_sum, restrictSection_scalar, RingHom.comp_apply]
public def principalGlobalIdeal (a : Γ(X, ⊤)) : X.IdealSheafData where
  ideal U := Ideal.span {X.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op a}
  map_ideal_basicOpen U r := by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    change (X.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op ≫
      X.presheaf.map (homOfLE (X.basicOpen_le r)).op) a = _
    rw [← CategoryTheory.Functor.map_comp]
    rfl
@[simp] lemma principalGlobalIdeal_top [IsAffine X] (a : Γ(X, ⊤)) :
    (principalGlobalIdeal a).ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {a} := by
  change Ideal.span {X.presheaf.map (𝟙 _) a} = _
  rw [CategoryTheory.Functor.map_id]
  rfl
lemma sectionIdeal_framed {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : σ → K) (e : M ≅ O X) :
    sectionIdeal k s hs v = principalGlobalIdeal (coefficient e (sectionCombination k s v)) := by
  apply idealSheaf_ext_local
  intro x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hs.ge (Set.mem_univ x))
  obtain ⟨_, ⟨U, hUa, rfl⟩, hx, hU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hi (SectionOpens.isoOpen (s i)).isOpen
  let A : X.affineOpens := ⟨U, hUa⟩
  refine ⟨A, hx, ?_⟩
  rw [sectionIdeal_on_frame k s hs v A i hU (restrictFrame A.1.ι e), coefficient_restrict]
  congr 2
  change (A.1.ι.appTop ≫ A.1.topIso.hom) _ = _
  apply congrArg (fun morphism : Γ(X, ⊤) ⟶ Γ(X, A.1) =>
    morphism (coefficient e (sectionCombination k s v)))
  rw [A.1.ι_appTop, A.1.topIso_hom]
  exact (X.presheaf.map_comp _ _).symm
lemma sectionIdeal_on_any_frame {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : σ → K) (U : X.affineOpens) (e : M.restrict U.1.ι ≅ O U.1.toScheme) :
    (sectionIdeal k s hs v).ideal U = Ideal.span
      {U.1.topIso.hom (coefficient e (restrictSection U.1.ι (sectionCombination k s v)))} := by
  have h := congrArg (fun J : U.1.toScheme.IdealSheafData =>
    J.ideal ⟨⊤, isAffineOpen_top U.1.toScheme⟩)
    (sectionIdeal_framed (U.1.ι.appTop.hom.comp k)
      (fun i => restrictSection U.1.ι (s i)) (restricted_sections_cover s hs U.1.ι) v e)
  rw [← sectionIdeal_restrict k s hs v U.1.ι, comap_ι_top,
    principalGlobalIdeal_top, ← sectionCombination_restrict] at h
  have h' := congrArg (Ideal.map U.1.topIso.hom.hom) h
  rw [Ideal.map_map, Ideal.map_span, Set.image_singleton] at h'
  have hid : U.1.topIso.hom.hom.comp U.1.topIso.inv.hom = RingHom.id _ :=
    congrArg CommRingCat.Hom.hom U.1.topIso.inv_hom_id
  simpa only [hid, Ideal.map_id] using h'
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 71: OAI.AlgebraicGeometry.Seshadri.Cohomology.RestrictionComparison
section
noncomputable section
section
namespace MaximalSeshadri.ExtSectionComparison
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
universe w w' v v' u u'
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [HasExt.{w} C] [HasExt.{w'} D] {A : C} {B : D} (e : B ⟶ F.obj A)
public def mapFrom (Y : C) (n : ℕ) : Ext.{w} A Y n →+ Ext.{w'} B (F.obj Y) n :=
  ((Ext.mk₀ e).precomp (F.obj Y) (zero_add n)).comp (F.mapExtAddHom A Y n)
lemma mapFrom_apply (Y : C) (n : ℕ) (x : Ext.{w} A Y n) :
    mapFrom F e Y n x = (Ext.mk₀ e).comp (x.mapExactFunctor F) (zero_add n) := rfl
@[simp] lemma mapFrom_mk₀ {Y : C} (f : A ⟶ Y) :
    mapFrom F e Y 0 (Ext.mk₀ f) = Ext.mk₀ (e ≫ F.map f) := by
  simp only [mapFrom_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
lemma mapFrom_comp {Y Z : C} {n m k : ℕ} (x : Ext.{w} A Y n)
    (y : Ext.{w} Y Z m) (h : n+m=k) :
    mapFrom F e Z k (x.comp y h) =
      (mapFrom F e Y n x).comp (y.mapExactFunctor F) h := by
  simp only [mapFrom_apply, Ext.mapExactFunctor_comp]
  exact (Ext.comp_assoc _ _ _ (zero_add _) h (by omega)).symm
theorem mapFrom_bijective [EnoughInjectives C]
    (hhom : ∀ Y : C, Function.Bijective (fun f : A ⟶ Y => e ≫ F.map f))
    (hacyclic : ∀ (I : C) [Injective I] (n : ℕ)
      (x : Ext.{w'} B (F.obj I) (n+1)), x = 0)
    (Y : C) (n : ℕ) : Function.Bijective (mapFrom F e Y n) := by
  induction n generalizing Y with
  | zero =>
    constructor
    · intro x y h
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective y
      rw [mapFrom_mk₀, mapFrom_mk₀] at h
      exact congrArg Ext.mk₀ ((hhom Y).injective ((Ext.mk₀_bijective _ _).injective h))
    · intro x
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
      obtain ⟨g, rfl⟩ := (hhom Y).surjective f
      exact ⟨Ext.mk₀ g, mapFrom_mk₀ F e g⟩
  | succ n ih =>
    let I : InjectivePresentation Y := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    let : Injective S.X₂ := I.injective
    refine AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
      (mapFrom F e S.X₂ n) (mapFrom F e S.X₃ n) (mapFrom F e S.X₁ (n+1))
      ?_ ?_
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' A hS n (n+1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' B (hS.map F) n (n+1) rfl))
      (ih _).surjective (ih _)
      (fun x => Ext.covariant_sequence_exact₁ A hS x (Ext.eq_zero_of_injective _) rfl)
      (fun x => Ext.covariant_sequence_exact₁ B (hS.map F) x (hacyclic S.X₂ n _) rfl)
    · ext x
      symm
      change mapFrom F e _ _ (x.comp (Ext.mk₀ S.g) (add_zero n)) =
        (mapFrom F e _ _ x).comp (Ext.mk₀ (F.map S.g)) (add_zero n)
      rw [mapFrom_comp, Ext.mapExactFunctor_mk₀]
    · ext x
      symm
      change mapFrom F e _ _ (x.comp hS.extClass rfl) =
        (mapFrom F e _ _ x).comp (hS.map F).extClass rfl
      rw [mapFrom_comp, Ext.mapExactFunctor_extClass]; rfl
end
end MaximalSeshadri.ExtSectionComparison
namespace MaximalSeshadri.RestrictionCohomology
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian
open ModuleFlasque FlasqueCohomology
universe u
variable {X : Scheme.{u}} (U : X.Opens)
local instance hasExtScheme (Y : Scheme.{u}) : HasExt.{u+1} Y.Modules := HasExt.standard _
lemma freeOpenEquiv_comp {M N : X.Modules}
    (f : freeOpen X.ringCatSheaf U ⟶ M) (g : M ⟶ N) :
    freeOpenEquiv X.ringCatSheaf N U (f ≫ g) =
      g.val.app (op U) (freeOpenEquiv X.ringCatSheaf M U f) := rfl
public def restrictionSectionsIso (M : X.Modules) : Γ(M.restrict U.ι,⊤) ≅ Γ(M,U) :=
  M.restrictAppIso U.ι ⊤ ≪≫ M.presheaf.mapIso (eqToIso U.ι_image_top.symm).op
public def restrictionHomEquiv (M : X.Modules) :
    (freeOpen X.ringCatSheaf U ⟶ M) ≃
      (SheafOfModules.unit U.toScheme.ringCatSheaf ⟶ M.restrict U.ι) :=
  (freeOpenEquiv X.ringCatSheaf M U).trans
    ((restrictionSectionsIso U M).addCommGroupIsoToAddEquiv.toEquiv.symm.trans
      (globalHomEquiv U.toScheme.ringCatSheaf (M.restrict U.ι)).symm)
lemma restrictionHomEquiv_comp {M N : X.Modules}
    (f : freeOpen X.ringCatSheaf U ⟶ M) (g : M ⟶ N) :
    restrictionHomEquiv U N (f ≫ g) =
      restrictionHomEquiv U M f ≫ (Scheme.Modules.restrictFunctor U.ι).map g := by
  apply (globalHomEquiv U.toScheme.ringCatSheaf (N.restrict U.ι)).injective
  change (globalHomEquiv U.toScheme.ringCatSheaf (N.restrict U.ι))
      ((globalHomEquiv U.toScheme.ringCatSheaf (N.restrict U.ι)).symm
        ((restrictionSectionsIso U N).inv
          (g.val.app (op U) (freeOpenEquiv X.ringCatSheaf M U f)))) =
    (globalHomEquiv U.toScheme.ringCatSheaf (N.restrict U.ι))
      ((globalHomEquiv U.toScheme.ringCatSheaf (M.restrict U.ι)).symm
          ((restrictionSectionsIso U M).inv (freeOpenEquiv X.ringCatSheaf M U f)) ≫
        ((Scheme.Modules.restrictFunctor U.ι).map g : SheafOfModules.Hom _ _))
  erw [Equiv.apply_symm_apply, globalHomEquiv_comp, Equiv.apply_symm_apply]
  change (restrictionSectionsIso U N).inv (g.val.app (op U)
    (freeOpenEquiv X.ringCatSheaf M U f)) =
    ((Scheme.Modules.restrictFunctor U.ι).map g).val.app (op ⊤)
      ((restrictionSectionsIso U M).inv (freeOpenEquiv X.ringCatSheaf M U f))
  exact (CategoryTheory.congr_fun (g.mapPresheaf.naturality
    (eqToHom U.ι_image_top).op) _).symm
public def restrictionGenerator : SheafOfModules.unit U.toScheme.ringCatSheaf ⟶
    (Scheme.Modules.restrictFunctor U.ι).obj (freeOpen X.ringCatSheaf U) :=
  restrictionHomEquiv U _ (𝟙 _)
lemma restrictionGenerator_comp {M : X.Modules}
    (f : freeOpen X.ringCatSheaf U ⟶ M) :
    restrictionGenerator U ≫ (Scheme.Modules.restrictFunctor U.ι).map f =
      restrictionHomEquiv U M f := by
  exact (restrictionHomEquiv_comp U (𝟙 _) f).symm.trans
    (congrArg (restrictionHomEquiv U M) (Category.id_comp f))
theorem restriction_ext_bijective (M : X.Modules) (n : ℕ) :
    Function.Bijective
      (ExtSectionComparison.mapFrom (Scheme.Modules.restrictFunctor U.ι)
        (restrictionGenerator U) M n) := by
  let : EnoughInjectives X.Modules :=
    ModuleGrothendieck.enoughInjectives X.ringCatSheaf
  apply ExtSectionComparison.mapFrom_bijective
  · intro N
    have heq : (fun f : freeOpen X.ringCatSheaf U ⟶ N =>
        restrictionGenerator U ≫ (Scheme.Modules.restrictFunctor U.ι).map f) =
        restrictionHomEquiv U N := funext (restrictionGenerator_comp U)
    change Function.Bijective (fun f : freeOpen X.ringCatSheaf U ⟶ N =>
      restrictionGenerator U ≫ (Scheme.Modules.restrictFunctor U.ι).map f)
    rw [heq]
    exact (restrictionHomEquiv U N).bijective
  · intro I hI n x
    let : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj I) :=
      @ModuleFlasque.injective_isFlasque _ X.ringCatSheaf I hI
    exact flasque_ext_zero U.toScheme.ringCatSheaf n (I.restrict U.ι) x
end
end MaximalSeshadri.RestrictionCohomology
namespace MaximalSeshadri.ModuleMayerVietoris
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Abelian
open ModuleFlasque
universe u w
variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
public def freeOpenFunctor : Opens X ⥤ SheafOfModules.{u} R :=
  yoneda ⋙ PresheafOfModules.free R.obj ⋙ PresheafOfModules.sheafification (𝟙 R.obj)
lemma freeOpen_isPushout (U V : Opens X) :
    ((Opens.mayerVietorisSquare U V).toSquare.map (freeOpenFunctor R)).IsPushout := by
  rw [Square.isPushout_iff_op_map_yoneda_isPullback]
  intro M
  have h := (Opens.mayerVietorisSquare U V).sheafCondition_of_sheaf
    ((sheafCompose (Opens.grothendieckTopology X) (forget AddCommGrpCat)).obj
      ((SheafOfModules.toSheaf R).obj M))
  apply (Square.IsPullback.iff_of_equiv _ _
    (freeOpenEquiv R M (U ⊔ V)) (freeOpenEquiv R M U)
    (freeOpenEquiv R M V) (freeOpenEquiv R M (U ⊓ V))
    ?_ ?_ ?_ ?_).mpr h
  all_goals
    ext f
    exact freeOpenEquiv_naturality R M _ f
public def shortComplex (U V : Opens X) : ShortComplex (SheafOfModules.{u} R) where
  X₁ := freeOpen R (U ⊓ V)
  X₂ := freeOpen R U ⊞ freeOpen R V
  X₃ := freeOpen R (U ⊔ V)
  f := biprod.lift (freeOpenMap R (homOfLE inf_le_left))
    (-(freeOpenMap R (homOfLE inf_le_right)))
  g := biprod.desc (freeOpenMap R (homOfLE le_sup_left))
    (freeOpenMap R (homOfLE le_sup_right))
  zero := ((Opens.mayerVietorisSquare U V).toSquare.map
    (freeOpenFunctor R)).cokernelCofork.condition
public instance shortComplex_mono (U V : Opens X) : Mono (shortComplex R U V).f := by
  have : Mono ((shortComplex R U V).f ≫ biprod.snd) := by
    dsimp [shortComplex]
    simp only [biprod.lift_snd]
    infer_instance
  exact mono_of_mono _ biprod.snd
lemma shortComplex_shortExact (U V : Opens X) : (shortComplex R U V).ShortExact := by
  have h := (freeOpen_isPushout R U V).isColimitCokernelCofork
  have he : (shortComplex R U V).Exact ∧ Epi (shortComplex R U V).g :=
    (shortComplex R U V).exact_and_epi_g_iff_g_is_cokernel.mpr ⟨h⟩
  let := he.2
  exact ⟨he.1⟩
variable [HasExt.{w} (SheafOfModules.{u} R)]
lemma union_ext_zero (U V : Opens X) (M : SheafOfModules.{u} R) (n : ℕ)
    (hU : ∀ x : Ext (freeOpen R U) M (n+1), x = 0)
    (hV : ∀ x : Ext (freeOpen R V) M (n+1), x = 0)
    (hUV : ∀ x : Ext (freeOpen R (U ⊓ V)) M n, x = 0)
    (x : Ext (freeOpen R (U ⊔ V)) M (n+1)) : x = 0 := by
  have hS := shortComplex_shortExact R U V
  have hmid (y : Ext (freeOpen R U ⊞ freeOpen R V) M (n+1)) : y = 0 := by
    apply Ext.biprodAddEquiv.injective
    apply Prod.ext
    · simpa only [map_zero, Ext.biprodAddEquiv_apply_fst, Prod.fst_zero] using
        hU ((Ext.mk₀ biprod.inl).comp y (zero_add _))
    · simpa only [map_zero, Ext.biprodAddEquiv_apply_snd, Prod.snd_zero] using
        hV ((Ext.mk₀ biprod.inr).comp y (zero_add _))
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ hS M x (hmid _) (n₀ := n) (by omega)
  have hz0 : z = 0 := hUV z
  rw [hz0, Ext.comp_zero] at hz
  exact hz.symm
end
end MaximalSeshadri.ModuleMayerVietoris
end
end
end
end
section -- MOD 72: OAI.AlgebraicGeometry.Seshadri.Cohomology.FiniteCover
section
noncomputable section
section
namespace MaximalSeshadri.FiniteCoverCohomology
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Abelian
open ModuleFlasque
universe u
variable {X : Scheme.{u}} [IsNoetherian X]
local instance hasExtScheme (Y : Scheme.{u}) : HasExt.{u+1} Y.Modules := HasExt.standard _
public def freeOpenModule (U : X.Opens) : X.Modules :=
  freeOpen (X := X.carrier) X.ringCatSheaf U
theorem affine_open_ext_zero (U : X.Opens) (hU : IsAffineOpen U)
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)
    (x : Ext.{u+1} (C := X.Modules)
      (freeOpenModule U) M (n+1)) : x = 0 := by
  let : IsAffine U := hU
  let : IsNoetherian U := ⟨⟩
  let f : Ext.{u+1} (C := X.Modules) (freeOpenModule U) M (n+1) →+
      Ext.{u+1} (C := U.toScheme.Modules) (AffineCohomology.structureSheafUnit U)
        (M.restrict U.ι) (n+1) :=
    ExtSectionComparison.mapFrom (Scheme.Modules.restrictFunctor U.ι)
      (RestrictionCohomology.restrictionGenerator U) M (n+1)
  apply (RestrictionCohomology.restriction_ext_bijective U M (n+1)).injective
  change f x = f 0
  rw [map_zero]
  exact AffineSchemeCohomology.affine_ext_zero U (M.restrict U.ι) n (f x)
variable [IsAffineHom (pullback.diagonal (terminal.from X))]
theorem affine_union_ext_zero (n : ℕ) (U : Fin (n+1) → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (M : X.Modules) [M.IsQuasicoherent] (k : ℕ)
    (x : Ext.{u+1} (C := X.Modules)
      (freeOpenModule (⨆ i, U i)) M (n+k+1)) : x = 0 := by
  induction n generalizing k with
  | zero =>
    have hsup : (⨆ i, U i) = U 0 := by
      apply le_antisymm
      · apply iSup_le
        intro i
        have hi : i = 0 := Fin.ext (by omega)
        subst i
        exact le_rfl
      · exact le_iSup U 0
    revert x
    rw [hsup]
    exact affine_open_ext_zero (U 0) (hU 0) M (0+k)
  | succ n ih =>
    have hsup : (⨆ i, U i) = U 0 ⊔ ⨆ i : Fin (n+1), U i.succ :=
      le_antisymm (iSup_le (Fin.cases le_sup_left (fun i =>
        (le_iSup (fun i : Fin (n+1) => U i.succ) i).trans le_sup_right)))
        (sup_le (le_iSup U 0) (iSup_le (fun i => le_iSup U i.succ)))
    have hinf : U 0 ⊓ (⨆ i : Fin (n+1), U i.succ) =
        ⨆ i : Fin (n+1), U 0 ⊓ U i.succ := inf_iSup_eq _ _
    revert x
    rw [hsup, show n+1+k+1 = n+k+1+1 from by omega]
    intro x
    apply ModuleMayerVietoris.union_ext_zero X.ringCatSheaf (U 0)
      (⨆ i : Fin (n+1), U i.succ) M (n+k+1) ?_ ?_ ?_ x
    · intro y
      exact affine_open_ext_zero (U 0) (hU 0) M (n+k+1) y
    · intro y
      exact ih (fun i => U i.succ) (fun i => hU i.succ) (k+1) y
    · rw [hinf]
      intro y
      exact ih (fun i => U 0 ⊓ U i.succ) (fun i => (hU 0).inf (hU i.succ)) k y
end
end MaximalSeshadri.FiniteCoverCohomology
namespace MaximalSeshadri.FreeOpenUnit
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Abelian
open ModuleFlasque FlasqueCohomology
universe u v
public def isoFromHomEquiv {C : Type u} [Category.{v} C] {A B : C}
    (e : ∀ M, (A ⟶ M) ≃ (B ⟶ M))
    (hnat : ∀ {M N} (f : A ⟶ M) (g : M ⟶ N), e N (f ≫ g) = e M f ≫ g) :
    A ≅ B where
  hom := (e B).symm (𝟙 B)
  inv := e A (𝟙 A)
  hom_inv_id := by
    apply (e A).injective
    rw [hnat, Equiv.apply_symm_apply, Category.id_comp]
  inv_hom_id := by
    rw [← hnat, Category.id_comp, Equiv.apply_symm_apply]
variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
public def freeTopIso : freeOpen R ⊤ ≅ SheafOfModules.unit R :=
  isoFromHomEquiv
    (fun M => (freeOpenEquiv R M ⊤).trans (globalHomEquiv R M).symm)
    (by
      intro M N f g
      apply (globalHomEquiv R N).injective
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply, globalHomEquiv_comp]
      rfl)
end
end MaximalSeshadri.FreeOpenUnit
namespace MaximalSeshadri.FiniteCoverCohomology
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Abelian
open ModuleFlasque
universe u
variable {X : Scheme.{u}} [IsNoetherian X]
  [IsAffineHom (pullback.diagonal (terminal.from X))]
local instance hasExtScheme' (Y : Scheme.{u}) : HasExt.{u+1} Y.Modules := HasExt.standard _
theorem cover_ext_zero (n : ℕ) (U : Fin (n+1) → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : (⨆ i, U i) = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] (k : ℕ)
    (x : Ext.{u+1} (C := X.Modules)
      (AffineCohomology.structureSheafUnit X) M (n+k+1)) : x = 0 := by
  let e : freeOpenModule (X := X) ⊤ ≅ AffineCohomology.structureSheafUnit X :=
    FreeOpenUnit.freeTopIso X.ringCatSheaf
  have hz : ∀ z : Ext.{u+1} (C := X.Modules)
      (freeOpenModule ⊤) M (n+k+1), z = 0 := by
    rw [← hcover]
    exact affine_union_ext_zero n U hU M k
  have h := congrArg (fun y => (Ext.mk₀ e.inv).comp y (zero_add (n+k+1)))
    (hz ((Ext.mk₀ e.hom).comp x (zero_add _)))
  simpa only [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp,
    Ext.comp_zero] using h
end
end MaximalSeshadri.FiniteCoverCohomology
end
end
end
end
section -- MOD 73: OAI.AlgebraicGeometry.Seshadri.Geometry.CurveFinite
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
open TopologicalSpace Set
variable {X : Type*} [TopologicalSpace X] [T0Space X] [IrreducibleSpace X]
lemma proper_irreducible_closed_subsingleton
    (hd : topologicalKrullDim X ≤ 1) {Z : Set X} (hZ : IsClosed Z)
    (hi : IsIrreducible Z) (hp : Z ≠ Set.univ) : Z.Subsingleton := by
  let C : IrreducibleCloseds X := ⟨Z, hi, hZ⟩
  let T : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have hmin : IsMin C := by
    rcases Order.krullDim_le_one_iff.mp hd C with hm | hm
    · exact hm
    · have he : C = T := le_antisymm (Set.subset_univ _) (hm (Set.subset_univ _))
      exact (hp (congrArg SetLike.coe he)).elim
  have hg (x : X) (hx : x ∈ Z) : IsGenericPoint x Z := by
    let D : IrreducibleCloseds X :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hle : D ≤ C := closure_minimal (Set.singleton_subset_iff.mpr hx) hZ
    have he : D = C := le_antisymm hle (hmin hle)
    exact congrArg SetLike.coe he
  intro x hx y hy
  exact (hg x hx).eq (hg y hy)
theorem proper_closed_finite_of_dimension_one [NoetherianSpace X]
    (hd : topologicalKrullDim X ≤ 1) {Z : Set X} (hZ : IsClosed Z)
    (hp : Z ≠ Set.univ) : Z.Finite := by
  obtain ⟨F, hF, hFc, hFi, hZF⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  rw [hZF]
  apply hF.sUnion
  intro C hC
  apply Set.Subsingleton.finite
  apply proper_irreducible_closed_subsingleton hd (hFc C hC) (hFi C hC)
  intro hc
  apply hp
  apply Set.eq_univ_of_univ_subset
  rw [hZF]
  exact hc ▸ Set.subset_sUnion_of_mem hC
open AlgebraicGeometry in
theorem integral_curve_proper_closed_finite (C : Scheme)
    [IsIntegral C] [IsNoetherian C] (hd : topologicalKrullDim C = 1)
    {Z : Set C} (hZ : IsClosed Z) (hp : Z ≠ Set.univ) : Z.Finite :=
  proper_closed_finite_of_dimension_one hd.le hZ hp
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 74: OAI.AlgebraicGeometry.Seshadri.Geometry.CurveFiniteMap
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Set
lemma curve_nonclosed_generic {X : Type*} [TopologicalSpace X] [T0Space X]
    [IrreducibleSpace X] (hd : topologicalKrullDim X ≤ 1) (x : X)
    (hx : ¬ IsClosed ({x} : Set X)) : IsGenericPoint x Set.univ := by
  by_contra h
  have hp : closure ({x} : Set X) ≠ Set.univ := h
  have hs := proper_irreducible_closed_subsingleton hd isClosed_closure
    isIrreducible_singleton.closure hp
  have he : closure ({x} : Set X) = {x} := by
    apply Set.Subset.antisymm
    · intro y hy
      exact hs hy (subset_closure (Set.mem_singleton x))
    · exact subset_closure
  exact hx (he ▸ isClosed_closure)
theorem proper_curve_nonconstant_isFinite {X Y : Scheme}
    [IsIntegral X] [IsNoetherian X] (f : X ⟶ Y) [IsProper f]
    (hd : topologicalKrullDim X ≤ 1) (hn : ∃ a b : X, f a ≠ f b) : IsFinite f := by
  let : LocallyQuasiFinite f := .of_finite_preimage_singleton f (by
    intro y
    by_cases hy : IsClosed ({y} : Set Y)
    · apply proper_closed_finite_of_dimension_one hd (hy.preimage f.continuous)
      intro he
      obtain ⟨a,b,hab⟩ := hn
      have ha : a ∈ f ⁻¹' ({y} : Set Y) := he ▸ Set.mem_univ a
      have hb : b ∈ f ⁻¹' ({y} : Set Y) := he ▸ Set.mem_univ b
      exact hab (ha.trans hb.symm)
    · apply Set.Subsingleton.finite
      intro a ha b hb
      apply (curve_nonclosed_generic hd a ?_).eq (curve_nonclosed_generic hd b ?_)
      · intro hc
        have hi := f.isClosedMap _ hc
        rw [Set.image_singleton, ha] at hi
        exact hy hi
      · intro hc
        have hi := f.isClosedMap _ hc
        rw [Set.image_singleton, hb] at hi
        exact hy hi)
  exact .of_isProper_of_locallyQuasiFinite f
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 75: OAI.AlgebraicGeometry.Seshadri.Projective.HyperplaneAvoidance
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ ι : Type} [Field K] [Infinite K] [Fintype σ] [Finite ι]
public def linearEquationLinear : (σ → K) →ₗ[K] MvPolynomial σ K where
  toFun := linearEquation
  map_add' v w := by simp [linearEquation, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp [linearEquation, Algebra.smul_def, Finset.mul_sum, mul_assoc]
omit [Infinite K] in
lemma linearEquation_single_one [DecidableEq σ] (i : σ) :
    linearEquation (Pi.single i (1 : K)) = X i := by
  classical
  simp [linearEquation, Pi.single_apply, apply_ite, ite_mul]
theorem exists_hyperplane_avoiding (x : ι → Proj (PolyGrade K σ)) :
    ∃ v : σ → K, ∀ i, x i ∈ Proj.basicOpen (PolyGrade K σ) (linearEquation v) := by
  classical
  let p (i : ι) : Submodule K (σ → K) :=
    ((x i).asHomogeneousIdeal.toIdeal.restrictScalars K).comap (linearEquationLinear (K := K) (σ := σ))
  have hp (i : ι) : p i ≠ ⊤ := by
    intro h
    have hx : x i ∈ ⨆ j : σ, Proj.basicOpen (PolyGrade K σ) (X j) := by
      rw [projective_coordinate_cover]
      trivial
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hx
    have hj' : Pi.single j (1 : K) ∈ p i := h ▸ Submodule.mem_top
    change linearEquation (Pi.single j (1 : K)) ∈ (x i).asHomogeneousIdeal at hj'
    rw [linearEquation_single_one] at hj'
    exact hj hj'
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  exact ⟨v, hv⟩
theorem exists_section_avoiding {Y : Scheme} {M : Y.Modules}
    (k : K →+* Γ(Y,⊤)) (s : σ → (MaximalSeshadri.Frames.O Y ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (x : ι → Y) :
    ∃ v : σ → K, ∀ i, x i ∈ SectionOpens.isoOpen (sectionCombination k s v) := by
  obtain ⟨v,hv⟩ := exists_hyperplane_avoiding (fun i => sectionsMorphism k s hs (x i))
  refine ⟨v, fun i => ?_⟩
  rw [← sectionsMorphism_hyperplane k s hs]
  exact hv i
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 76: OAI.AlgebraicGeometry.Seshadri.Geometry.CurvePencil
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Projective MaximalSeshadri.Frames
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [Field K] [Infinite K] [Fintype σ] {X : Scheme}
theorem curve_exists_finite_pencil [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) {M : X.Modules}
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (i : σ) (hne : (SectionOpens.isoOpen (s i) : Set X).Nonempty)
    (hproper : SectionOpens.isoOpen (s i) ≠ ⊤) :
    ∃ t : Bool → (O X ⟶ M), ∃ ht : (⨆ b, SectionOpens.isoOpen (t b)) = ⊤,
      t false = s i ∧ IsFinite (sectionsMorphism
        (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) t ht) := by
  classical
  let k := p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  let U := SectionOpens.isoOpen (s i)
  let Z : Set X := (U : Set X)ᶜ
  have hz : Z.Finite := proper_closed_finite_of_dimension_one hd U.isOpen.isClosed_compl (by
    intro he
    obtain ⟨x,hx⟩ := hne
    have : x ∈ Z := he ▸ Set.mem_univ x
    exact this hx)
  let : Finite Z := hz.to_subtype
  obtain ⟨v,hv⟩ := exists_section_avoiding k s hs ((↑) : Z → X)
  let t : Bool → (O X ⟶ M) := fun b => if b then sectionCombination k s v else s i
  have ht : (⨆ b, SectionOpens.isoOpen (t b)) = ⊤ := by
    apply top_unique
    intro x hx
    by_cases h : x ∈ U
    · apply Opens.mem_iSup.mpr
      exact ⟨false, h⟩
    · apply Opens.mem_iSup.mpr
      exact ⟨true, hv ⟨x,h⟩⟩
  let f := sectionsMorphism k t ht
  have hf : IsFinite f := by
    let : IsProper (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom k)) := by
      dsimp only [k]
      rw [toSpec_scalarMap]
      infer_instance
    let : IsProper f := sectionsMorphism_proper k t ht
    apply proper_curve_nonconstant_isFinite f hd
    obtain ⟨a,ha⟩ := hne
    obtain ⟨b,hb⟩ : ∃ b : X, b ∉ U := by
      by_contra h
      apply hproper
      apply top_unique
      intro x hx
      exact Classical.not_not.mp (fun hx => h ⟨x,hx⟩)
    refine ⟨a,b,fun he => ?_⟩
    have hp : f ⁻¹ᵁ Proj.basicOpen (PolyGrade K Bool) (MvPolynomial.X false) = U :=
      sectionsMorphism_preimage k t ht false
    have ha' : a ∈ f ⁻¹ᵁ Proj.basicOpen (PolyGrade K Bool) (MvPolynomial.X false) := by
      rw [hp]
      exact ha
    have hb' : b ∈ U := by
      rw [← hp]
      change f b ∈ Proj.basicOpen (PolyGrade K Bool) (MvPolynomial.X false)
      rw [← he]
      exact ha'
    exact hb hb'
  exact ⟨t,ht,rfl,hf⟩
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 77: OAI.AlgebraicGeometry.Seshadri.Geometry.CurveProjection
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Projective MaximalSeshadri.Frames
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [Field K] [Infinite K] [Fintype σ] {X : Scheme}
omit [Infinite K] in
lemma proper_affine_dimension_zero [IsAffine X]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p] : topologicalKrullDim X ≤ 0 := by
  let : IsFinite p := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance,inferInstance⟩
  let y : Spec (CommRingCat.of K) := ⟨⊥, Ideal.isPrime_bot⟩
  have he : p ⁻¹' ({y} : Set (Spec (CommRingCat.of K))) = Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  have h := p.isDiscrete_preimage_singleton y
  rw [he] at h
  let : DiscreteTopology X := isDiscrete_univ_iff.mp h
  exact topologicalKrullDim_zero_of_discreteTopology X
theorem projective_curve_finite_pencil [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {M : X.Modules}
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism
      (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s hs)] :
    ∃ t : Bool → (O X ⟶ M), ∃ ht : (⨆ b, SectionOpens.isoOpen (t b)) = ⊤,
      IsFinite (sectionsMorphism
        (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) t ht) := by
  let k := p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hx : x ∈ ⨆ i, SectionOpens.isoOpen (s i) := hs ▸ trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  have hne : (SectionOpens.isoOpen (s i) : Set X).Nonempty := ⟨x,hi⟩
  have hproper : SectionOpens.isoOpen (s i) ≠ ⊤ := by
    intro he
    have hA := (Proj.isAffineOpen_basicOpen (PolyGrade K σ) _ (poly_X_mem i)
      (by decide)).preimage (sectionsMorphism k s hs)
    rw [sectionsMorphism_preimage, he] at hA
    let : IsAffine (⊤ : X.Opens).toScheme := hA
    let : IsAffine X := .of_isIso X.topIso.inv
    have hdim := proper_affine_dimension_zero p
    rw [hd] at hdim
    norm_num at hdim
  obtain ⟨t,ht,_,hf⟩ := curve_exists_finite_pencil p hd.le s hs i hne hproper
  exact ⟨t,ht,hf⟩
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 78: OAI.AlgebraicGeometry.Seshadri.Cohomology.CurveCohomology
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Abelian
open MaximalSeshadri.Projective MaximalSeshadri.ModuleFlasque
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}} [IsNoetherian X]
local instance : HasExt.{1} X.Modules := schemeHasExt
lemma two_affine_ext_zero (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hUV : IsAffineOpen (U ⊓ V)) (hcover : U ⊔ V = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)
    (x : cohomology M (n+2)) : x = 0 := by
  let e : FiniteCoverCohomology.freeOpenModule (X := X) ⊤ ≅
      structureSheaf X := FreeOpenUnit.freeTopIso X.ringCatSheaf
  have hz : ∀ z : Ext.{1} (C := X.Modules)
      (FiniteCoverCohomology.freeOpenModule ⊤) M (n+2), z = 0 := by
    rw [← hcover]
    exact ModuleMayerVietoris.union_ext_zero X.ringCatSheaf U V M (n+1)
      (FiniteCoverCohomology.affine_open_ext_zero U hU M (n+1))
      (FiniteCoverCohomology.affine_open_ext_zero V hV M (n+1))
      (FiniteCoverCohomology.affine_open_ext_zero (U ⊓ V) hUV M n)
  have h := congrArg (fun y => (Ext.mk₀ e.inv).comp y (zero_add (n+2)))
    (hz ((Ext.mk₀ e.hom).comp x (zero_add _)))
  simpa only [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_zero] using h
theorem finite_over_line_ext_zero {K : Type} [Field K]
    (f : X ⟶ Proj (PolyGrade K Bool)) [IsFinite f]
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) (x : cohomology M (n+2)) : x = 0 := by
  let U (b : Bool) := f ⁻¹ᵁ Proj.basicOpen (PolyGrade K Bool) (MvPolynomial.X b)
  have hA (b : Bool) : IsAffineOpen (U b) :=
    (Proj.isAffineOpen_basicOpen _ _ (poly_X_mem b) (by decide)).preimage f
  have hUV : IsAffineOpen (U false ⊓ U true) := by
    have h := (Proj.isAffineOpen_basicOpen (PolyGrade K Bool) _
      (SetLike.mul_mem_graded (poly_X_mem false) (poly_X_mem true)) (by decide)).preimage f
    simpa only [Proj.basicOpen_mul, Scheme.Hom.preimage_inf] using h
  have hc : U false ⊔ U true = ⊤ := by
    apply top_unique
    intro z hz
    have hf : f z ∈ ⨆ b : Bool, Proj.basicOpen (PolyGrade K Bool) (MvPolynomial.X b) := by
      rw [projective_coordinate_cover]
      trivial
    obtain ⟨b,hb⟩ := Opens.mem_iSup.mp hf
    cases b with
    | false => exact Or.inl hb
    | true => exact Or.inr hb
  exact two_affine_ext_zero (U false) (U true) (hA false) (hA true) hUV hc M n x
theorem projective_curve_ext_zero {K σ : Type} [Field K] [Infinite K] [Fintype σ]
    [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {N : X.Modules}
    (s : σ → (MaximalSeshadri.Frames.O X ⟶ N))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism
      (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s hs)]
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) (x : cohomology M (n+2)) : x = 0 := by
  obtain ⟨t,ht,hf⟩ := projective_curve_finite_pencil p hd s hs
  let f := sectionsMorphism
    (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) t ht
  let : IsFinite f := hf
  exact finite_over_line_ext_zero f M n x
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 79: OAI.AlgebraicGeometry.Seshadri.Divisors.OpenSectionsLinear
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ModuleFlasque
variable {X : Scheme.{0}}
public def OpenSections (M : X.Modules) (U : X.Opens) := Γ(M,U)
public instance (M : X.Modules) (U : X.Opens) : AddCommGroup (OpenSections M U) :=
  inferInstanceAs (AddCommGroup Γ(M,U))
public instance (M : X.Modules) (U : X.Opens) : Module Γ(X,⊤) (OpenSections M U) :=
  Module.compHom Γ(M,U) (restrictScalar X U)
local instance (M : X.Modules) (U : X.Opens) :
    AddCommGroup ((freeOpen X.ringCatSheaf U : X.Modules) ⟶ M) :=
  Preadditive.homGroup (C := X.Modules) _ _
local instance (M : X.Modules) (U : X.Opens) :
    Module Γ(X,⊤) ((freeOpen X.ringCatSheaf U : X.Modules) ⟶ M) :=
  sheafHomModule X _ _
public def freeOpenLinearEquiv (M : X.Modules) (U : X.Opens) :
    ((freeOpen X.ringCatSheaf U : X.Modules) ⟶ M) ≃ₗ[Γ(X,⊤)] OpenSections M U where
  toEquiv := freeOpenEquiv X.ringCatSheaf M U
  map_add' := by intro f g; rfl
  map_smul' := by intro r f; rfl
public def openRestriction (M : X.Modules) {U V : X.Opens} (h : U ≤ V) :
    OpenSections M V →ₗ[Γ(X,⊤)] OpenSections M U where
  toFun := M.val.map (homOfLE h).op
  map_add' := map_add _
  map_smul' := by
    intro scalar value
    change Γ(M,V) at value
    let : Module Γ(X,V) Γ(M,V) := (M.val.obj (op V)).isModule
    let : Module Γ(X,U) Γ(M,U) := (M.val.obj (op U)).isModule
    change M.presheaf.map (homOfLE h).op (restrictScalar X V scalar • value) =
      restrictScalar X U scalar • M.presheaf.map (homOfLE h).op value
    exact (M.map_smul (homOfLE h) (restrictScalar X V scalar) value).trans
      (congrArg (fun coefficient : Γ(X,U) =>
        coefficient • M.presheaf.map (homOfLE h).op value)
        (restrictScalar_naturality X (homOfLE h) scalar))
lemma freeOpenLinearEquiv_naturality (M : X.Modules) {U V : X.Opens} (h : U ≤ V)
    (f : (freeOpen X.ringCatSheaf V : X.Modules) ⟶ M) :
    freeOpenLinearEquiv M U (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ f) =
      openRestriction M h (freeOpenLinearEquiv M V f) :=
  freeOpenEquiv_naturality X.ringCatSheaf M _ f
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 80: OAI.AlgebraicGeometry.Seshadri.Sheaves.RestrictedSections
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X Y : Scheme.{0}}
lemma restrictScalar_appIso (f : Y ⟶ X) [IsOpenImmersion f] (U : Y.Opens)
    (r : Γ(X,⊤)) :
    (f.appIso U).inv (restrictScalar Y U (f.appTop r)) =
      restrictScalar X (f ''ᵁ U) r := by
  have h := congrArg (fun g : Γ(X,⊤) ⟶ Γ(X,f ''ᵁ U) => g r)
    (Scheme.Hom.appLE_appIso_inv f (U := ⊤) (V := U) (by simp))
  change (f.appIso U).inv ((f.appLE ⊤ U (by simp)) r) = _ at h
  have he : f.appLE ⊤ U (by simp) = f.appTop ≫ Y.presheaf.map U.leTop.op := by
    rfl
  rw [he] at h
  exact h
public def restrictedOpenSections (M : X.Modules) (f : Y ⟶ X) [IsOpenImmersion f]
    (U : Y.Opens) :
    letI := Module.compHom (OpenSections (M.restrict f) U) f.appTop.hom
    OpenSections (M.restrict f) U ≃ₗ[Γ(X,⊤)] OpenSections M (f ''ᵁ U) := by
  letI := Module.compHom (OpenSections (M.restrict f) U) f.appTop.hom
  letI : Module Γ(X,f ''ᵁ U) Γ(M,f ''ᵁ U) := (M.val.obj (op (f ''ᵁ U))).isModule
  refine { toFun := fun x => x
           invFun := fun x => x
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           map_add' := fun _ _ => rfl
           map_smul' := ?_ }
  intro r m
  change @SMul.smul Γ(X,f ''ᵁ U) Γ(M,f ''ᵁ U) _
      ((f.appIso U).inv (restrictScalar Y U (f.appTop r))) m =
    @SMul.smul Γ(X,f ''ᵁ U) Γ(M,f ''ᵁ U) _ (restrictScalar X (f ''ᵁ U) r) m
  rw [restrictScalar_appIso]
lemma restrictedOpenSections_naturality (M : X.Modules) (f : Y ⟶ X) [IsOpenImmersion f]
    {U V : Y.Opens} (h : U ≤ V) (m : OpenSections (M.restrict f) V) :
    restrictedOpenSections M f U (openRestriction (M.restrict f) h m) =
      openRestriction M (f.image_mono h) (restrictedOpenSections M f V m) := rfl
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 81: OAI.AlgebraicGeometry.Seshadri.Divisors.BaseSections
section
noncomputable section
section
namespace MaximalSeshadri.Geometry.BaseSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {K : Type} [CommRing K] {X Y : Scheme.{0}}
public def Sections (_ : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) := OpenSections M U
public instance (k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    AddCommGroup (Sections k M U) := inferInstanceAs (AddCommGroup (OpenSections M U))
public instance globalModule (k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    Module Γ(X,⊤) (Sections k M U) := inferInstanceAs (Module Γ(X,⊤) (OpenSections M U))
public instance baseModule (k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    Module K (Sections k M U) := Module.compHom (OpenSections M U) k
public def res (k : K →+* Γ(X,⊤)) (M : X.Modules) {U V : X.Opens} (h : U ≤ V) :
    Sections k M V →ₗ[K] Sections k M U where
  toFun := openRestriction M h
  map_add' := map_add _
  map_smul' r m := (openRestriction M h).map_smul (k r) m
public def congr (k : K →+* Γ(X,⊤)) (M : X.Modules) {U V : X.Opens} (h : U = V) :
    Sections k M U ≃ₗ[K] Sections k M V := by
  subst V
  exact LinearEquiv.refl K _
lemma congr_res (k : K →+* Γ(X,⊤)) (M : X.Modules) {U V : X.Opens} (h : U = V)
    (m : Sections k M ⊤) : congr k M h (res k M (show U ≤ ⊤ from le_top) m) = res k M (show V ≤ ⊤ from le_top) m := by
  subst V
  rfl
lemma congr_naturality (k : K →+* Γ(X,⊤)) (M : X.Modules)
    {U V U' V' : X.Opens} (eU : U = U') (eV : V = V')
    (h : U ≤ V) (h' : U' ≤ V') (m : Sections k M V) :
    congr k M eU (res k M h m) = res k M h' (congr k M eV m) := by
  subst U' V'
  rfl
public def restrictEquiv (k : K →+* Γ(X,⊤)) (M : X.Modules)
    (f : Y ⟶ X) [IsOpenImmersion f] (U : Y.Opens) :
    Sections (f.appTop.hom.comp k) (M.restrict f) U ≃ₗ[K]
      Sections k M (f ''ᵁ U) where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' r m := (restrictedOpenSections M f U).map_smul (k r) m
lemma restrictEquiv_res (k : K →+* Γ(X,⊤)) (M : X.Modules)
    (f : Y ⟶ X) [IsOpenImmersion f] {U V : Y.Opens} (h : U ≤ V)
    (m : Sections (f.appTop.hom.comp k) (M.restrict f) V) :
    restrictEquiv k M f U (res _ _ h m) =
      res k M (f.image_mono h) (restrictEquiv k M f V m) := rfl
lemma chart_image_top (U : X.Opens) : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by
  rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
lemma chart_image_preimage (U V : X.Opens) : U.ι ''ᵁ U.ι ⁻¹ᵁ V = U ⊓ V := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
public def chartTop (k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    Sections (U.ι.appTop.hom.comp k) (M.restrict U.ι) ⊤ ≃ₗ[K] Sections k M U :=
  (restrictEquiv k M U.ι ⊤).trans (congr k M (chart_image_top U))
public def chartOverlap (k : K →+* Γ(X,⊤)) (M : X.Modules) (U V : X.Opens) :
    Sections (U.ι.appTop.hom.comp k) (M.restrict U.ι) (U.ι ⁻¹ᵁ V) ≃ₗ[K]
      Sections k M (U ⊓ V) :=
  (restrictEquiv k M U.ι (U.ι ⁻¹ᵁ V)).trans
    (congr k M (chart_image_preimage U V))
lemma chartRestriction (k : K →+* Γ(X,⊤)) (M : X.Modules) (U V : X.Opens)
    (m : Sections (U.ι.appTop.hom.comp k) (M.restrict U.ι) ⊤) :
    chartOverlap k M U V (res _ _ le_top m) =
      res k M (show U ⊓ V ≤ U from inf_le_left) (chartTop k M U m) := by
  change congr k M (chart_image_preimage U V)
    (restrictEquiv k M U.ι (U.ι ⁻¹ᵁ V) (res _ _ le_top m)) = _
  rw [restrictEquiv_res]
  exact congr_naturality k M (chart_image_preimage U V) (chart_image_top U)
    _ _ _
end
end MaximalSeshadri.Geometry.BaseSections
end
end
end
end
section -- MOD 82: OAI.AlgebraicGeometry.Seshadri.Sheaves.LineBundleCoherent
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
public def freeUnitIso {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{0}) [HasColimits (SheafOfModules R)] :
    SheafOfModules.free (R := R) PUnit.{1} ≅ SheafOfModules.unit R := by
  change (∐ fun _ : PUnit.{1} => SheafOfModules.unit R) ≅ SheafOfModules.unit R
  refine
    { hom := Sigma.desc (fun _ => 𝟙 _)
      inv := Sigma.ι (fun _ : PUnit.{1} => SheafOfModules.unit R) PUnit.unit
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  ·
    apply Sigma.hom_ext
    intro i
    cases i
    rw [Sigma.ι_desc_assoc]
    change 𝟙 (SheafOfModules.unit R) ≫
      Sigma.ι (fun _ : PUnit.{1} => SheafOfModules.unit R) PUnit.unit =
      Sigma.ι (fun _ : PUnit.{1} => SheafOfModules.unit R) PUnit.unit ≫
        𝟙 (∐ fun _ : PUnit.{1} => SheafOfModules.unit R)
    simp only [Category.id_comp, Category.comp_id]
  · simp
variable {X : Scheme.{0}}
public def overFrame {M : X.Modules} {U : X.Opens}
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme) :
    M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U) :=
  (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso
    ((Scheme.Modules.overFunctorEquiv U).app M ≪≫ e ≪≫
      (Opens.sheafOfModulesEquivOverUnit U X.ringCatSheaf).symm)
variable {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{0}} [HasSheafify J AddCommGrpCat]
  [J.WEqualsLocallyBijective AddCommGrpCat]
public def frameGenerators {M : SheafOfModules R} (e : M ≅ SheafOfModules.unit R) :
    M.GeneratingSections where
  I := PUnit.{1}
  s := M.freeHomEquiv ((freeUnitIso R).hom ≫ e.inv)
  epi := by
    rw [Equiv.symm_apply_apply]
    infer_instance
public instance frameGenerators_finite {M : SheafOfModules R}
    (e : M ≅ SheafOfModules.unit R) : (frameGenerators e).IsFiniteType where
  finite := inferInstanceAs (Finite PUnit.{1})
public instance frameGenerators_isIso {M : SheafOfModules R}
    (e : M ≅ SheafOfModules.unit R) : IsIso (frameGenerators e).π := by
  change IsIso ((M.freeHomEquiv (I := PUnit.{1})).symm
    (M.freeHomEquiv ((freeUnitIso R).hom ≫ e.inv)))
  rw [Equiv.symm_apply_apply]
  infer_instance
public def LineBundle.localGenerators (L : LineBundle X) : L.sheaf.LocalGeneratorsData where
  I := X
  X x := (L.locallyRankOne x).choose
  coversTop := by
    rw [Opens.coversTop_iff, IsOpenCover]
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, (L.locallyRankOne x).choose_spec.1⟩
  generators x := frameGenerators (overFrame (L.locallyRankOne x).choose_spec.2.some)
public instance LineBundle.localGenerators_locallyFree (L : LineBundle X) :
    L.localGenerators.IsLocallyFreeData where
  isIso _x := frameGenerators_isIso _
public instance LineBundle.locallyFree (L : LineBundle X) : L.sheaf.IsLocallyFree :=
  L.localGenerators.isLocallyFree
public instance LineBundle.quasicoherent (L : LineBundle X) : L.sheaf.IsQuasicoherent :=
  L.localGenerators.quasiCoherentData.isQuasicoherent
public instance LineBundle.finitePresentation (L : LineBundle X) : L.sheaf.IsFinitePresentation where
  exists_quasicoherentData := by
    let q := L.localGenerators.quasiCoherentData
    have : q.IsFinitePresentation := by
      constructor
      intro i
      constructor
      · exact frameGenerators_finite _
      · constructor
        exact inferInstanceAs (Finite (ULift Empty))
    exact ⟨q, inferInstance⟩
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 83: OAI.AlgebraicGeometry.Seshadri.Geometry.AffineLineFinite
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
lemma finite_sections_of_frame {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme) : Module.Finite Γ(X,U) Γ(M,U) := by
  let e' : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U) := overFrame e
  let j : Over U := Over.mk (𝟙 U)
  let f : Γ(X,U) →ₗ[Γ(X,U)] Γ(M,U) := (e'.inv.val.app (op j)).hom
  have hf : Function.Surjective f := (ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation (X.ringCatSheaf.over U) (op j)).mapIso e').inv).surjective
  exact Module.Finite.of_surjective f hf
theorem LineBundle.spec_sections_finite {R : CommRingCat.{0}} (L : LineBundle (Spec R)) :
    Module.Finite R ((modulesSpecToSheaf.obj L.sheaf).obj.obj (op ⊤)) := by
  classical
  let D (r : R) : (Spec R).Opens := PrimeSpectrum.basicOpen r
  let t : Set R := {r | Nonempty (L.sheaf.restrict (D r).ι ≅
    structureSheaf (D r).toScheme)}
  have ht : Ideal.span t = ⊤ := by
    rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff']
    apply top_unique
    intro x hx
    obtain ⟨U,hxU,⟨e⟩⟩ := L.locallyRankOne x
    obtain ⟨_,⟨_,⟨r,rfl⟩,rfl⟩,hxr,hrU⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hxU U.isOpen
    exact Opens.mem_iSup.mpr ⟨r, Opens.mem_iSup.mpr
      ⟨⟨MaximalSeshadri.InvertibleLocal.frameOfLE L.sheaf hrU e⟩,hxr⟩⟩
  let M := ((modulesSpecToSheaf.obj L.sheaf).obj.obj (op ⊤))
  let (r : t) : Module R Γ(L.sheaf, PrimeSpectrum.basicOpen r.val) :=
    inferInstanceAs <| Module R
      ((modulesSpecToSheaf.obj L.sheaf).obj.obj (op (PrimeSpectrum.basicOpen r.val)))
  let (r : t) : Module Γ(Spec R, PrimeSpectrum.basicOpen r.val)
      Γ(L.sheaf, PrimeSpectrum.basicOpen r.val) :=
    (L.sheaf.val.obj (op (PrimeSpectrum.basicOpen r.val))).isModule
  let (r : t) : Algebra R Γ(Spec R, PrimeSpectrum.basicOpen r.val) :=
    StructureSheaf.openAlgebra R (op (PrimeSpectrum.basicOpen r.val))
  have (r : t) : IsLocalization.Away r.val Γ(Spec R, PrimeSpectrum.basicOpen r.val) :=
    StructureSheaf.IsLocalization.to_basicOpen R r.val
  have (r : t) : IsScalarTower R Γ(Spec R, PrimeSpectrum.basicOpen r.val)
      Γ(L.sheaf, PrimeSpectrum.basicOpen r.val) :=
    IsScalarTower.of_compHom R Γ(Spec R, PrimeSpectrum.basicOpen r.val)
      Γ(L.sheaf, PrimeSpectrum.basicOpen r.val)
  let f (r : t) : M →ₗ[R] Γ(L.sheaf, PrimeSpectrum.basicOpen r.val) :=
    ((modulesSpecToSheaf.obj L.sheaf).obj.map (homOfLE le_top).op).hom
  have hloc := (isIso_fromTildeΓ_iff_isLocalizing L.sheaf).mp inferInstance
  have (r : t) : IsLocalizedModule.Away r.val (f r) := hloc r.val
  have hfin (r : t) : Module.Finite Γ(Spec R, PrimeSpectrum.basicOpen r.val)
      Γ(L.sheaf, PrimeSpectrum.basicOpen r.val) :=
    finite_sections_of_frame L.sheaf _ r.property.some
  exact Module.Finite.of_localizationSpan' t ht f hfin
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 84: OAI.AlgebraicGeometry.Seshadri.Geometry.AffineBundleFinite
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X Y : Scheme.{0}}
public def LineBundle.restrict (L : LineBundle Y) (f : X ⟶ Y) [IsOpenImmersion f] : LineBundle X where
  sheaf := L.sheaf.restrict f
  locallyRankOne x := by
    obtain ⟨U,hxU,⟨e⟩⟩ := L.locallyRankOne (f x)
    let V := f ⁻¹ᵁ U
    refine ⟨V,hxU,⟨?_⟩⟩
    let e' := (Scheme.Modules.restrictFunctorComp (f ∣_ U) U.ι).app L.sheaf ≪≫
      (Scheme.Modules.restrictFunctor (f ∣_ U)).mapIso e ≪≫
      Scheme.Modules.restrictUnitIso (f ∣_ U)
    have e'' : L.sheaf.restrict (V.ι ≫ f) ≅ structureSheaf V.toScheme := by
      simpa only [V, morphismRestrict_ι, structureSheaf] using e'
    exact ((Scheme.Modules.restrictFunctorComp V.ι f).app L.sheaf).symm ≪≫ e''
theorem LineBundle.affine_sections_finite [IsAffine X] (L : LineBundle X) :
    Module.Finite Γ(X,⊤) Γ(L.sheaf,⊤) := by
  let f := X.isoSpec.inv
  let J := L.restrict f
  let R := Γ(X,⊤)
  let M := (modulesSpecToSheaf.obj J.sheaf).obj.obj (op ⊤)
  let : Module.Finite R M := J.spec_sections_finite
  let σ : R →+* Γ(X,f ''ᵁ ⊤) := (f.appIso ⊤).inv.hom.comp (Scheme.ΓSpecIso R).inv.hom
  let φ : M →ₛₗ[σ] Γ(L.sheaf,f ''ᵁ ⊤) := {
    toFun := (L.sheaf.restrictAppIso f ⊤).hom
    map_add' := map_add _
    map_smul' := by intro r m; rfl }
  have hφ : Function.Surjective φ :=
    (ConcreteCategory.bijective_of_isIso (L.sheaf.restrictAppIso f ⊤).hom).surjective
  have hf : f ''ᵁ (⊤ : (Spec R).Opens) = ⊤ := by
    ext x
    change (∃ y : Spec R, y ∈ (⊤ : (Spec R).Opens) ∧ f y = x) ↔ True
    simp only [Opens.mem_top, true_and, iff_true]
    exact (ConcreteCategory.bijective_of_isIso f.base).surjective x
  have h := Module.Finite.of_surjective φ hφ
  rw [hf] at h
  exact h
theorem LineBundle.affine_open_sections_finite (L : LineBundle X) (U : X.Opens)
    (hU : IsAffineOpen U) : Module.Finite Γ(X,U) Γ(L.sheaf,U) := by
  let : IsAffine U.toScheme := hU
  let J := L.restrict U.ι
  let : Module.Finite Γ(U.toScheme,⊤) Γ(J.sheaf,⊤) := J.affine_sections_finite
  let σ := (U.ι.appIso ⊤).inv.hom
  let φ : Γ(J.sheaf,⊤) →ₛₗ[σ] Γ(L.sheaf,U.ι ''ᵁ ⊤) := {
    toFun := (L.sheaf.restrictAppIso U.ι ⊤).hom
    map_add' := map_add _
    map_smul' := by intro r m; rfl }
  have hφ : Function.Surjective φ :=
    (ConcreteCategory.bijective_of_isIso (L.sheaf.restrictAppIso U.ι ⊤).hom).surjective
  have h := Module.Finite.of_surjective φ hφ
  rwa [U.ι_image_top] at h
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 85: OAI.AlgebraicGeometry.Seshadri.Sheaves.AffineLocalizing
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X Y : Scheme.{0}}
theorem quasicoherent_pushforward_iso (e : X ≅ Y) (M : X.Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pushforward e.hom).obj M).IsQuasicoherent := by
  let N := (Scheme.Modules.pushforward e.hom).obj M
  let q : (Scheme.Modules.pushforward e.inv).obj N ≅ M :=
    (Scheme.Modules.pushforwardComp e.hom e.inv).app M ≪≫
      (Scheme.Modules.pushforwardCongr e.hom_inv_id).app M ≪≫
      (Scheme.Modules.pushforwardId X).app M
  let j : N ≅ M.restrict e.inv :=
    ((Scheme.Modules.restrictFunctorAdjCounitIso e.inv).app N).symm ≪≫
      (Scheme.Modules.restrictFunctor e.inv).mapIso q
  exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso j.symm inferInstance
public abbrev affineToSpecModule [IsAffine X] (M : X.Modules) :=
  (Scheme.Modules.pushforward X.toSpecΓ).obj M
public instance affineToSpecModule_quasicoherent [IsAffine X] (M : X.Modules)
    [M.IsQuasicoherent] : (affineToSpecModule M).IsQuasicoherent :=
  quasicoherent_pushforward_iso X.isoSpec M
theorem affine_sections_localize [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (r : Γ(X,⊤)) :
    IsLocalizedModule.Away r
      (((modulesSpecToSheaf.obj (affineToSpecModule M)).obj.map
        (PrimeSpectrum.basicOpen r).leTop.op).hom) :=
  ((isIso_fromTildeΓ_iff_isLocalizing (affineToSpecModule M)).mp inferInstance) r
public def affineSpecSections [IsAffine X] (M : X.Modules)
    (U : (Spec Γ(X,⊤)).Opens) :
    ((modulesSpecToSheaf.obj (affineToSpecModule M)).obj.obj (op U)) ≃ₗ[Γ(X,⊤)]
      OpenSections M (X.toSpecΓ ⁻¹ᵁ U) where
  toFun := fun x => x
  invFun := fun x => x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r m := by
    let : Module Γ(X,X.toSpecΓ ⁻¹ᵁ U) Γ(M,X.toSpecΓ ⁻¹ᵁ U) :=
      (M.val.obj (op (X.toSpecΓ ⁻¹ᵁ U))).isModule
    change @SMul.smul Γ(X,X.toSpecΓ ⁻¹ᵁ U) Γ(M,X.toSpecΓ ⁻¹ᵁ U) _
      ((X.toSpecΓ.app U).hom
        ((Spec Γ(X,⊤)).presheaf.map U.leTop.op ((Scheme.ΓSpecIso Γ(X,⊤)).inv r))) m =
      @SMul.smul Γ(X,X.toSpecΓ ⁻¹ᵁ U) Γ(M,X.toSpecΓ ⁻¹ᵁ U) _
        (restrictScalar X (X.toSpecΓ ⁻¹ᵁ U) r) m
    congr 1
    have h := congrArg (fun f : Γ(Spec Γ(X,⊤),⊤) ⟶ Γ(X,X.toSpecΓ ⁻¹ᵁ U) =>
      f ((Scheme.ΓSpecIso Γ(X,⊤)).inv r)) (X.toSpecΓ.naturality U.leTop.op)
    simp only [CommRingCat.comp_apply, Scheme.toSpecΓ_appTop] at h
    change _ = restrictScalar X (X.toSpecΓ ⁻¹ᵁ U)
      ((Scheme.ΓSpecIso Γ(X,⊤)).hom ((Scheme.ΓSpecIso Γ(X,⊤)).inv r)) at h
    rw [(Scheme.ΓSpecIso Γ(X,⊤)).inv_hom_id_apply r] at h
    exact h
public def openSectionsCongr (M : X.Modules) {U V : X.Opens} (h : U = V) :
    OpenSections M U ≃ₗ[Γ(X,⊤)] OpenSections M V := by
  subst V
  exact LinearEquiv.refl _ _
lemma openSectionsCongr_restriction (M : X.Modules) {U V : X.Opens} (h : U = V)
    (m : OpenSections M ⊤) :
    openSectionsCongr M h (openRestriction M (show U ≤ ⊤ from le_top) m) = openRestriction M (show V ≤ ⊤ from le_top) m := by
  subst V
  rfl
theorem affine_openRestriction_localize [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (r : Γ(X,⊤)) :
    IsLocalizedModule.Away r (openRestriction M (X.basicOpen_le r)) := by
  let F := modulesSpecToSheaf.obj (affineToSpecModule M)
  let f := (F.obj.map (PrimeSpectrum.basicOpen r).leTop.op).hom
  let e0 : (F.obj.obj (op ⊤)) ≃ₗ[Γ(X,⊤)] OpenSections M ⊤ := affineSpecSections M ⊤
  let e1 := (affineSpecSections M (PrimeSpectrum.basicOpen r)).trans
    (openSectionsCongr M (Scheme.toSpecΓ_preimage_basicOpen X r))
  have hf : IsLocalizedModule.Away r f := affine_sections_localize M r
  have hq : IsLocalizedModule.Away r (e1.toLinearMap ∘ₗ f ∘ₗ e0.symm.toLinearMap) := by
    have := hf
    have := IsLocalizedModule.of_linearEquiv (.powers r) f e1
    exact IsLocalizedModule.of_linearEquiv_right (.powers r) (e1.toLinearMap ∘ₗ f) e0.symm
  have he : e1.toLinearMap ∘ₗ f ∘ₗ e0.symm.toLinearMap =
      openRestriction M (X.basicOpen_le r) := by
    ext m
    exact openSectionsCongr_restriction M (Scheme.toSpecΓ_preimage_basicOpen X r) m
  rwa [he] at hq
theorem affine_basicOpen_denominators [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (r : Γ(X,⊤)) (x : OpenSections M (X.basicOpen r)) :
    ∃ n : ℕ, ∃ y : OpenSections M ⊤,
      openRestriction M (X.basicOpen_le r) y = r^n • x := by
  let f := openRestriction M (X.basicOpen_le r)
  have : IsLocalizedModule.Away r f := affine_openRestriction_localize M r
  obtain ⟨n,y,hy⟩ := (inferInstance : IsLocalizedModule.Away r f).surj _ _ x
  exact ⟨n,y,hy.symm⟩
public def openTopSections (M : X.Modules) :
    letI : Module Γ(X,⊤) Γ(M,⊤) := (M.val.obj (op ⊤)).isModule
    OpenSections M ⊤ ≃ₗ[Γ(X,⊤)] Γ(M,⊤) := by
  letI : Module Γ(X,⊤) Γ(M,⊤) := (M.val.obj (op ⊤)).isModule
  refine { toFun := fun x => x
           invFun := fun x => x
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           map_add' := fun _ _ => rfl
           map_smul' := ?_ }
  intro r m
  change @SMul.smul Γ(X,⊤) Γ(M,⊤) _ (restrictScalar X ⊤ r) m =
    @SMul.smul Γ(X,⊤) Γ(M,⊤) _ r m
  congr 1
  change (X.presheaf.map (𝟙 (op ⊤))) r = r
  rw [X.presheaf.map_id]
  rfl
theorem LineBundle.affine_openSections_finite [IsAffine X] (L : LineBundle X) :
    Module.Finite Γ(X,⊤) (OpenSections L.sheaf ⊤) := by
  let : Module Γ(X,⊤) Γ(L.sheaf,⊤) := (L.sheaf.val.obj (op ⊤)).isModule
  have := L.affine_sections_finite
  exact Module.Finite.of_surjective (openTopSections L.sheaf).symm.toLinearMap
    (openTopSections L.sheaf).symm.surjective
theorem affine_sections_denominators [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (r : Γ(X,⊤))
    (x : (modulesSpecToSheaf.obj (affineToSpecModule M)).obj.obj
      (op (PrimeSpectrum.basicOpen r))) :
    ∃ n : ℕ, ∃ y : (modulesSpecToSheaf.obj (affineToSpecModule M)).obj.obj (op ⊤),
      ((modulesSpecToSheaf.obj (affineToSpecModule M)).obj.map
        (PrimeSpectrum.basicOpen r).leTop.op) y = r^n • x := by
  let f := ((modulesSpecToSheaf.obj (affineToSpecModule M)).obj.map
    (PrimeSpectrum.basicOpen r).leTop.op).hom
  have : IsLocalizedModule.Away r f := affine_sections_localize M r
  obtain ⟨n,y,hy⟩ := (inferInstance : IsLocalizedModule.Away r f).surj _ _ x
  exact ⟨n,y,hy.symm⟩
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 86: OAI.AlgebraicGeometry.Seshadri.Sheaves.RestrictionLocalization
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X Y Z : Scheme.{0}}
public def moduleIsoSections {M N : X.Modules} (e : M ≅ N) (U : X.Opens) :
    OpenSections M U ≃ₗ[Γ(X,⊤)] OpenSections N U where
  toFun := e.hom.val.app (op U)
  invFun := e.inv.val.app (op U)
  left_inv m := by
    have h := congrArg (fun f : M ⟶ M => f.val.app (op U) m) e.hom_inv_id
    exact h
  right_inv m := by
    have h := congrArg (fun f : N ⟶ N => f.val.app (op U) m) e.inv_hom_id
    exact h
  map_add' := map_add _
  map_smul' r m := (e.hom.val.app (op U)).hom.map_smul (restrictScalar X U r) m
public def openImmersionTop (M : X.Modules) (f : Y ⟶ X) [IsOpenImmersion f] :
    letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
    OpenSections M ⊤ →ₗ[Γ(X,⊤)] OpenSections (M.restrict f) ⊤ := by
  letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  exact (restrictedOpenSections M f ⊤).symm.toLinearMap ∘ₗ
    openRestriction M (show f ''ᵁ ⊤ ≤ ⊤ from le_top)
theorem openImmersionTop_localize [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (f : Y ⟶ X) [IsOpenImmersion f] (t : Γ(X,⊤))
    (hf : f.opensRange = X.basicOpen t) :
    letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
    IsLocalizedModule.Away t (openImmersionTop M f) := by
  let := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  have he : X.basicOpen t = f ''ᵁ (⊤ : Y.Opens) :=
    hf.symm.trans (Scheme.Hom.image_top_eq_opensRange f).symm
  let e := (openSectionsCongr M he).trans (restrictedOpenSections M f ⊤).symm
  let g := openRestriction M (X.basicOpen_le t)
  have : IsLocalizedModule.Away t g := affine_openRestriction_localize M t
  have h := IsLocalizedModule.of_linearEquiv (.powers t) g e
  have hp : e.toLinearMap ∘ₗ g = openImmersionTop M f := by
    ext m
    change (restrictedOpenSections M f ⊤).symm
      (openSectionsCongr M he (openRestriction M (X.basicOpen_le t) m)) = _
    rw [openSectionsCongr_restriction]
    rfl
  rwa [hp] at h
theorem openImmersionTop_denominators [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (f : Y ⟶ X) [IsOpenImmersion f] (t : Γ(X,⊤))
    (hf : f.opensRange = X.basicOpen t) (x : OpenSections (M.restrict f) ⊤) :
    ∃ n : ℕ, ∃ y : OpenSections M ⊤,
       openImmersionTop M f y = (f.appTop (t^n)) • x := by
  let := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  have : IsLocalizedModule.Away t (openImmersionTop M f) :=
    openImmersionTop_localize M f t hf
  obtain ⟨exponent, globalSection, denominator_eq⟩ :=
    IsLocalizedModule.Away.surj (openImmersionTop M f) t x
  exact ⟨exponent, globalSection, denominator_eq.symm⟩
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 87: OAI.AlgebraicGeometry.Seshadri.Sheaves.ChartModuleMap
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X Y : Scheme.{0}}
public def chartModuleEquiv (M : X.Modules) (f : Y ⟶ X) [IsOpenImmersion f]
    {N : Y.Modules} (e : M.restrict f ≅ N) :
    letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
    letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
    OpenSections (M.restrict f) ⊤ ≃ₗ[Γ(X,⊤)] OpenSections N ⊤ := by
  letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
  let E := moduleIsoSections e ⊤
  exact { E.toEquiv with
    map_add' := E.map_add
    map_smul' := fun r m => E.map_smul (f.appTop r) m }
public def chartModuleMap (M : X.Modules) (f : Y ⟶ X) [IsOpenImmersion f]
    {N : Y.Modules} (e : M.restrict f ≅ N) :
    letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
    OpenSections M ⊤ →ₗ[Γ(X,⊤)] OpenSections N ⊤ := by
  letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
  letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  exact (chartModuleEquiv M f e).toLinearMap ∘ₗ openImmersionTop M f
theorem chartModuleMap_localize [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (f : Y ⟶ X) [IsOpenImmersion f] {N : Y.Modules} (e : M.restrict f ≅ N)
    (t : Γ(X,⊤)) (ht : f.opensRange = X.basicOpen t) :
    letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
    IsLocalizedModule.Away t (chartModuleMap M f e) := by
  let := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  let := Module.compHom (OpenSections N ⊤) f.appTop.hom
  let : IsLocalizedModule.Away t (openImmersionTop M f) :=
    openImmersionTop_localize M f t ht
  exact IsLocalizedModule.of_linearEquiv (.powers t) (openImmersionTop M f)
    (chartModuleEquiv M f e)
namespace BaseSections
variable {K : Type} [CommRing K]
public def chartMap (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (M : X.Modules) {N : Y.Modules} (e : M.restrict f ≅ N) :
    Sections kX M ⊤ →ₗ[K] Sections kY N ⊤ := by
  letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
  refine { toFun := chartModuleMap M f e
           map_add' := (chartModuleMap M f e).map_add
           map_smul' := ?_ }
  intro r m
  have h := (chartModuleMap M f e).map_smul (kX r) m
  change _ = (f.appTop (kX r)) • (chartModuleMap M f e m) at h
  exact h.trans (congrArg (fun c : Γ(Y,⊤) => c • chartModuleMap M f e m)
    (RingHom.congr_fun hk r))
lemma chartMap_smul (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (M : X.Modules) {N : Y.Modules} (e : M.restrict f ≅ N)
    (r : Γ(X,⊤)) (m : Sections kX M ⊤) :
    chartMap kX kY f hk M e (r • m) = f.appTop r • chartMap kX kY f hk M e m := by
  let := Module.compHom (OpenSections N ⊤) f.appTop.hom
  exact (chartModuleMap M f e).map_smul r m
end BaseSections
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 88: OAI.AlgebraicGeometry.Seshadri.Geometry.ChartCoherence
section
noncomputable section
section
namespace MaximalSeshadri.Geometry.BaseSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {K : Type} [CommRing K] {X : Scheme.{0}}
lemma congr_apply (k : K →+* Γ(X,⊤)) (M : X.Modules) {U V : X.Opens}
    (h : U = V) (m : Sections k M U) :
    congr k M h m = M.presheaf.map (eqToHom h.symm).op m := by
  subst V
  change m = M.presheaf.map (𝟙 (op U)) m
  exact congrArg (fun f : M.presheaf.obj (op U) ⟶ M.presheaf.obj (op U) => f m)
    (M.presheaf.map_id (op U)).symm
public def nestedRestriction (M : X.Modules) {U W : X.Opens} (h : W ≤ U) :
    (M.restrict U.ι).restrict (X.homOfLE h) ≅ M.restrict W.ι :=
  ((Scheme.Modules.restrictFunctorComp (X.homOfLE h) U.ι).app M).symm ≪≫
    (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι h)).app M
lemma nestedBase (k : K →+* Γ(X,⊤)) {U W : X.Opens} (h : W ≤ U) :
    (X.homOfLE h).appTop.hom.comp (U.ι.appTop.hom.comp k) = W.ι.appTop.hom.comp k := by
  rw [← RingHom.comp_assoc, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
    Scheme.homOfLE_ι]
lemma chartTop_nested (k : K →+* Γ(X,⊤)) (M : X.Modules)
    {U W : X.Opens} (h : W ≤ U)
    (m : Sections (U.ι.appTop.hom.comp k) (M.restrict U.ι) ⊤) :
    chartTop k M W (chartMap (U.ι.appTop.hom.comp k) (W.ι.appTop.hom.comp k)
      (X.homOfLE h) (nestedBase k h) (M.restrict U.ι) (nestedRestriction M h) m) =
        res k M h (chartTop k M U m) := by
  simp only [chartTop, LinearEquiv.trans_apply, restrictEquiv, congr_apply,
    chartMap, chartModuleMap, LinearMap.coe_comp,
    chartModuleEquiv, moduleIsoSections, openImmersionTop, restrictedOpenSections,
    nestedRestriction, Iso.trans_hom, Iso.symm_hom, Iso.app_hom]
  change (M.presheaf.map _ ≫ M.presheaf.map _ ≫ M.presheaf.map _ ≫
    M.presheaf.map _) m = (M.presheaf.map _ ≫ M.presheaf.map _) m
  simp only [← M.presheaf.map_comp]
  apply congrArg (fun morphism :
    M.presheaf.obj (op (U.ι ''ᵁ (⊤ : U.toScheme.Opens))) ⟶ M.presheaf.obj (op W) =>
      morphism m)
  exact (M.presheaf.map_comp _ _).symm.trans
    ((congrArg M.presheaf.map (Subsingleton.elim _ _)).trans
      (M.presheaf.map_comp _ _))
lemma chartMap_range_coherent (k : K →+* Γ(X,⊤)) (M : X.Modules)
    {U W : X.Opens} (h : W ≤ U) :
    (chartMap (U.ι.appTop.hom.comp k) (W.ι.appTop.hom.comp k) (X.homOfLE h)
      (nestedBase k h) (M.restrict U.ι) (nestedRestriction M h)).range.map
        (chartTop k M W).toLinearMap = (res k M h).range := by
  ext x
  constructor
  · rintro ⟨y,⟨z,rfl⟩,rfl⟩
    exact ⟨chartTop k M U z, (chartTop_nested k M h z).symm⟩
  · rintro ⟨z,rfl⟩
    refine ⟨_, ⟨(chartTop k M U).symm z,rfl⟩, ?_⟩
    exact (chartTop_nested k M h _).trans
      (congrArg (res k M h) ((chartTop k M U).apply_symm_apply z))
end
end MaximalSeshadri.Geometry.BaseSections
end
end
end
end
section -- MOD 89: OAI.AlgebraicGeometry.Seshadri.Geometry.PencilCharts
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial HomogeneousLocalization
open MaximalSeshadri.Frames
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [CommRing K]
lemma affine_evaluation_finite {R : Type} [CommRing R] {Y : Scheme}
    (f : R →+* Γ(Y,⊤)) [IsFinite (Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f))] :
    f.Finite := by
  let g := Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f)
  have hEq : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop = CommRingCat.ofHom f := by
    simp only [g, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
      ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  have h := g.finite_appTop.comp (RingHom.Finite.of_surjective
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).surjective)
  change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom.Finite at h
  simpa only [hEq, CommRingCat.hom_ofHom] using h
lemma normalized_evalAway_polyToChart {R : Type} [CommRing R]
    (k : K →+* R) (a : σ → R) (i : σ) (hi : a i = 1) :
    (evalAway (𝒜 := homogeneousSubmodule σ K) (eval₂Hom k a) (MvPolynomial.X i)
      (by simpa only [eval₂Hom_X',hi] using (isUnit_one : IsUnit (1 : R)))).comp
      (polyToChart i) = eval₂Hom k (fun j : ChartVariables i => a j) := by
  let F := evalAway (𝒜 := homogeneousSubmodule σ K) (eval₂Hom k a) (MvPolynomial.X i)
    (by simpa only [eval₂Hom_X',hi] using (isUnit_one : IsUnit (1 : R)))
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, polyToChart, eval₂Hom_C]
    change F (chartConstants i r) = k r
    exact RingHom.congr_fun (evalAway_constants k a i hi) r
  · intro j
    simp only [RingHom.comp_apply, polyToChart, eval₂Hom_X']
    change F (chartCoordinate i j.val) = a j.val
    have H := evalAway_mk_clear (𝒜 := homogeneousSubmodule σ K) (eval₂Hom k a) (isHomogeneous_X K i)
      (show IsUnit ((eval₂Hom k a) (MvPolynomial.X i)) by simpa only [eval₂Hom_X',hi] using
        (isUnit_one : IsUnit (1 : R))) 1 (X j.val) (by simpa using isHomogeneous_X K j.val)
    simpa only [chartCoordinate, eval₂Hom_X',hi,one_pow,mul_one] using H
theorem finite_sectionsMorphism_chart {X : Scheme} {M : X.Modules}
    (k : K →+* Γ(X,⊤)) (s : σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (i : σ) :
    IsAffine (SectionOpens.isoOpen (s i)).toScheme ∧
    (eval₂Hom ((SectionOpens.isoOpen (s i)).ι.appTop.hom.comp k)
      (fun j : ChartVariables i => coefficient (sectionFrame (s i))
        (restrictSection (SectionOpens.isoOpen (s i)).ι (s j)))).Finite := by
  let V := projectiveCoordinateCover (K := K) (σ := σ)
  let U := SectionOpens.isoOpen (s i)
  let k' := U.ι.appTop.hom.comp k
  let a : σ → Γ(U.toScheme,⊤) := fun j => coefficient (sectionFrame (s i))
    (restrictSection U.ι (s j))
  have hi : a i = 1 := sectionFrame_normalized (s i)
  let f := evalAway (𝒜 := homogeneousSubmodule σ K) (eval₂Hom k' a) (MvPolynomial.X i)
    (by simpa only [eval₂Hom_X',hi] using (isUnit_one : IsUnit (1 : Γ(U.toScheme,⊤))))
  let g := U.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f)
  let chart := Proj.awayι (homogeneousSubmodule σ K) (MvPolynomial.X i)
    (isHomogeneous_X K i) (show 0 < 1 by decide)
  have : IsOpenImmersion chart := V.map_prop i
  have H : IsPullback g U.ι chart (sectionsMorphism k s hs) := by
    apply IsOpenImmersion.isPullback
    · exact (sectionsMorphism_local k s hs i).trans (Category.assoc _ _ _).symm
    · have hrange : chart.opensRange =
          Proj.basicOpen (homogeneousSubmodule σ K) (MvPolynomial.X i) :=
        Proj.opensRange_awayι _ _ (isHomogeneous_X K i) (show 0 < 1 by decide)
      rw [hrange, sectionsMorphism_preimage, Scheme.Opens.opensRange_ι]
  have hg : IsFinite g := MorphismProperty.of_isPullback H.flip inferInstance
  refine ⟨isAffine_of_isAffineHom g, ?_⟩
  have hf := (@affine_evaluation_finite _ _ U.toScheme f hg).comp (RingHom.Finite.of_surjective
    (polyToChart (R := K) i) (polynomialChartEquiv (R := K) i).symm.surjective)
  rwa [normalized_evalAway_polyToChart k' a i hi] at hf
public instance boolChartUnique (i : Bool) : Unique (ChartVariables i) where
  default := ⟨!i, by cases i <;> decide⟩
  uniq j := by rcases j with ⟨j,hj⟩; cases i <;> cases j <;> simp_all
theorem finite_pencil_chart {X : Scheme} {M : X.Modules}
    (k : K →+* Γ(X,⊤)) (s : Bool → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (i : Bool) :
    IsAffine (SectionOpens.isoOpen (s i)).toScheme ∧
    (Polynomial.eval₂RingHom ((SectionOpens.isoOpen (s i)).ι.appTop.hom.comp k)
      (coefficient (sectionFrame (s i))
        (restrictSection (SectionOpens.isoOpen (s i)).ι (s (!i))))).Finite := by
  obtain ⟨hA,hf⟩ := finite_sectionsMorphism_chart k s hs i
  refine ⟨hA, ?_⟩
  have h := hf.comp (RingHom.Finite.of_surjective
    (MvPolynomial.uniqueAlgEquiv K (ChartVariables i)).symm.toRingHom
    (MvPolynomial.uniqueAlgEquiv K (ChartVariables i)).symm.surjective)
  have he : (eval₂Hom ((SectionOpens.isoOpen (s i)).ι.appTop.hom.comp k)
      (fun j : ChartVariables i => coefficient (sectionFrame (s i))
        (restrictSection (SectionOpens.isoOpen (s i)).ι (s j)))).comp
      (MvPolynomial.uniqueAlgEquiv K (ChartVariables i)).symm.toRingHom =
      Polynomial.eval₂RingHom ((SectionOpens.isoOpen (s i)).ι.appTop.hom.comp k)
      (coefficient (sectionFrame (s i))
        (restrictSection (SectionOpens.isoOpen (s i)).ι (s (!i)))) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [MvPolynomial.uniqueAlgEquiv]
    · have hd : (default : ChartVariables i).val = !i :=
        congrArg Subtype.val (Subsingleton.elim (default : ChartVariables i)
          ⟨!i, by cases i <;> decide⟩)
      simpa [MvPolynomial.uniqueAlgEquiv] using congrArg
        (fun j => coefficient (sectionFrame (s i))
          (restrictSection (SectionOpens.isoOpen (s i)).ι (s j))) hd
  rwa [he] at h
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 90: OAI.AlgebraicGeometry.Seshadri.Geometry.PencilOverlap
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames
variable {X : Scheme.{0}} {M : X.Modules}
lemma pencil_overlap_basic (s : Bool → (O X ⟶ M)) (i : Bool) :
    (SectionOpens.isoOpen (s i)).ι ⁻¹ᵁ SectionOpens.isoOpen (s (!i)) =
      (SectionOpens.isoOpen (s i)).toScheme.basicOpen
        (coefficient (sectionFrame (s i))
          (restrictSection (SectionOpens.isoOpen (s i)).ι (s (!i)))) :=
  preimage_isoOpen _ _ _
lemma pencil_overlap_reciprocal (s : Bool → (O X ⟶ M)) :
    let U := SectionOpens.isoOpen (s false)
    let V := SectionOpens.isoOpen (s true)
    let a := X.homOfLE (show U ⊓ V ≤ U from inf_le_left)
    let b := X.homOfLE (show U ⊓ V ≤ V from inf_le_right)
    a.appTop (coefficient (sectionFrame (s false)) (restrictSection U.ι (s true))) *
      b.appTop (coefficient (sectionFrame (s true)) (restrictSection V.ι (s false))) = 1 := by
  intro U V a b
  obtain ⟨c,hc⟩ := overlap_coefficients U.ι V.ι a b
    (by simp only [a,b, Scheme.homOfLE_ι])
    (sectionFrame (s false)) (sectionFrame (s true))
  have h0 := hc (s false)
  have h1 := hc (s true)
  have hv : b.appTop (coefficient (sectionFrame (s true))
      (restrictSection V.ι (s false))) = c := by
    simpa only [U, sectionFrame_normalized, map_one, mul_one] using h0
  rw [hv, mul_comm]
  simpa only [V, sectionFrame_normalized, map_one] using h1.symm
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 91: OAI.AlgebraicGeometry.Seshadri.Cohomology.LaurentLattices
section
noncomputable section
section
namespace MaximalSeshadri.LaurentLattices
noncomputable section
open LaurentPolynomial Polynomial Module
open scoped LaurentPolynomial
variable {K : Type*} [Field K]
public instance : IsPrincipalIdealRing K[T;T⁻¹] where
  principal I := by
    obtain ⟨a,ha⟩ := (IsPrincipalIdealRing.principal (I.under K[X])).principal
    refine ⟨⟨algebraMap K[X] K[T;T⁻¹] a, ?_⟩⟩
    rw [← IsLocalization.map_under (Submonoid.powers (Polynomial.X : K[X]))
      K[T;T⁻¹] I, ha, Ideal.map_span, Set.image_singleton]
public def boundedBelow {ι M : Type*} [AddCommGroup M] [Module K[T;T⁻¹] M]
    [Module K M] [IsScalarTower K K[T;T⁻¹] M]
    (b : Basis ι K[T;T⁻¹] M) (l : ℤ) : Submodule K M :=
  ⨅ i, (AddMonoidAlgebra.supported K K (Set.Ici l)).comap
    (((Finsupp.lapply i).comp b.repr.toLinearMap).restrictScalars K)
public def boundedAbove {ι M : Type*} [AddCommGroup M] [Module K[T;T⁻¹] M]
    [Module K M] [IsScalarTower K K[T;T⁻¹] M]
    (b : Basis ι K[T;T⁻¹] M) (u : ℤ) : Submodule K M :=
  ⨅ i, (AddMonoidAlgebra.supported K K (Set.Iic u)).comap
    (((Finsupp.lapply i).comp b.repr.toLinearMap).restrictScalars K)
variable {ι M : Type*} [AddCommGroup M] [Module K[T;T⁻¹] M]
  [Module K M] [IsScalarTower K K[T;T⁻¹] M]
lemma mem_boundedBelow (b : Basis ι K[T;T⁻¹] M) (l : ℤ) (x : M) :
    x ∈ boundedBelow b l ↔ ∀ i z, z < l → ((b.repr x) i).coeff z = 0 := by
  simp only [boundedBelow, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.coe_restrictScalars, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, Finsupp.lapply_apply, AddMonoidAlgebra.mem_supported',
    Set.mem_Ici, not_le]
lemma mem_boundedAbove (b : Basis ι K[T;T⁻¹] M) (u : ℤ) (x : M) :
    x ∈ boundedAbove b u ↔ ∀ i z, u < z → ((b.repr x) i).coeff z = 0 := by
  simp only [boundedAbove, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.coe_restrictScalars, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, Finsupp.lapply_apply, AddMonoidAlgebra.mem_supported',
    Set.mem_Iic, not_le]
lemma coeff_T_mul (p : K[T;T⁻¹]) (n z : ℤ) :
    (T n * p).coeff z = p.coeff (z-n) := by
  simp only [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 1
  omega
lemma below_shift (b : Basis ι K[T;T⁻¹] M) (l : ℤ) {x : M}
    (hx : x ∈ boundedBelow b l) (n : ℕ) :
    (T (n : ℤ) : K[T;T⁻¹]) • x ∈ boundedBelow b l := by
  rw [mem_boundedBelow] at hx ⊢
  intro i z hz
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, coeff_T_mul]
  exact hx i _ (by omega)
lemma above_shift (b : Basis ι K[T;T⁻¹] M) (u : ℤ) {x : M}
    (hx : x ∈ boundedAbove b u) (n : ℕ) :
    (T (-(n : ℤ)) : K[T;T⁻¹]) • x ∈ boundedAbove b u := by
  rw [mem_boundedAbove] at hx ⊢
  intro i z hz
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, coeff_T_mul]
  exact hx i _ (by omega)
theorem band_finite [Fintype ι] (b : Basis ι K[T;T⁻¹] M) (l u : ℤ) :
    Module.Finite K ↥(boundedBelow b l ⊓ boundedAbove b u) := by
  classical
  let W := boundedBelow b l ⊓ boundedAbove b u
  let J := ι × ↥(Finset.Icc l u)
  let φ : W →ₗ[K] (J → K) := LinearMap.pi (fun j =>
    (Finsupp.lapply j.2.val).comp ((AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap.comp
      ((((Finsupp.lapply j.1).comp b.repr.toLinearMap).restrictScalars K).comp W.subtype)))
  apply Module.Finite.of_injective φ
  intro x y hxy
  apply Subtype.ext
  apply b.repr.injective
  ext i z
  by_cases hzL : z < l
  · rw [(mem_boundedBelow b l x.val).mp x.property.1 i z hzL,
      (mem_boundedBelow b l y.val).mp y.property.1 i z hzL]
  · by_cases hzU : u < z
    · rw [(mem_boundedAbove b u x.val).mp x.property.2 i z hzU,
        (mem_boundedAbove b u y.val).mp y.property.2 i z hzU]
    · exact congrFun hxy (i,⟨z,Finset.mem_Icc.mpr (by omega)⟩)
lemma finite_generators_bounded [Fintype ι] {κ : Type*} [Fintype κ]
    (b : Basis ι K[T;T⁻¹] M) (s : κ → M) :
    ∃ l u : ℤ, ∀ j, s j ∈ boundedBelow b l ∧ s j ∈ boundedAbove b u := by
  classical
  let S : Set ℤ := ⋃ i, ⋃ j, (↑((b.repr (s j)) i).coeff.support : Set ℤ)
  have hS : S.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    Finset.finite_toSet _
  obtain ⟨l,hl⟩ := hS.bddBelow
  obtain ⟨u,hu⟩ := hS.bddAbove
  refine ⟨l,u,fun j => ⟨?_,?_⟩⟩
  · rw [mem_boundedBelow]
    intro i z hz
    by_contra hn
    have hm : z ∈ S := Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨j,Finsupp.mem_support_iff.mpr hn⟩⟩
    exact (not_le.mpr hz) (hl hm)
  · rw [mem_boundedAbove]
    intro i z hz
    by_contra hn
    have hm : z ∈ S := Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨j,Finsupp.mem_support_iff.mpr hn⟩⟩
    exact (not_le.mpr hz) (hu hm)
theorem intersection_finite [Module.Finite K[T;T⁻¹] M]
    [Module.IsTorsionFree K[T;T⁻¹] M]
    (A B : Submodule K M) {κ τ : Type*} [Fintype κ] [Fintype τ]
    (s : κ → M) (t : τ → M)
    (hA : A ≤ Submodule.span K (Set.range (fun j : κ × ℕ =>
      (T (j.2 : ℤ) : K[T;T⁻¹]) • s j.1)))
    (hB : B ≤ Submodule.span K (Set.range (fun j : τ × ℕ =>
      (T (-(j.2 : ℤ)) : K[T;T⁻¹]) • t j.1))) :
    Module.Finite K ↥(A ⊓ B) := by
  let b := Module.Free.chooseBasis K[T;T⁻¹] M
  obtain ⟨l,_,hs⟩ := finite_generators_bounded b s
  obtain ⟨_,u,ht⟩ := finite_generators_bounded b t
  have hbelow : A ≤ boundedBelow b l := hA.trans (Submodule.span_le.mpr (by
    rintro _ ⟨⟨j,n⟩,rfl⟩
    exact below_shift b l (hs j).1 n))
  have habove : B ≤ boundedAbove b u := hB.trans (Submodule.span_le.mpr (by
    rintro _ ⟨⟨j,n⟩,rfl⟩
    exact above_shift b u (ht j).2 n))
  let := band_finite b l u
  exact Module.Finite.of_injective (Submodule.inclusion (inf_le_inf hbelow habove))
    (Submodule.inclusion_injective _)
end
end MaximalSeshadri.LaurentLattices
end
end
end
end
section -- MOD 92: OAI.AlgebraicGeometry.Seshadri.Cohomology.LaurentTorsion
section
noncomputable section
section
namespace MaximalSeshadri.LaurentLattices
noncomputable section
open LaurentPolynomial Polynomial Module
open scoped LaurentPolynomial
variable {K : Type*} [Field K]
public instance laurent_finiteType : Algebra.FiniteType K K[T;T⁻¹] := by
  let : IsScalarTower K K[X] K[T;T⁻¹] := IsScalarTower.of_algebraMap_eq (fun c => by
    simp only [Polynomial.algebraMap_eq, algebraMap_eq_toLaurent, Polynomial.toLaurent_C,
      ← LaurentPolynomial.C_eq_algebraMap])
  let : Algebra.FinitePresentation K[X] K[T;T⁻¹] :=
    IsLocalization.Away.finitePresentation (Polynomial.X : K[X])
  let : Algebra.FiniteType K[X] K[T;T⁻¹] := inferInstance
  exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K K[X]) inferInstance
lemma quotient_finite (a : K[T;T⁻¹]) (ha : a ≠ 0) :
    Module.Finite K (K[T;T⁻¹] ⧸ Ideal.span {a}) := by
  let : IsPrincipalIdealRing K[T;T⁻¹] := ⟨fun ideal => by
    rw [← IsLocalization.map_under (Submonoid.powers (Polynomial.X : K[X])) K[T;T⁻¹] ideal]
    exact (IsPrincipalIdealRing.principal (ideal.under K[X])).map_ringHom _⟩
  have hlen := isFiniteLength_quotient_span_singleton K[T;T⁻¹]
    (mem_nonZeroDivisors_of_ne_zero ha)
  let := (isFiniteLength_iff_isNoetherian_isArtinian.mp hlen).2
  let : IsArtinianRing (K[T;T⁻¹] ⧸ Ideal.span {a}) :=
    isArtinian_of_tower K[T;T⁻¹] inferInstance
  exact Module.finite_of_isArtinianRing K _
theorem torsion_finite {M : Type*} [AddCommGroup M] [Module K[T;T⁻¹] M]
    [Module K M] [IsScalarTower K K[T;T⁻¹] M] [Module.Finite K[T;T⁻¹] M]
    (hM : Module.IsTorsion K[T;T⁻¹] M) : Module.Finite K M := by
  obtain ⟨a,ha,hn⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hM
  have hkill : Module.IsTorsionBy K[T;T⁻¹] M a := fun x =>
    Submodule.mem_annihilator.mp ha x trivial
  let hset : Module.IsTorsionBySet K[T;T⁻¹] M (Ideal.span {a}) :=
    (Module.isTorsionBySet_span_singleton_iff a).mpr hkill
  let := hset.module
  let : IsScalarTower K[T;T⁻¹] (K[T;T⁻¹] ⧸ Ideal.span {a}) M := hset.isScalarTower
  let : IsScalarTower K (K[T;T⁻¹] ⧸ Ideal.span {a}) M := hset.isScalarTower
  let : Module.Finite (K[T;T⁻¹] ⧸ Ideal.span {a}) M :=
    Module.Finite.of_restrictScalars_finite K[T;T⁻¹] _ M
  let := quotient_finite a (nonZeroDivisors.ne_zero hn)
  exact Module.Finite.trans (K[T;T⁻¹] ⧸ Ideal.span {a}) M
end
end MaximalSeshadri.LaurentLattices
end
end
end
end
section -- MOD 93: OAI.AlgebraicGeometry.Seshadri.Cohomology.LaurentIntersection
section
noncomputable section
section
namespace MaximalSeshadri.LaurentLattices
noncomputable section
open LaurentPolynomial Polynomial Module
open scoped LaurentPolynomial
variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K[T;T⁻¹] M]
  [Module K M] [IsScalarTower K K[T;T⁻¹] M]
theorem intersection_finite_general [Module.Finite K[T;T⁻¹] M]
    (A B : Submodule K M) {κ τ : Type*} [Fintype κ] [Fintype τ]
    (s : κ → M) (t : τ → M)
    (hA : A ≤ Submodule.span K (Set.range (fun j : κ × ℕ =>
      (T (j.2 : ℤ) : K[T;T⁻¹]) • s j.1)))
    (hB : B ≤ Submodule.span K (Set.range (fun j : τ × ℕ =>
      (T (-(j.2 : ℤ)) : K[T;T⁻¹]) • t j.1))) :
    Module.Finite K ↥(A ⊓ B) := by
  let D := Submodule.torsion K[T;T⁻¹] M
  let q := D.mkQ.restrictScalars K
  let : Module.Finite K D := torsion_finite Submodule.torsion_isTorsion
  have ha : A.map q ≤ Submodule.span K (Set.range (fun j : κ × ℕ =>
      (T (j.2 : ℤ) : K[T;T⁻¹]) • q (s j.1))) := by
    apply (Submodule.map_mono hA).trans
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨j,rfl⟩,rfl⟩
    exact ⟨j, (D.mkQ.map_smul _ _).symm⟩
  have hb : B.map q ≤ Submodule.span K (Set.range (fun j : τ × ℕ =>
      (T (-(j.2 : ℤ)) : K[T;T⁻¹]) • q (t j.1))) := by
    apply (Submodule.map_mono hB).trans
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨j,rfl⟩,rfl⟩
    exact ⟨j, (D.mkQ.map_smul _ _).symm⟩
  let := intersection_finite (A.map q) (B.map q) (fun i => q (s i))
    (fun i => q (t i)) ha hb
  let f : ↥(A ⊓ B) →ₗ[K] ↥(A.map q ⊓ B.map q) :=
    (q.comp (A ⊓ B).subtype).codRestrict _ (fun x =>
      ⟨Submodule.mem_map.mpr ⟨x.val,x.property.1,rfl⟩,
        Submodule.mem_map.mpr ⟨x.val,x.property.2,rfl⟩⟩)
  let g : f.ker →ₗ[K] D :=
    (((A ⊓ B).subtype.comp f.ker.subtype).codRestrict (D.restrictScalars K)
      (fun x => by
        have h : q x.val.val = 0 := congrArg Subtype.val x.property
        exact (Submodule.Quotient.mk_eq_zero D).mp h))
  let : Module.Finite K f.ker := Module.Finite.of_injective g (by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : D => (z : M)) h)
  let : Module.Finite K (↥(A ⊓ B) ⧸ f.ker) :=
    Module.Finite.equiv f.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient f.ker
end
end MaximalSeshadri.LaurentLattices
end
end
end
end
section -- MOD 94: OAI.AlgebraicGeometry.Seshadri.Geometry.PolynomialLattices
section
noncomputable section
section
namespace MaximalSeshadri.LaurentLattices
noncomputable section
open LaurentPolynomial Polynomial Module
open scoped LaurentPolynomial
variable {K N Q : Type*} [Field K] [AddCommGroup N] [AddCommGroup Q]
  [Module K N] [Module K Q] [Module K[X] N] [IsScalarTower K K[X] N]
  [Module K[T;T⁻¹] Q] [IsScalarTower K K[T;T⁻¹] Q]
omit [IsScalarTower K K[T;T⁻¹] Q] in
lemma range_le_lattice {ι : Type*} [Fintype ι] (s : ι → N)
    (hs : Submodule.span K[X] (Set.range s) = ⊤) (g : N →ₗ[K] Q) (d : ℤ)
    (hpow : ∀ (n : ℕ) (x : N), g ((Polynomial.X : K[X])^n • x) =
      (T (d*n) : K[T;T⁻¹]) • g x) :
    g.range ≤ Submodule.span K (Set.range (fun j : ι × ℕ =>
      (T (d*j.2) : K[T;T⁻¹]) • g (s j.1))) := by
  classical
  rintro _ ⟨x,rfl⟩
  obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).mp
    (show x ∈ Submodule.span K[X] (Set.range s) from hs ▸ trivial)
  rw [← hf, map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [← Polynomial.sum_C_mul_X_pow_eq (f i), Polynomial.sum, Finset.sum_smul, map_sum]
  apply Submodule.sum_mem
  intro n hn
  rw [mul_smul, ← Polynomial.algebraMap_eq, algebraMap_smul, map_smul, hpow]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,n),rfl⟩)
theorem range_intersection_finite [Module.Finite K[X] N]
    {P : Type*} [AddCommGroup P] [Module K P] [Module K[X] P]
    [IsScalarTower K K[X] P] [Module.Finite K[X] P]
    [Module.Finite K[T;T⁻¹] Q]
    (f : N →ₗ[K] Q) (g : P →ₗ[K] Q)
    (hf : ∀ x, f ((Polynomial.X : K[X]) • x) = (T 1 : K[T;T⁻¹]) • f x)
    (hg : ∀ x, g ((Polynomial.X : K[X]) • x) = (T (-1) : K[T;T⁻¹]) • g x) :
    Module.Finite K ↥(f.range ⊓ g.range) := by
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := K[X]) (M := N)
  obtain ⟨m,t,ht⟩ := Module.Finite.exists_fin (R := K[X]) (M := P)
  have hp (j : ℕ) (x : N) : f ((Polynomial.X : K[X])^j • x) =
      (T (1*(j : ℤ)) : K[T;T⁻¹]) • f x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_smul, hf, ih, ← mul_smul, ← T_add]
      congr 2
      omega
  have hn (j : ℕ) (x : P) : g ((Polynomial.X : K[X])^j • x) =
      (T ((-1)*(j : ℤ)) : K[T;T⁻¹]) • g x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_smul, hg, ih, ← mul_smul, ← T_add]
      congr 2
      omega
  apply intersection_finite_general f.range g.range (fun i => f (s i)) (fun i => g (t i))
  · simpa only [one_mul] using range_le_lattice s hs f 1 hp
  · simpa only [neg_one_mul] using range_le_lattice t ht g (-1) hn
end
end MaximalSeshadri.LaurentLattices
end
end
end
end
section -- MOD 95: OAI.AlgebraicGeometry.Seshadri.Cohomology.LaurentH0
section
noncomputable section
section
namespace MaximalSeshadri.LaurentCech
noncomputable section
open LaurentPolynomial
open scoped LaurentPolynomial Polynomial
variable {K N P Q : Type*} [Field K]
  [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
  [Module K N] [Module K P] [Module K Q]
  [Module K[X] N] [Module K[X] P] [Module K[X] Q]
  [IsScalarTower K K[X] N] [IsScalarTower K K[X] P] [IsScalarTower K K[X] Q]
theorem intersection_finite [Module.Finite K[X] N] [Module.Finite K[X] P]
    (f : N →ₗ[K[X]] Q) [IsLocalizedModule.Away (Polynomial.X : K[X]) f]
    (g : P →ₗ[K] Q)
    (inverse_coordinate : ∀ y : P,
      (Polynomial.X : K[X]) • g ((Polynomial.X : K[X]) • y) = g y) :
    Module.Finite K ↥((f.restrictScalars K).range ⊓ g.range) := by
  let : Module K[T;T⁻¹] Q := IsLocalizedModule.module
    (.powers (Polynomial.X : K[X])) f
  let : IsScalarTower K[X] K[T;T⁻¹] Q :=
    IsLocalizedModule.isScalarTower_module (.powers (Polynomial.X : K[X])) f
  let : IsScalarTower K K[T;T⁻¹] Q := .of_algebraMap_smul (fun c x => by
    rw [← C_eq_algebraMap, ← Polynomial.toLaurent_C,
      ← algebraMap_eq_toLaurent, algebraMap_smul]
    exact algebraMap_smul K[X] c x)
  let : Module.Finite K[T;T⁻¹] Q :=
    Module.Finite.of_isLocalizedModule (.powers (Polynomial.X : K[X])) f
  have pos (n : ℕ) (x : Q) : (T (n : ℤ) : K[T;T⁻¹]) • x =
      ((Polynomial.X : K[X])^n) • x := by
    rw [← Polynomial.toLaurent_X_pow, ← algebraMap_eq_toLaurent, algebraMap_smul]
  have pos1 (x : Q) : (T 1 : K[T;T⁻¹]) • x = (Polynomial.X : K[X]) • x := by
    simpa only [Nat.cast_one, pow_one] using pos 1 x
  have cancel (n : ℕ) (x : Q) : (T (-(n : ℤ)) : K[T;T⁻¹]) •
      ((T (n : ℤ) : K[T;T⁻¹]) • x) = x := by
    rw [← mul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
  apply LaurentLattices.range_intersection_finite (f.restrictScalars K) g
  · intro x
    change f ((Polynomial.X : K[X]) • x) = (T 1 : K[T;T⁻¹]) • f x
    rw [map_smul, pos1]
  · intro y
    have h := congrArg (fun z : Q => (T (-1) : K[T;T⁻¹]) • z)
      (inverse_coordinate y)
    rw [← pos1] at h
    have hc (z : Q) : (T (-1) : K[T;T⁻¹]) • ((T 1 : K[T;T⁻¹]) • z) = z := by
      simpa only [Nat.cast_one] using cancel 1 z
    rw [hc] at h
    exact h
end
end MaximalSeshadri.LaurentCech
end
end
end
end
section -- MOD 96: OAI.AlgebraicGeometry.Seshadri.Divisors.PolynomialSections
section
noncomputable section
section
namespace MaximalSeshadri.Geometry.BaseSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial
variable {K : Type} [CommRing K] {X : Scheme.{0}}
public abbrev polynomialModule (k : K →+* Γ(X,⊤)) (t : Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    Module K[X] (Sections k M U) :=
  Module.compHom (Sections k M U) (Polynomial.eval₂RingHom k t)
theorem polynomialTower (k : K →+* Γ(X,⊤)) (t : Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    letI := polynomialModule k t M U
    IsScalarTower K K[X] (Sections k M U) := by
  let := polynomialModule k t M U
  apply IsScalarTower.of_algebraMap_smul
  intro r m
  change (Polynomial.eval₂RingHom k t) (Polynomial.C r) • (m : OpenSections M U) =
    k r • (m : OpenSections M U)
  simp
public def polynomialRes (k : K →+* Γ(X,⊤)) (t : Γ(X,⊤)) (M : X.Modules)
    {U V : X.Opens} (h : U ≤ V) :
    letI := polynomialModule k t M U
    letI := polynomialModule k t M V
    Sections k M V →ₗ[K[X]] Sections k M U := by
  letI := polynomialModule k t M U
  letI := polynomialModule k t M V
  exact {
    toFun := openRestriction M h
    map_add' := map_add _
    map_smul' := fun polynomial sectionValue =>
      (openRestriction M h).map_smul ((Polynomial.eval₂RingHom k t) polynomial) sectionValue }
theorem polynomial_localization [IsAffine X] (k : K →+* Γ(X,⊤))
    (t : Γ(X,⊤)) (M : X.Modules) [M.IsQuasicoherent] :
    letI := polynomialModule k t M ⊤
    letI := polynomialModule k t M (X.basicOpen t)
    IsLocalizedModule.Away (Polynomial.X : K[X])
      (polynomialRes k t M (X.basicOpen_le t)) := by
  let e := Polynomial.eval₂RingHom k t
  let : Algebra K[X] Γ(X,⊤) := e.toAlgebra
  let := polynomialModule k t M ⊤
  let := polynomialModule k t M (X.basicOpen t)
  let : IsScalarTower K[X] Γ(X,⊤) (Sections k M ⊤) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  let : IsScalarTower K[X] Γ(X,⊤) (Sections k M (X.basicOpen t)) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  let f : Sections k M ⊤ →ₗ[Γ(X,⊤)] Sections k M (X.basicOpen t) :=
    openRestriction M (X.basicOpen_le t)
  have he : algebraMap K[X] Γ(X,⊤) Polynomial.X = t := by
    change (Polynomial.eval₂RingHom k t) Polynomial.X = t
    simp
  let : IsLocalizedModule (.powers (algebraMap K[X] Γ(X,⊤) Polynomial.X)) f := by
    rw [he]
    exact affine_openRestriction_localize M t
  exact IsLocalizedModule.restrictScalars_powers (Polynomial.X : K[X]) f
theorem polynomial_finite [IsAffine X] (k : K →+* Γ(X,⊤))
    (t : Γ(X,⊤)) (L : LineBundle X)
    (h : (Polynomial.eval₂RingHom k t).Finite) :
    letI := polynomialModule k t L.sheaf ⊤
    Module.Finite K[X] (Sections k L.sheaf ⊤) := by
  let : Algebra K[X] Γ(X,⊤) := (Polynomial.eval₂RingHom k t).toAlgebra
  let : Module.Finite K[X] Γ(X,⊤) := h
  let := polynomialModule k t L.sheaf ⊤
  let : Module.Finite Γ(X,⊤) (Sections k L.sheaf ⊤) := L.affine_openSections_finite
  let : IsScalarTower K[X] Γ(X,⊤) (Sections k L.sheaf ⊤) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  exact Module.Finite.trans Γ(X,⊤) (Sections k L.sheaf ⊤)
end
end MaximalSeshadri.Geometry.BaseSections
end
end
end
end
section -- MOD 97: OAI.AlgebraicGeometry.Seshadri.Geometry.ChartPolynomial
section
noncomputable section
section
namespace MaximalSeshadri.Geometry.BaseSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial
variable {K : Type} [CommRing K] {X Y : Scheme.{0}}
lemma eval_transport (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) (hk : f.appTop.hom.comp kX = kY) (t : Γ(X,⊤))
    (p : K[X]) : f.appTop ((Polynomial.eval₂RingHom kX t) p) =
      (Polynomial.eval₂RingHom kY (f.appTop t)) p := by
  have h : f.appTop.hom.comp (Polynomial.eval₂RingHom kX t) =
      Polynomial.eval₂RingHom kY (f.appTop t) := by
    apply Polynomial.ringHom_ext
    · intro r
      simpa using RingHom.congr_fun hk r
    · simp
  exact RingHom.congr_fun h p
public def chartPolynomialMap (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (M : X.Modules) {N : Y.Modules} (e : M.restrict f ≅ N) (t : Γ(X,⊤)) :
    letI := polynomialModule kX t M ⊤
    letI := polynomialModule kY (f.appTop t) N ⊤
    Sections kX M ⊤ →ₗ[K[X]] Sections kY N ⊤ := by
  letI := polynomialModule kX t M ⊤
  letI := polynomialModule kY (f.appTop t) N ⊤
  refine { toFun := chartMap kX kY f hk M e
           map_add' := (chartMap kX kY f hk M e).map_add
           map_smul' := ?_ }
  intro p m
  change chartMap kX kY f hk M e ((Polynomial.eval₂RingHom kX t) p • m) =
    (Polynomial.eval₂RingHom kY (f.appTop t)) p • chartMap kX kY f hk M e m
  rw [chartMap_smul, eval_transport kX kY f hk]
theorem chartPolynomialMap_localize [IsAffine X]
    (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (M : X.Modules) [M.IsQuasicoherent] {N : Y.Modules} (e : M.restrict f ≅ N)
    (t : Γ(X,⊤)) (ht : f.opensRange = X.basicOpen t) :
    letI := polynomialModule kX t M ⊤
    letI := polynomialModule kY (f.appTop t) N ⊤
    IsLocalizedModule.Away (Polynomial.X : K[X])
      (chartPolynomialMap kX kY f hk M e t) := by
  let : Algebra K[X] Γ(X,⊤) := (Polynomial.eval₂RingHom kX t).toAlgebra
  let := polynomialModule kX t M ⊤
  let := polynomialModule kY (f.appTop t) N ⊤
  let : Module Γ(X,⊤) (Sections kY N ⊤) :=
    Module.compHom (OpenSections N ⊤) f.appTop.hom
  let : IsScalarTower K[X] Γ(X,⊤) (Sections kX M ⊤) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  let : IsScalarTower K[X] Γ(X,⊤) (Sections kY N ⊤) :=
    .of_algebraMap_smul (fun p m => by
      change f.appTop ((Polynomial.eval₂RingHom kX t) p) • (m : OpenSections N ⊤) =
        (Polynomial.eval₂RingHom kY (f.appTop t)) p • (m : OpenSections N ⊤)
      rw [eval_transport kX kY f hk])
  let F : Sections kX M ⊤ →ₗ[Γ(X,⊤)] Sections kY N ⊤ := chartModuleMap M f e
  have he : algebraMap K[X] Γ(X,⊤) Polynomial.X = t := by
    change (Polynomial.eval₂RingHom kX t) Polynomial.X = t
    simp
  let : IsLocalizedModule (.powers (algebraMap K[X] Γ(X,⊤) Polynomial.X)) F := by
    rw [he]
    exact chartModuleMap_localize M f e t ht
  have h := IsLocalizedModule.restrictScalars_powers (Polynomial.X : K[X]) F
  exact h
end
end MaximalSeshadri.Geometry.BaseSections
end
end
end
end
section -- MOD 98: OAI.AlgebraicGeometry.Seshadri.Intersection.TwoChartIntersection
section
noncomputable section
section
namespace MaximalSeshadri.Geometry.BaseSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial
variable {K : Type} [Field K] {U V W : Scheme.{0}} [IsAffine U] [IsAffine V]
theorem two_chart_intersection_finite
    (kU : K →+* Γ(U,⊤)) (kV : K →+* Γ(V,⊤)) (kW : K →+* Γ(W,⊤))
    (a : W ⟶ U) (b : W ⟶ V) [IsOpenImmersion a] [IsOpenImmersion b]
    (hka : a.appTop.hom.comp kU = kW) (hkb : b.appTop.hom.comp kV = kW)
    (u : Γ(U,⊤)) (v : Γ(V,⊤))
    (ha : a.opensRange = U.basicOpen u) (_hb : b.opensRange = V.basicOpen v)
    (huv : a.appTop u * b.appTop v = 1)
    (hu : (Polynomial.eval₂RingHom kU u).Finite)
    (hv : (Polynomial.eval₂RingHom kV v).Finite)
    (L : LineBundle U) (P : LineBundle V) (N : W.Modules)
    (e : L.sheaf.restrict a ≅ N) (d : P.sheaf.restrict b ≅ N) :
    Module.Finite K ↥((chartMap kU kW a hka L.sheaf e).range ⊓
        (chartMap kV kW b hkb P.sheaf d).range) := by
  let := polynomialModule kU u L.sheaf ⊤
  let := polynomialModule kV v P.sheaf ⊤
  let := polynomialModule kW (a.appTop u) N ⊤
  let := polynomialTower kU u L.sheaf ⊤
  let := polynomialTower kV v P.sheaf ⊤
  let := polynomialTower kW (a.appTop u) N ⊤
  let : Module.Finite K[X] (Sections kU L.sheaf ⊤) := polynomial_finite kU u L hu
  let : Module.Finite K[X] (Sections kV P.sheaf ⊤) := polynomial_finite kV v P hv
  let F := chartPolynomialMap kU kW a hka L.sheaf e u
  let G := chartMap kV kW b hkb P.sheaf d
  let : IsLocalizedModule.Away (Polynomial.X : K[X]) F :=
    chartPolynomialMap_localize kU kW a hka L.sheaf e u ha
  have hInv (y : Sections kV P.sheaf ⊤) :
      (Polynomial.X : K[X]) • G ((Polynomial.X : K[X]) • y) = G y := by
    change (Polynomial.eval₂RingHom kW (a.appTop u)) Polynomial.X •
      G ((Polynomial.eval₂RingHom kV v) Polynomial.X • y) = G y
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [chartMap_smul, ← mul_smul, huv, one_smul]
  exact LaurentCech.intersection_finite F G hInv
end
end MaximalSeshadri.Geometry.BaseSections
end
end
end
end
section -- MOD 99: OAI.AlgebraicGeometry.Seshadri.Intersection.PencilIntersection
section
noncomputable section
section
namespace MaximalSeshadri.Geometry.BaseSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MaximalSeshadri.Projective MaximalSeshadri.Frames
variable {K : Type} [Field K] {X : Scheme.{0}}
public def twoBaseIntersection (k : K →+* Γ(X,⊤)) (M : X.Modules) (U V : X.Opens) :
    Submodule K (Sections k M (U ⊓ V)) :=
  (res k M (show U ⊓ V ≤ U from inf_le_left)).range ⊓
    (res k M (show U ⊓ V ≤ V from inf_le_right)).range
theorem finite_pencil_intersection (k : K →+* Γ(X,⊤)) {M : X.Modules}
    (s : Bool → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (L : LineBundle X) :
    let U := SectionOpens.isoOpen (s false)
    let V := SectionOpens.isoOpen (s true)
    Module.Finite K ↥(twoBaseIntersection k L.sheaf U V) := by
  intro U V
  let W := U ⊓ V
  let a := X.homOfLE (show W ≤ U from inf_le_left)
  let b := X.homOfLE (show W ≤ V from inf_le_right)
  let kU := U.ι.appTop.hom.comp k
  let kV := V.ι.appTop.hom.comp k
  let kW := W.ι.appTop.hom.comp k
  let u := coefficient (sectionFrame (s false)) (restrictSection U.ι (s true))
  let v := coefficient (sectionFrame (s true)) (restrictSection V.ι (s false))
  obtain ⟨hU,hu⟩ := finite_pencil_chart k s hs false
  obtain ⟨hV,hv⟩ := finite_pencil_chart k s hs true
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  have ha : a.opensRange = U.toScheme.basicOpen u := by
    rw [Scheme.opensRange_homOfLE, Scheme.Hom.preimage_inf]
    simp only [Scheme.Opens.ι_preimage_self, top_inf_eq]
    exact pencil_overlap_basic s false
  have hb : b.opensRange = V.toScheme.basicOpen v := by
    rw [Scheme.opensRange_homOfLE, Scheme.Hom.preimage_inf]
    simp only [Scheme.Opens.ι_preimage_self, inf_top_eq]
    exact pencil_overlap_basic s true
  let e := nestedRestriction L.sheaf (show W ≤ U from inf_le_left)
  let d := nestedRestriction L.sheaf (show W ≤ V from inf_le_right)
  let F := chartMap kU kW a (nestedBase k (show W ≤ U from inf_le_left))
    (L.restrict U.ι).sheaf e
  let G := chartMap kV kW b (nestedBase k (show W ≤ V from inf_le_right))
    (L.restrict V.ι).sheaf d
  let : Module.Finite K ↥(F.range ⊓ G.range) :=
    two_chart_intersection_finite kU kV kW a b (nestedBase k inf_le_left)
      (nestedBase k inf_le_right) u v ha hb (pencil_overlap_reciprocal s) hu hv
      (L.restrict U.ι) (L.restrict V.ι) (L.sheaf.restrict W.ι) e d
  let E := chartTop k L.sheaf W
  have he : (F.range ⊓ G.range).map E.toLinearMap = twoBaseIntersection k L.sheaf U V := by
    rw [Submodule.map_inf E.toLinearMap E.injective]
    change F.range.map E.toLinearMap ⊓ G.range.map E.toLinearMap =
      (res k L.sheaf (show W ≤ U from inf_le_left)).range ⊓
        (res k L.sheaf (show W ≤ V from inf_le_right)).range
    exact congrArg₂ (· ⊓ ·)
      (chartMap_range_coherent k L.sheaf (show W ≤ U from inf_le_left))
      (chartMap_range_coherent k L.sheaf (show W ≤ V from inf_le_right))
  let : Module.Finite K ↥((F.range ⊓ G.range).map E.toLinearMap) :=
    Module.Finite.equiv (E.submoduleMap (F.range ⊓ G.range))
  rw [← he]
  infer_instance
end
end MaximalSeshadri.Geometry.BaseSections
end
end
end
end
section -- MOD 100: OAI.AlgebraicGeometry.Seshadri.Cohomology.CurveH0Finite
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Abelian
open MaximalSeshadri.Projective MaximalSeshadri.Frames BaseSections
variable {K : Type} [Field K] {X : Scheme.{0}}
lemma BaseSections.res_comp (k : K →+* Γ(X,⊤)) (M : X.Modules)
    {U V W : X.Opens} (h : U ≤ V) (g : V ≤ W) (m : Sections k M W) :
    res k M h (res k M g m) = res k M (h.trans g) m := by
  exact congrArg (fun morphism : M.presheaf.obj (op W) ⟶ M.presheaf.obj (op U) =>
    morphism m) (M.presheaf.map_comp (homOfLE g).op (homOfLE h).op).symm
public def BaseSections.globalIntersection [IsIntegral X] (k : K →+* Γ(X,⊤))
    (L : LineBundle X) (U V : X.Opens) :
    Sections k L.sheaf ⊤ →ₗ[K] ↥(twoBaseIntersection k L.sheaf U V) :=
  (res k L.sheaf (show U ⊓ V ≤ ⊤ from le_top)).codRestrict _ (by
    intro m
    exact ⟨⟨res k L.sheaf (show U ≤ ⊤ from le_top) m,
      res_comp k L.sheaf inf_le_left le_top m⟩,
      ⟨res k L.sheaf (show V ≤ ⊤ from le_top) m,
      res_comp k L.sheaf inf_le_right le_top m⟩⟩)
lemma BaseSections.globalIntersection_injective [IsIntegral X] (k : K →+* Γ(X,⊤))
    (L : LineBundle X) (U V : X.Opens) [Nonempty (U ⊓ V : X.Opens)] :
    Function.Injective (globalIntersection k L U V) := by
  intro a b h
  exact L.restriction_injective (homOfLE (show U ⊓ V ≤ ⊤ from le_top))
    (congrArg Subtype.val h)
public def BaseSections.globalSectionsLinear (M : X.Modules) :
    GlobalSections X M ≃ₗ[Γ(X,⊤)] Γ(M,⊤) where
  toEquiv := FlasqueCohomology.globalHomEquiv X.ringCatSheaf M
  map_add' := by intro f g; rfl
  map_smul' := by
    intro r f
    change restrictScalar X ⊤ r • f.app ⊤ (1 : Γ(X,⊤)) = r • f.app ⊤ (1 : Γ(X,⊤))
    congr 1
    change (X.presheaf.map (𝟙 (op ⊤))) r = r
    rw [X.presheaf.map_id]
    rfl
public def BaseSections.cohomologyZero (k : K →+* Γ(X,⊤)) (M : X.Modules) :
    letI := Module.compHom (cohomology M 0) k
    cohomology M 0 ≃ₗ[K] Sections k M ⊤ := by
  letI := Module.compHom (cohomology M 0) k
  let e := (Ext.linearEquiv₀ (R := Γ(X,⊤)) (X := structureSheaf X) (Y := M)).trans
    (globalSectionsLinear M)
  refine { toFun := e
           invFun := e.symm
           left_inv := e.left_inv
           right_inv := e.right_inv
           map_add' := e.map_add
           map_smul' := ?_ }
  intro r m
  change e (k r • m) = restrictScalar X ⊤ (k r) • e m
  rw [e.map_smul]
  congr 1
  change k r = X.presheaf.map (𝟙 (op ⊤)) (k r)
  rw [X.presheaf.map_id]
  rfl
theorem finite_pencil_H0_finite [IsIntegral X]
    (k : K →+* Γ(X,⊤)) {M : X.Modules}
    (s : Bool → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (hn : ¬ IsAffine X) (L : LineBundle X) :
    letI := Module.compHom (cohomology L.sheaf 0) k
    Module.Finite K (cohomology L.sheaf 0) := by
  let U := SectionOpens.isoOpen (s false)
  let V := SectionOpens.isoOpen (s true)
  obtain ⟨hU,_⟩ := finite_pencil_chart k s hs false
  obtain ⟨hV,_⟩ := finite_pencil_chart k s hs true
  have hc : U ⊔ V = ⊤ := by
    apply top_unique
    intro x hx
    have : x ∈ ⨆ i, SectionOpens.isoOpen (s i) := hs ▸ hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp this
    cases i with
    | false => exact Or.inl hi
    | true => exact Or.inr hi
  have hneU : (U : Set X).Nonempty := by
    by_contra h
    have he : U = ⊥ := by ext x; simp [Set.not_nonempty_iff_eq_empty.mp h]
    rw [he, bot_sup_eq] at hc
    have : IsAffine (⊤ : X.Opens).toScheme := hc ▸ hV
    exact hn (.of_isIso X.topIso.inv)
  have hneV : (V : Set X).Nonempty := by
    by_contra h
    have he : V = ⊥ := by ext x; simp [Set.not_nonempty_iff_eq_empty.mp h]
    rw [he, sup_bot_eq] at hc
    have : IsAffine (⊤ : X.Opens).toScheme := hc ▸ hU
    exact hn (.of_isIso X.topIso.inv)
  obtain ⟨x,hxU,hxV⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen hneU hneV
  let : Nonempty (U ⊓ V : X.Opens) := ⟨⟨x,hxU,hxV⟩⟩
  let := finite_pencil_intersection k s hs L
  let : Module.Finite K (Sections k L.sheaf ⊤) := Module.Finite.of_injective
    (globalIntersection k L U V) (globalIntersection_injective k L U V)
  let := Module.compHom (cohomology L.sheaf 0) k
  exact Module.Finite.equiv (cohomologyZero k L.sheaf).symm
theorem projective_curve_H0_finite {σ : Type} [Fintype σ] [Infinite K]
    [IsIntegral X] [IsNoetherian X] (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {M : X.Modules}
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism
      (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s hs)]
    (L : LineBundle X) :
    letI := Module.compHom (cohomology L.sheaf 0)
      (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
    Module.Finite K (cohomology L.sheaf 0) := by
  obtain ⟨t,ht,hf⟩ := projective_curve_finite_pencil p hd s hs
  let := hf
  apply finite_pencil_H0_finite _ t ht ?_ L
  intro h
  let : IsAffine X := h
  have hh := proper_affine_dimension_zero p
  rw [hd] at hh
  norm_num at hh
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 101: OAI.AlgebraicGeometry.Seshadri.Cohomology.ExtCokernel
section
noncomputable section
section
namespace MaximalSeshadri.ExtCokernel
noncomputable section
open CategoryTheory CategoryTheory.Abelian
universe w v u t
variable {K : Type t} [CommRing K] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear K C] [HasExt.{w} C] {S : ShortComplex C}
public def quotientEquiv (hS : S.ShortExact) (M : C)
    (hvan : ∀ x : Ext S.X₂ M 1, x = 0) :
    ((S.X₁ ⟶ M) ⧸ (LinearMap.range
      (Linear.leftComp K M S.f))) ≃ₗ[K] Ext S.X₃ M 1 := by
  let d : (S.X₁ ⟶ M) →ₗ[K] Ext S.X₃ M 1 :=
    (hS.extClass.precompOfLinear K M (add_zero 1)).comp Ext.linearEquiv₀.symm.toLinearMap
  have hd : Function.Surjective d := by
    intro x
    obtain ⟨y,hy⟩ := Ext.contravariant_sequence_exact₃ hS M x (hvan _) (n₀ := 0) rfl
    refine ⟨Ext.linearEquiv₀ (R := K) y, ?_⟩
    change hS.extClass.comp (Ext.mk₀ (Ext.linearEquiv₀ (R := K) y)) (add_zero 1) = x
    rwa [Ext.mk₀_linearEquiv₀_apply]
  have hk : LinearMap.range (Linear.leftComp K M S.f) = d.ker := by
    ext f
    constructor
    · rintro ⟨g,rfl⟩
      change hS.extClass.comp (Ext.mk₀ (S.f ≫ g)) (add_zero 1) = 0
      rw [← Ext.mk₀_comp_mk₀]
      exact ShortComplex.ShortExact.extClass_comp_assoc hS _
    · intro hf
      change hS.extClass.comp (Ext.mk₀ f) (add_zero 1) = 0 at hf
      obtain ⟨y,hy⟩ := Ext.contravariant_sequence_exact₁ hS M (Ext.mk₀ f) rfl hf
      refine ⟨Ext.linearEquiv₀ (R := K) y, ?_⟩
      apply (Ext.linearEquiv₀ (R := K)).symm.injective
      change Ext.mk₀ (S.f ≫ Ext.linearEquiv₀ (R := K) y) = Ext.mk₀ f
      simpa only [← Ext.mk₀_comp_mk₀,
        Ext.mk₀_linearEquiv₀_apply] using hy
  exact (Submodule.quotEquivOfEq _ _ hk).trans (d.quotKerEquivOfSurjective hd)
end
end MaximalSeshadri.ExtCokernel
end
end
end
end
section -- MOD 102: OAI.AlgebraicGeometry.Seshadri.Cohomology.CurveCech
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Abelian
open ModuleFlasque
variable {X : Scheme.{0}}
local instance : Linear Γ(X,⊤) (SheafOfModules X.ringCatSheaf) := sheafLinear X
local instance : HasExt.{1} (SheafOfModules X.ringCatSheaf) := schemeHasExt
local instance curveCechFreeHomGroup (target : X.Modules) (chart : X.Opens) :
    AddCommGroup ((freeOpen X.ringCatSheaf chart : X.Modules) ⟶ target) :=
  Preadditive.homGroup (C := X.Modules) _ _
local instance curveCechFreeHomModule (target : X.Modules) (chart : X.Opens) :
    Module Γ(X,⊤) ((freeOpen X.ringCatSheaf chart : X.Modules) ⟶ target) :=
  sheafHomModule X _ _
public def twoChartImage (M : X.Modules) (U V : X.Opens) :
    Submodule Γ(X,⊤) (OpenSections M (U ⊓ V)) :=
  (openRestriction M (show U ⊓ V ≤ U from inf_le_left)).range ⊔
  (openRestriction M (show U ⊓ V ≤ V from inf_le_right)).range
lemma twoChartImage_eq (M : X.Modules) (U V : X.Opens) :
    (LinearMap.range (Linear.leftComp (C := X.Modules)
      (X := FiniteCoverCohomology.freeOpenModule (U ⊓ V))
      (Y := FiniteCoverCohomology.freeOpenModule U ⊞
        FiniteCoverCohomology.freeOpenModule V) Γ(X,⊤) M
      (ModuleMayerVietoris.shortComplex (X := X.carrier) X.ringCatSheaf U V).f)).map
      (freeOpenLinearEquiv M (U ⊓ V)).toLinearMap = twoChartImage M U V := by
  let P := twoChartImage M U V
  let leftMap : FiniteCoverCohomology.freeOpenModule (U ⊓ V) ⟶
      FiniteCoverCohomology.freeOpenModule U :=
    freeOpenMap X.ringCatSheaf (homOfLE inf_le_left)
  let rightMap : FiniteCoverCohomology.freeOpenModule (U ⊓ V) ⟶
      FiniteCoverCohomology.freeOpenModule V :=
    freeOpenMap X.ringCatSheaf (homOfLE inf_le_right)
  let sectionEquiv : (FiniteCoverCohomology.freeOpenModule (U ⊓ V) ⟶ M) ≃ₗ[Γ(X,⊤)]
      OpenSections M (U ⊓ V) := freeOpenLinearEquiv M (U ⊓ V)
  have leftNaturality (morphism : FiniteCoverCohomology.freeOpenModule U ⟶ M) :
      sectionEquiv (leftMap ≫ morphism) =
        openRestriction M inf_le_left (freeOpenLinearEquiv M U morphism) :=
    freeOpenLinearEquiv_naturality M inf_le_left morphism
  have rightNaturality (morphism : FiniteCoverCohomology.freeOpenModule V ⟶ M) :
      sectionEquiv (rightMap ≫ morphism) =
        openRestriction M inf_le_right (freeOpenLinearEquiv M V morphism) :=
    freeOpenLinearEquiv_naturality M inf_le_right morphism
  apply le_antisymm
  · rintro x ⟨f,⟨g,rfl⟩,rfl⟩
    have he : biprod.lift leftMap (-rightMap) ≫ g =
        leftMap ≫ (biprod.inl ≫ g) - rightMap ≫ (biprod.inr ≫ g) := by
      simp only [biprod.lift_eq,
        Preadditive.add_comp, Category.assoc, Preadditive.neg_comp, sub_eq_add_neg]
    change sectionEquiv (biprod.lift leftMap (-rightMap) ≫ g) ∈ P
    rw [he, map_sub, leftNaturality, rightNaturality]
    exact P.sub_mem
      ((show (openRestriction M inf_le_left).range ≤ P from le_sup_left)
        ((openRestriction M inf_le_left).mem_range_self _))
      ((show (openRestriction M inf_le_right).range ≤ P from le_sup_right)
        ((openRestriction M inf_le_right).mem_range_self _))
  · apply sup_le
    · rintro x ⟨a,rfl⟩
      let morphism : FiniteCoverCohomology.freeOpenModule U ⟶ M :=
        (freeOpenLinearEquiv M U).symm a
      refine ⟨_, ⟨biprod.desc morphism 0,rfl⟩, ?_⟩
      change sectionEquiv (biprod.lift leftMap (-rightMap) ≫
        biprod.desc morphism 0) = _
      rw [biprod.lift_desc, comp_zero, add_zero, leftNaturality]
      exact congrArg (openRestriction M inf_le_left)
        ((freeOpenLinearEquiv M U).apply_symm_apply a)
    · rintro x ⟨b,rfl⟩
      let morphism : FiniteCoverCohomology.freeOpenModule V ⟶ M :=
        (freeOpenLinearEquiv M V).symm b
      refine ⟨_, ⟨biprod.desc 0 (-morphism),rfl⟩, ?_⟩
      change sectionEquiv (biprod.lift leftMap (-rightMap) ≫
        biprod.desc 0 (-morphism)) = _
      rw [biprod.lift_desc, comp_zero, zero_add, Preadditive.neg_comp,
        Preadditive.comp_neg, neg_neg, rightNaturality]
      exact congrArg (openRestriction M inf_le_right)
        ((freeOpenLinearEquiv M V).apply_symm_apply b)
public def twoAffineUnionExtOne [IsNoetherian X] (M : X.Modules) [M.IsQuasicoherent]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    ((OpenSections M (U ⊓ V)) ⧸ twoChartImage M U V) ≃ₗ[Γ(X,⊤)]
      Ext.{1} (C := X.Modules) (FiniteCoverCohomology.freeOpenModule (U ⊔ V)) M 1 := by
  have hmid (y : Ext.{1} (C := X.Modules)
      (FiniteCoverCohomology.freeOpenModule U ⊞ FiniteCoverCohomology.freeOpenModule V) M 1) :
      y = 0 := by
    apply (Ext.biprodAddEquiv (C := X.Modules)).injective
    apply Prod.ext
    · simpa only [map_zero, Ext.biprodAddEquiv_apply_fst, Prod.fst_zero] using
        FiniteCoverCohomology.affine_open_ext_zero U hU M 0
          ((Ext.mk₀ biprod.inl).comp y (zero_add _))
    · simpa only [map_zero, Ext.biprodAddEquiv_apply_snd, Prod.snd_zero] using
        FiniteCoverCohomology.affine_open_ext_zero V hV M 0
          ((Ext.mk₀ biprod.inr).comp y (zero_add _))
  let complex : ShortComplex X.Modules :=
    ModuleMayerVietoris.shortComplex X.ringCatSheaf U V
  let sectionEquiv : (complex.X₁ ⟶ M) ≃ₗ[Γ(X,⊤)] OpenSections M (U ⊓ V) :=
    freeOpenLinearEquiv M (U ⊓ V)
  let e := Submodule.Quotient.equiv (LinearMap.range
      (Linear.leftComp Γ(X,⊤) M complex.f)) (twoChartImage M U V) sectionEquiv
    (twoChartImage_eq M U V)
  exact e.symm.trans (ExtCokernel.quotientEquiv (C := X.Modules) (S := complex)
    (ModuleMayerVietoris.shortComplex_shortExact X.ringCatSheaf U V) M hmid)
public def extSourceIso {E F : X.Modules} (e : E ≅ F) (M : X.Modules) (n : ℕ) :
    Ext.{1} E M n ≃ₗ[Γ(X,⊤)] Ext.{1} F M n where
  toFun := (Ext.mk₀ e.inv).precompOfLinear Γ(X,⊤) M (zero_add n)
  invFun := (Ext.mk₀ e.hom).precompOfLinear Γ(X,⊤) M (zero_add n)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    change (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp x (zero_add n)) (zero_add n) = x
    rw [Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp]
  right_inv x := by
    change (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp x (zero_add n)) (zero_add n) = x
    rw [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp]
public def twoAffineCohomologyOne [IsNoetherian X] (M : X.Modules) [M.IsQuasicoherent]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hcover : U ⊔ V = ⊤) :
    ((OpenSections M (U ⊓ V)) ⧸ twoChartImage M U V) ≃ₗ[Γ(X,⊤)] cohomology M 1 := by
  let e := twoAffineUnionExtOne M U V hU hV
  rw [hcover] at e
  exact e.trans (extSourceIso (FreeOpenUnit.freeTopIso X.ringCatSheaf) M 1)
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 103: OAI.AlgebraicGeometry.Seshadri.Cohomology.LaurentTails
section
noncomputable section
section
namespace MaximalSeshadri.LaurentTails
noncomputable section
open LaurentPolynomial
open scoped LaurentPolynomial
variable {K M : Type*} [Field K] [AddCommGroup M]
  [Module K M] [Module K[T;T⁻¹] M]
lemma positive_tail (A : Submodule K M)
    (hA : ∀ x ∈ A, (T 1 : K[T;T⁻¹]) • x ∈ A) {x : M} (hx : x ∈ A) :
    ∀ n : ℕ, (T (n : ℤ) : K[T;T⁻¹]) • x ∈ A := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    simpa only [Nat.cast_add, Nat.cast_one, add_comm (n : ℤ) 1, T_add, mul_smul]
      using hA _ ih
lemma negative_tail (B : Submodule K M)
    (hB : ∀ x ∈ B, (T (-1) : K[T;T⁻¹]) • x ∈ B) {x : M} (hx : x ∈ B) :
    ∀ n : ℕ, (T (-(n : ℤ)) : K[T;T⁻¹]) • x ∈ B := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have he : -((n + 1 : ℕ) : ℤ) = -1 + -(n : ℤ) := by omega
    simpa only [he, T_add, mul_smul] using hB _ ih
variable [IsScalarTower K K[T;T⁻¹] M]
theorem quotient_finite [Module.Finite K[T;T⁻¹] M]
    (A B : Submodule K M)
    (hA : ∀ x ∈ A, (T 1 : K[T;T⁻¹]) • x ∈ A)
    (hB : ∀ x ∈ B, (T (-1) : K[T;T⁻¹]) • x ∈ B)
    (locA : ∀ x : M, ∃ n : ℕ, (T (n : ℤ) : K[T;T⁻¹]) • x ∈ A)
    (locB : ∀ x : M, ∃ n : ℕ, (T (-(n : ℤ)) : K[T;T⁻¹]) • x ∈ B) :
    Module.Finite K (M ⧸ (A ⊔ B)) := by
  classical
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := K[T;T⁻¹]) (M := M)
  choose a ha using fun i : Fin n => locA (s i)
  choose b hb using fun i : Fin n => locB (s i)
  let q := (A ⊔ B).mkQ
  let J := (i : Fin n) × ↥(Finset.Icc (-(b i : ℤ)) (a i : ℤ))
  let g : J → M ⧸ (A ⊔ B) := fun v => q ((T v.2.val : K[T;T⁻¹]) • s v.1)
  let W := Submodule.span K (Set.range g)
  have monomial (i : Fin n) (z : ℤ) : q ((T z : K[T;T⁻¹]) • s i) ∈ W := by
    by_cases hzA : (a i : ℤ) ≤ z
    · have he : z = ((z - a i).toNat : ℤ) + a i := by omega
      have hm : (T z : K[T;T⁻¹]) • s i ∈ A := by
        rw [he, T_add, mul_smul]
        exact positive_tail A hA (ha i) _
      have hq : q ((T z : K[T;T⁻¹]) • s i) = 0 :=
        (Submodule.Quotient.mk_eq_zero (A ⊔ B)).mpr ((show A ≤ A ⊔ B from le_sup_left) hm)
      rw [hq]; exact W.zero_mem
    · by_cases hzB : z ≤ -(b i : ℤ)
      · have he : z = -((-(b i : ℤ) - z).toNat : ℤ) + -(b i : ℤ) := by omega
        have hm : (T z : K[T;T⁻¹]) • s i ∈ B := by
          rw [he, T_add, mul_smul]
          exact negative_tail B hB (hb i) _
        have hq : q ((T z : K[T;T⁻¹]) • s i) = 0 :=
          (Submodule.Quotient.mk_eq_zero (A ⊔ B)).mpr ((show B ≤ A ⊔ B from le_sup_right) hm)
        rw [hq]; exact W.zero_mem
      · exact Submodule.subset_span ⟨⟨i,⟨z,Finset.mem_Icc.mpr (by omega)⟩⟩,rfl⟩
  have scalar_monomial (i : Fin n) (p : K[T;T⁻¹]) : q (p • s i) ∈ W := by
    induction p using LaurentPolynomial.induction_on' with
    | add p p' hp hp' => simpa only [add_smul, map_add] using W.add_mem hp hp'
    | C_mul_T z c =>
      rw [mul_smul, C_eq_algebraMap, algebraMap_smul, map_smul]
      exact W.smul_mem c (monomial i z)
  have spans : W = ⊤ := by
    apply top_unique
    intro x hx
    clear hx
    obtain ⟨m,rfl⟩ := (A ⊔ B).mkQ_surjective x
    have hm : m ∈ Submodule.span K[T;T⁻¹] (Set.range s) := hs ▸ Submodule.mem_top
    have hp : ∀ p : K[T;T⁻¹], q (p • m) ∈ W := by
      induction hm using Submodule.span_induction with
      | mem m hm => obtain ⟨i,rfl⟩ := hm; exact scalar_monomial i
      | zero => intro scalar; simp
      | add x y hx hy ihx ihy =>
        intro p
        simpa only [smul_add, map_add] using W.add_mem (ihx p) (ihy p)
      | smul a x hx ih => intro p; simpa only [smul_smul] using ih (p * a)
    change q m ∈ W
    simpa only [one_smul] using hp 1
  exact Module.Finite.of_fg_top (spans ▸ Submodule.fg_span (Set.finite_range g))
end
end MaximalSeshadri.LaurentTails
end
end
end
end
section -- MOD 104: OAI.AlgebraicGeometry.Seshadri.Cohomology.LaurentCech
section
noncomputable section
section
namespace MaximalSeshadri.LaurentCech
noncomputable section
open LaurentPolynomial
open scoped LaurentPolynomial Polynomial
variable {K N P Q : Type*} [Field K]
  [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
  [Module K N] [Module K P] [Module K Q]
  [Module K[X] N] [Module K[X] P] [Module K[X] Q]
  [IsScalarTower K K[X] N] [IsScalarTower K K[X] Q]
theorem cokernel_finite [Module.Finite K[X] N]
    (f : N →ₗ[K[X]] Q) [IsLocalizedModule.Away (Polynomial.X : K[X]) f]
    (g : P →ₗ[K] Q)
    (inverse_coordinate : ∀ y : P,
      (Polynomial.X : K[X]) • g ((Polynomial.X : K[X]) • y) = g y)
    (opposite_denominators : ∀ x : Q, ∃ n : ℕ, ∃ y : P,
      ((Polynomial.X : K[X])^n) • g y = x) :
    Module.Finite K (Q ⧸ ((f.restrictScalars K).range ⊔ g.range)) := by
  let : Module K[T;T⁻¹] Q := IsLocalizedModule.module
    (.powers (Polynomial.X : K[X])) f
  let : IsScalarTower K[X] K[T;T⁻¹] Q :=
    IsLocalizedModule.isScalarTower_module (.powers (Polynomial.X : K[X])) f
  let : IsScalarTower K K[T;T⁻¹] Q := .of_algebraMap_smul (fun c x => by
    rw [← C_eq_algebraMap, ← Polynomial.toLaurent_C,
      ← algebraMap_eq_toLaurent, algebraMap_smul]
    exact algebraMap_smul K[X] c x)
  let : Module.Finite K[T;T⁻¹] Q :=
    Module.Finite.of_isLocalizedModule (.powers (Polynomial.X : K[X])) f
  have pos (n : ℕ) (x : Q) : (T (n : ℤ) : K[T;T⁻¹]) • x =
      ((Polynomial.X : K[X])^n) • x := by
    rw [← Polynomial.toLaurent_X_pow, ← algebraMap_eq_toLaurent, algebraMap_smul]
  have pos1 (x : Q) : (T 1 : K[T;T⁻¹]) • x = (Polynomial.X : K[X]) • x := by
    simpa only [Nat.cast_one, pow_one] using pos 1 x
  have cancel (n : ℕ) (x : Q) : (T (-(n : ℤ)) : K[T;T⁻¹]) •
      ((T (n : ℤ) : K[T;T⁻¹]) • x) = x := by
    rw [← mul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
  apply LaurentTails.quotient_finite (A := (f.restrictScalars K).range) (B := g.range)
  · rintro _ ⟨y,rfl⟩
    refine ⟨(Polynomial.X : K[X]) • y, ?_⟩
    change f ((Polynomial.X : K[X]) • y) = (T 1 : K[T;T⁻¹]) • f y
    rw [map_smul, pos1]
  · rintro _ ⟨y,rfl⟩
    refine ⟨(Polynomial.X : K[X]) • y, ?_⟩
    have h := congrArg (fun z : Q => (T (-1) : K[T;T⁻¹]) • z)
      (inverse_coordinate y)
    rw [← pos1] at h
    have hc (z : Q) : (T (-1) : K[T;T⁻¹]) • ((T 1 : K[T;T⁻¹]) • z) = z := by
      simpa only [Nat.cast_one] using cancel 1 z
    rw [hc] at h
    exact h
  · intro x
    obtain ⟨n,y,hy⟩ := (inferInstance : IsLocalizedModule.Away (Polynomial.X : K[X]) f).surj _ _ x
    refine ⟨n, y, ?_⟩
    change f y = (T (n : ℤ) : K[T;T⁻¹]) • x
    rw [pos]
    exact hy.symm
  · intro x
    obtain ⟨n,y,hy⟩ := opposite_denominators x
    refine ⟨n,y,?_⟩
    rw [← hy, ← pos n, cancel n]
end
end MaximalSeshadri.LaurentCech
end
end
end
end
section -- MOD 105: OAI.AlgebraicGeometry.Seshadri.Geometry.TwoChartFinite
section
noncomputable section
section
namespace MaximalSeshadri.Geometry.BaseSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial
variable {K : Type} [Field K] {U V W : Scheme.{0}} [IsAffine U] [IsAffine V]
theorem two_chart_cokernel_finite
    (kU : K →+* Γ(U,⊤)) (kV : K →+* Γ(V,⊤)) (kW : K →+* Γ(W,⊤))
    (a : W ⟶ U) (b : W ⟶ V) [IsOpenImmersion a] [IsOpenImmersion b]
    (hka : a.appTop.hom.comp kU = kW) (hkb : b.appTop.hom.comp kV = kW)
    (u : Γ(U,⊤)) (v : Γ(V,⊤))
    (ha : a.opensRange = U.basicOpen u) (hb : b.opensRange = V.basicOpen v)
    (huv : a.appTop u * b.appTop v = 1)
    (hu : (Polynomial.eval₂RingHom kU u).Finite)
    (L : LineBundle U) (P : LineBundle V) (N : W.Modules)
    (e : L.sheaf.restrict a ≅ N) (d : P.sheaf.restrict b ≅ N) :
    Module.Finite K (Sections kW N ⊤ ⧸
      ((chartMap kU kW a hka L.sheaf e).range ⊔
        (chartMap kV kW b hkb P.sheaf d).range)) := by
  let := polynomialModule kU u L.sheaf ⊤
  let := polynomialModule kV v P.sheaf ⊤
  let := polynomialModule kW (a.appTop u) N ⊤
  have := polynomialTower kU u L.sheaf ⊤
  have := polynomialTower kV v P.sheaf ⊤
  have := polynomialTower kW (a.appTop u) N ⊤
  have : Module.Finite K[X] (Sections kU L.sheaf ⊤) := polynomial_finite kU u L hu
  let F := chartPolynomialMap kU kW a hka L.sheaf e u
  let G := chartMap kV kW b hkb P.sheaf d
  have : IsLocalizedModule.Away (Polynomial.X : K[X]) F :=
    chartPolynomialMap_localize kU kW a hka L.sheaf e u ha
  have hInv (y : Sections kV P.sheaf ⊤) :
      (Polynomial.X : K[X]) • G ((Polynomial.X : K[X]) • y) = G y := by
    change (Polynomial.eval₂RingHom kW (a.appTop u)) Polynomial.X •
      G ((Polynomial.eval₂RingHom kV v) Polynomial.X • y) = G y
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [chartMap_smul, ← mul_smul, huv, one_smul]
  have hDen (x : OpenSections N ⊤) : ∃ n : ℕ, ∃ y : Sections kV P.sheaf ⊤,
      (Polynomial.X : K[X])^n • G y = x := by
    let : Module Γ(V,⊤) (OpenSections N ⊤) :=
      Module.compHom (OpenSections N ⊤) b.appTop.hom
    let G' := chartModuleMap P.sheaf b d
    have : IsLocalizedModule.Away v G' := chartModuleMap_localize P.sheaf b d v hb
    obtain ⟨n,y,hy⟩ := IsLocalizedModule.Away.surj G' v x
    refine ⟨n,y,?_⟩
    change (Polynomial.eval₂RingHom kW (a.appTop u)) (Polynomial.X^n) • G y = x
    simp only [map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    change b.appTop (v^n) • (x : OpenSections N ⊤) = G' y at hy
    change (a.appTop u)^n • (G' y : OpenSections N ⊤) = x
    rw [← hy, map_pow, ← mul_smul, ← mul_pow, huv, one_pow, one_smul]
  exact LaurentCech.cokernel_finite F G hInv hDen
end
end MaximalSeshadri.Geometry.BaseSections
end
end
end
end
section -- MOD 106: OAI.AlgebraicGeometry.Seshadri.Geometry.PencilCokernel
section
noncomputable section
section
namespace MaximalSeshadri.Geometry.BaseSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MaximalSeshadri.Projective MaximalSeshadri.Frames
variable {K : Type} [Field K] {X : Scheme.{0}}
public def twoBaseImage (k : K →+* Γ(X,⊤)) (M : X.Modules) (U V : X.Opens) :
    Submodule K (Sections k M (U ⊓ V)) :=
  (res k M (show U ⊓ V ≤ U from inf_le_left)).range ⊔
    (res k M (show U ⊓ V ≤ V from inf_le_right)).range
theorem finite_pencil_cokernel (k : K →+* Γ(X,⊤)) {M : X.Modules}
    (s : Bool → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (L : LineBundle X) :
    let U := SectionOpens.isoOpen (s false)
    let V := SectionOpens.isoOpen (s true)
    Module.Finite K (Sections k L.sheaf (U ⊓ V) ⧸ twoBaseImage k L.sheaf U V) := by
  intro U V
  let W := U ⊓ V
  let a := X.homOfLE (show W ≤ U from inf_le_left)
  let b := X.homOfLE (show W ≤ V from inf_le_right)
  let kU := U.ι.appTop.hom.comp k
  let kV := V.ι.appTop.hom.comp k
  let kW := W.ι.appTop.hom.comp k
  let u := coefficient (sectionFrame (s false)) (restrictSection U.ι (s true))
  let v := coefficient (sectionFrame (s true)) (restrictSection V.ι (s false))
  obtain ⟨hU,hu⟩ := finite_pencil_chart k s hs false
  obtain ⟨hV,hv⟩ := finite_pencil_chart k s hs true
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  have ha : a.opensRange = U.toScheme.basicOpen u := by
    rw [Scheme.opensRange_homOfLE, Scheme.Hom.preimage_inf]
    simp only [Scheme.Opens.ι_preimage_self, top_inf_eq]
    exact pencil_overlap_basic s false
  have hb : b.opensRange = V.toScheme.basicOpen v := by
    rw [Scheme.opensRange_homOfLE, Scheme.Hom.preimage_inf]
    simp only [Scheme.Opens.ι_preimage_self, inf_top_eq]
    exact pencil_overlap_basic s true
  let e := nestedRestriction L.sheaf (show W ≤ U from inf_le_left)
  let d := nestedRestriction L.sheaf (show W ≤ V from inf_le_right)
  let F := chartMap kU kW a (nestedBase k inf_le_left) (L.restrict U.ι).sheaf e
  let G := chartMap kV kW b (nestedBase k inf_le_right) (L.restrict V.ι).sheaf d
  let : Module.Finite K (Sections kW (L.sheaf.restrict W.ι) ⊤ ⧸ (F.range ⊔ G.range)) :=
    two_chart_cokernel_finite kU kV kW a b (nestedBase k inf_le_left)
      (nestedBase k inf_le_right) u v ha hb (pencil_overlap_reciprocal s) hu
      (L.restrict U.ι) (L.restrict V.ι) (L.sheaf.restrict W.ι) e d
  let E := chartTop k L.sheaf W
  have he : (F.range ⊔ G.range).map E.toLinearMap = twoBaseImage k L.sheaf U V := by
    rw [Submodule.map_sup]
    exact congrArg₂ (· ⊔ ·) (chartMap_range_coherent k L.sheaf inf_le_left)
      (chartMap_range_coherent k L.sheaf inf_le_right)
  let q := Submodule.Quotient.equiv (F.range ⊔ G.range)
    (twoBaseImage k L.sheaf U V) E he
  exact Module.Finite.of_surjective q.toLinearMap q.surjective
end
end MaximalSeshadri.Geometry.BaseSections
end
end
end
end
section -- MOD 107: OAI.AlgebraicGeometry.Seshadri.Cohomology.BaseCech
section
noncomputable section
section
namespace MaximalSeshadri.Geometry.BaseSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {K : Type} [Field K] {X : Scheme.{0}}
public def twoBaseCohomologyOne [IsNoetherian X] (k : K →+* Γ(X,⊤))
    (M : X.Modules) [M.IsQuasicoherent] (U V : X.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hc : U ⊔ V = ⊤) :
    letI := Module.compHom (cohomology M 1) k
    (Sections k M (U ⊓ V) ⧸ twoBaseImage k M U V) ≃ₗ[K] cohomology M 1 := by
  letI : Algebra K Γ(X,⊤) := k.toAlgebra
  letI := Module.compHom (cohomology M 1) k
  letI : IsScalarTower K Γ(X,⊤) (cohomology M 1) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  letI : Module K (OpenSections M (U ⊓ V)) := Module.compHom _ k
  letI : IsScalarTower K Γ(X,⊤) (OpenSections M (U ⊓ V)) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  let baseImage : Submodule K (OpenSections M (U ⊓ V)) := twoBaseImage k M U V
  have he : baseImage = (twoChartImage M U V).restrictScalars K := by
    apply Submodule.ext
    intro x
    have baseMem := Submodule.mem_sup (R := K) (M := Sections k M (U ⊓ V))
      (p := (res k M (show U ⊓ V ≤ U from inf_le_left)).range)
      (p' := (res k M (show U ⊓ V ≤ V from inf_le_right)).range) (x := x)
    have chartMem := Submodule.mem_sup (R := Γ(X,⊤)) (M := OpenSections M (U ⊓ V))
      (p := (openRestriction M (show U ⊓ V ≤ U from inf_le_left)).range)
      (p' := (openRestriction M (show U ⊓ V ≤ V from inf_le_right)).range) (x := x)
    exact baseMem.trans chartMem.symm
  let E := Submodule.Quotient.restrictScalarsEquiv K (twoChartImage M U V)
  let F := (twoAffineCohomologyOne M U V hU hV hc).restrictScalars K
  exact (Submodule.quotEquivOfEq _ _ he).trans (E.trans F)
end
end MaximalSeshadri.Geometry.BaseSections
end
end
end
end
section -- MOD 108: OAI.AlgebraicGeometry.Seshadri.Cohomology.CurveH1Finite
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Projective MaximalSeshadri.Frames BaseSections
variable {K : Type} [Field K] {X : Scheme.{0}} [IsNoetherian X]
theorem finite_pencil_H1_finite (k : K →+* Γ(X,⊤)) {M : X.Modules}
    (s : Bool → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (L : LineBundle X) :
    letI := Module.compHom (cohomology L.sheaf 1) k
    Module.Finite K (cohomology L.sheaf 1) := by
  let U := SectionOpens.isoOpen (s false)
  let V := SectionOpens.isoOpen (s true)
  obtain ⟨hU,_⟩ := finite_pencil_chart k s hs false
  obtain ⟨hV,_⟩ := finite_pencil_chart k s hs true
  have hc : U ⊔ V = ⊤ := by
    apply top_unique
    intro x hx
    have : x ∈ ⨆ i, SectionOpens.isoOpen (s i) := hs ▸ hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp this
    cases i with
    | false => exact Or.inl hi
    | true => exact Or.inr hi
  let := Module.compHom (cohomology L.sheaf 1) k
  let := finite_pencil_cokernel k s hs L
  let e := twoBaseCohomologyOne k L.sheaf U V hU hV hc
  exact Module.Finite.of_surjective e.toLinearMap e.surjective
theorem projective_curve_H1_finite {σ : Type} [Fintype σ] [Infinite K]
    [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {M : X.Modules}
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism
      (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s hs)]
    (L : LineBundle X) :
    letI := Module.compHom (cohomology L.sheaf 1)
      (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
    Module.Finite K (cohomology L.sheaf 1) := by
  obtain ⟨t,ht,hf⟩ := projective_curve_finite_pencil p hd s hs
  let := hf
  exact finite_pencil_H1_finite _ t ht L
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 109: OAI.AlgebraicGeometry.Seshadri.Cohomology.ProjectiveCurveCohomology
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Projective MaximalSeshadri.Frames
variable {K σ : Type} [Field K] [Infinite K] [Fintype σ]
    {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
theorem projective_curve_cohomology_finite
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {M : X.Modules}
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism
      (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s hs)]
    (L : LineBundle X) (n : ℕ) :
    letI := Module.compHom (cohomology L.sheaf n)
      (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
    Module.Finite K (cohomology L.sheaf n) := by
  cases n with
  | zero => exact projective_curve_H0_finite p hd s hs L
  | succ n => cases n with
    | zero => exact projective_curve_H1_finite p hd s hs L
    | succ n =>
      let := Module.compHom (cohomology L.sheaf (n+2))
        (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
      have : L.sheaf.IsQuasicoherent := L.quasicoherent
      have : Subsingleton (cohomology L.sheaf (n+2)) := ⟨fun x y =>
        (projective_curve_ext_zero p hd s hs L.sheaf n x).trans
          (projective_curve_ext_zero p hd s hs L.sheaf n y).symm⟩
      infer_instance
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 110: OAI.AlgebraicGeometry.Seshadri.Divisors.CartierSection
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Frames
variable {X Y : Scheme}
lemma LineBundle.restrict_sections_injective [IsIntegral X] (L : LineBundle X)
    (f : Y ⟶ X) [IsOpenImmersion f] [Nonempty Y] :
    Function.Injective (fun s : GlobalSections X L.sheaf =>
      (Scheme.Modules.restrictFunctor f).map s) := by
  intro s t h
  let U : X.Opens := f ''ᵁ ⊤
  have : Nonempty U := by
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact ⟨⟨f y, y, Set.mem_univ y, rfl⟩⟩
  apply L.section_restriction_injective U
  have he := congrArg (fun s : (structureSheaf X).restrict f ⟶ L.sheaf.restrict f =>
    s.app ⊤ (1 : Γ(X, U))) h
  exact he
lemma LineBundle.restricted_coefficient_injective [IsIntegral X] (L : LineBundle X)
    (f : Y ⟶ X) [IsOpenImmersion f] [Nonempty Y]
    (e : L.sheaf.restrict f ≅ O Y) :
    Function.Injective (fun s : GlobalSections X L.sheaf => coefficient e (restrictSection f s)) := by
  intro s t h
  apply L.restrict_sections_injective f
  let u : (structureSheaf X).restrict f ≅ structureSheaf Y :=
    Scheme.Modules.restrictUnitIso f
  apply (cancel_epi u.inv).mp
  exact coefficient_injective e h
lemma LineBundle.section_coefficient_regular [IsIntegral X] (L : LineBundle X)
    (s : GlobalSections X L.sheaf) (hs : s ≠ 0)
    (U : X.affineOpens) [Nonempty U.1]
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    IsRegular (U.1.topIso.hom (coefficient e (restrictSection U.1.ι s))) := by
  apply isRegular_iff_ne_zero.mpr
  intro h
  apply hs
  apply L.restricted_coefficient_injective U.1.ι e
  have he := (ConcreteCategory.bijective_of_isIso U.1.topIso.hom).injective
  apply he
  change U.1.topIso.hom (coefficient e (restrictSection U.1.ι s)) =
    U.1.topIso.hom (coefficient e (restrictSection U.1.ι (0 : O X ⟶ L.sheaf)))
  exact h.trans (by rw [restrictSection_zero, coefficient_zero, map_zero])
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Geometry
variable {K σ : Type} [Field K] [Fintype σ] {X : Scheme}
theorem sectionIdeal_effective_cartier [IsIntegral X] (L : LineBundle X)
    (k : K →+* Γ(X, ⊤)) (s : σ → (O X ⟶ L.sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (v : σ → K)
    (hv : sectionCombination k s v ≠ 0) :
    InvertiblePullbackIdeal (sectionIdeal k s hs v) (𝟙 X) := by
  apply MaximalSeshadri.InvertibleLocal.invertible_of_affine_equations
  intro x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hs.ge (Set.mem_univ x))
  obtain ⟨_, ⟨U,hUa,rfl⟩,hxU,hU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hi (SectionOpens.isoOpen (s i)).isOpen
  let A : X.affineOpens := ⟨U,hUa⟩
  let : Nonempty U := ⟨⟨x,hxU⟩⟩
  let e := sectionFrameOn (s i) U hU
  exact ⟨A,hxU,_,L.section_coefficient_regular _ hv A e,
    sectionIdeal_on k s hs v A i hU⟩
lemma idealSheaf_mem_support_of_prime (J : X.IdealSheafData)
    (U : X.affineOpens) (p : X) (hpU : p ∈ U.1)
    (hJ : J.ideal U ≤ (U.2.isoSpec.hom ⟨p,hpU⟩).asIdeal) : p ∈ J.support := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hpU]
  have hmem : U.2.isoSpec.hom ⟨p,hpU⟩ ∈ PrimeSpectrum.zeroLocus (J.ideal U) := hJ
  rw [← U.2.fromSpec_preimage_zeroLocus] at hmem
  have he : U.2.fromSpec (U.2.isoSpec.hom ⟨p,hpU⟩) = p := by
    change (U.2.isoSpec.hom ≫ U.2.fromSpec) ⟨p,hpU⟩ = p
    rw [U.2.isoSpec_hom_fromSpec]
    rfl
  change U.2.fromSpec (U.2.isoSpec.hom ⟨p,hpU⟩) ∈ X.zeroLocus (U := U.1) (J.ideal U) at hmem
  rwa [he] at hmem
end
end MaximalSeshadri.Projective
end
section
end
end
end
end
section -- MOD 111: OAI.AlgebraicGeometry.Seshadri.Sheaves.SupportedSheaf
section
noncomputable section
section
namespace MaximalSeshadri.FiniteSupport
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
variable {X : TopCat.{0}}
lemma sections_subsingleton_of_stalks (F : X.Sheaf AddCommGrpCat.{0})
    (U : Opens X) (h : ∀ x ∈ U, Subsingleton (F.presheaf.stalk x)) :
    Subsingleton (F.obj.obj (op U)) := by
  constructor
  intro s t
  apply TopCat.Presheaf.section_ext F U s t
  intro x hx
  let := h x hx
  exact Subsingleton.elim _ _
lemma finite_closed_support_restriction_surjective
    (F : X.Sheaf AddCommGrpCat.{0}) (S : Set X) (hfin : S.Finite)
    (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hsupp : ∀ x ∉ S, Subsingleton (F.presheaf.stalk x))
    {U V : Opens X} (i : V ⟶ U) : Function.Surjective (F.obj.map i.op) := by
  classical
  intro s
  have hcS : IsClosed (S ∩ V) := by
    rw [← Set.biUnion_of_singleton (S ∩ (V : Set X))]
    exact (hfin.subset Set.inter_subset_left).isClosed_biUnion
      (fun x hx => hclosed x hx.1)
  let W : Opens X := U ⊓ ⟨(S ∩ V)ᶜ,hcS.isOpen_compl⟩
  let D : Bool → Opens X := fun b => if b then V else W
  let e : ∀ b, D b ⟶ U := fun b => homOfLE (by
    cases b
    · exact inf_le_left
    · exact i.le)
  have hcover : U ≤ ⨆ b, D b := by
    intro x hx
    by_cases hv : x ∈ V
    · exact Opens.mem_iSup.mpr ⟨true,hv⟩
    · exact Opens.mem_iSup.mpr ⟨false,hx,fun h => hv h.2⟩
  let t : ∀ b, F.obj.obj (op (D b)) := fun b => match b with
    | true => s
    | false => 0
  have hz : ∀ b c, b ≠ c → Subsingleton (F.obj.obj (op (D b ⊓ D c))) := by
    intro b c hbc
    apply sections_subsingleton_of_stalks
    intro x hx
    apply hsupp
    intro hs
    cases b <;> cases c
    · exact hbc rfl
    · exact hx.1.2 ⟨hs,hx.2⟩
    · exact hx.2.2 ⟨hs,hx.1⟩
    · exact hbc rfl
  have hcomp : TopCat.Presheaf.IsCompatible F.obj D t := by
    intro b c
    by_cases he : b = c
    · subst c; rfl
    · let := hz b c he
      exact Subsingleton.elim _ _
  obtain ⟨a,ha,_⟩ := F.existsUnique_gluing' D U e hcover t hcomp
  exact ⟨a,ha true⟩
lemma finite_closed_support_flasque (F : X.Sheaf AddCommGrpCat.{0})
    (S : Set X) (hfin : S.Finite)
    (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hsupp : ∀ x ∉ S, Subsingleton (F.presheaf.stalk x)) : F.IsFlasque where
  epi i := (AddCommGrpCat.epi_iff_surjective _).mpr
    (finite_closed_support_restriction_surjective F S hfin hclosed hsupp i.unop)
lemma finite_closed_support_global_germ_surjective
    (F : X.Sheaf AddCommGrpCat.{0}) (S : Set X) (hfin : S.Finite)
    (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hsupp : ∀ x ∉ S, Subsingleton (F.presheaf.stalk x)) (x : X) :
    Function.Surjective (F.presheaf.germ ⊤ x trivial) := by
  intro z
  obtain ⟨U,hx,s,hs⟩ := F.presheaf.exists_germ_eq z
  obtain ⟨t,ht⟩ := finite_closed_support_restriction_surjective F S hfin hclosed hsupp
    (homOfLE (le_top : U ≤ ⊤)) s
  refine ⟨t,?_⟩
  rw [← hs, ← ht, TopCat.Presheaf.germ_res_apply]
end
end MaximalSeshadri.FiniteSupport
end
end
end
end
section -- MOD 112: OAI.AlgebraicGeometry.Seshadri.Divisors.SectionCokernel
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MaximalSeshadri.Frames MaximalSeshadri.SectionOpens
variable {X : Scheme.{0}}
lemma cokernel_stalk_subsingleton {M N : X.Modules} (s : M ⟶ N) (x : X)
    (hx : x ∈ isoOpen s) :
    Subsingleton ((cokernel s).presheaf.stalk x) := by
  let F := SheafOfModules.toSheaf X.ringCatSheaf ⋙
    TopCat.Sheaf.forget AddCommGrpCat X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat x
  let : F.PreservesZeroMorphisms := by
    constructor
    intro M N
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map (0 : M ⟶ N)).hom = 0
    rw [Functor.map_zero]
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map 0 = 0
    exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map_zero _ _
  let : PreservesColimitsOfSize.{0,0} F := by
    refine @comp_preservesColimits _ _ _ _ _ _ _ _ ?_ ?_
    · exact ModuleSheafExact.toSheafPreservesColimits X.ringCatSheaf
    · exact inferInstanceAs (PreservesColimitsOfSize.{0,0}
        (TopCat.Sheaf.forget AddCommGrpCat.{0} (X : TopCat) ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x))
  obtain ⟨U,hx,hU⟩ := (mem_isoOpen_iff s x).mp hx
  let := hU
  let : IsIso (F.map s) := stalk_isIso_of_restrict s U.ι ⟨x,hx⟩
  have hz : IsZero (F.obj (cokernel s)) :=
    (isZero_cokernel_of_epi (F.map s)).of_iso (PreservesCokernel.iso F s)
  exact AddCommGrpCat.subsingleton_of_isZero hz
lemma LineBundle.isoOpen_ne_bot [IsIntegral X] (L : LineBundle X)
    (s : O X ⟶ L.sheaf) (hs : s ≠ 0) : isoOpen s ≠ ⊥ := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨V,hx,⟨e⟩⟩ := L.locallyRankOne x
  let : Nonempty V := ⟨⟨x,hx⟩⟩
  have hc : coefficient e (restrictSection V.ι s) ≠ 0 := by
    intro h
    apply hs
    apply L.restricted_coefficient_injective V.ι e
    change coefficient e (restrictSection V.ι s) =
      coefficient e (restrictSection V.ι (0 : O X ⟶ L.sheaf))
    rw [restrictSection_zero]
    exact h.trans (coefficient_zero e).symm
  intro hz
  have he := preimage_isoOpen s V.ι e
  rw [hz] at he
  have hb : V.toScheme.basicOpen (coefficient e (restrictSection V.ι s)) = ⊥ := by
    simpa only [Scheme.Hom.preimage_bot] using he.symm
  exact hc (eq_zero_of_basicOpen_eq_bot _ hb)
lemma LineBundle.cokernel_support_finite [IsIntegral X] [IsNoetherian X]
    (hd : topologicalKrullDim X ≤ 1) (L : LineBundle X)
    (s : O X ⟶ L.sheaf) (hs : s ≠ 0) :
    ((isoOpen s : Set X)ᶜ).Finite := by
  apply proper_closed_finite_of_dimension_one hd (isoOpen s).isOpen.isClosed_compl
  intro he
  have hb : isoOpen s = ⊥ := by
    apply SetLike.coe_injective
    simpa using he
  exact L.isoOpen_ne_bot s hs hb
theorem LineBundle.cokernel_flasque [IsIntegral X] [IsNoetherian X]
    (hd : topologicalKrullDim X ≤ 1) (L : LineBundle X)
    (s : O X ⟶ L.sheaf) (hs : s ≠ 0) :
    TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj (cokernel s)) := by
  let S : Set X := (isoOpen s : Set X)ᶜ
  have hfin : S.Finite := L.cokernel_support_finite hd s hs
  have hclosed : ∀ x ∈ S, IsClosed ({x} : Set X) := by
    intro x hx
    have hc : closure ({x} : Set X) ⊆ S :=
      closure_minimal (Set.singleton_subset_iff.mpr hx) (isoOpen s).isOpen.isClosed_compl
    have hsub : (closure ({x} : Set X)).Subsingleton := by
      apply proper_irreducible_closed_subsingleton hd isClosed_closure
        isIrreducible_singleton.closure
      intro he
      have hb : S = Set.univ := Set.eq_univ_of_univ_subset (he ▸ hc)
      exact L.isoOpen_ne_bot s hs (SetLike.coe_injective (by simpa [S] using hb))
    have he : closure ({x} : Set X) = {x} := by
      apply Set.Subset.antisymm
      · intro y hy
        exact hsub hy (subset_closure (Set.mem_singleton x))
      · exact subset_closure
    exact he ▸ isClosed_closure
  apply FiniteSupport.finite_closed_support_flasque _ S hfin hclosed
  intro x hx
  apply cokernel_stalk_subsingleton s x
  exact not_not.mp hx
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 113: OAI.AlgebraicGeometry.Seshadri.Divisors.SectionMono
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
variable {X : Scheme} [IsIntegral X]
theorem LineBundle.noZeroSMulDivisors (L : LineBundle X)
    (U : X.Opens) [Nonempty U] : NoZeroSMulDivisors Γ(X, U) Γ(L.sheaf, U) where
  eq_zero_or_eq_zero_of_smul_eq_zero {a m} h := by
    obtain ⟨x, hx⟩ := ‹Nonempty U›
    obtain ⟨T, hxT, ⟨e⟩⟩ := L.locallyRankOne x
    let V : T.toScheme.Opens := T.ι ⁻¹ᵁ U
    have : Nonempty V := ⟨⟨⟨x, hxT⟩, hx⟩⟩
    have : Nonempty T := ⟨⟨x, hxT⟩⟩
    let W : X.Opens := T.ι ''ᵁ V
    have : Nonempty W := ⟨⟨x, ⟨x, hxT⟩, hx, rfl⟩⟩
    let i : W ⟶ U := homOfLE (T.ι.image_preimage_le U)
    let ar : Γ(X, W) := X.presheaf.map i.op a
    let mr : Γ(L.sheaf, W) := L.sheaf.presheaf.map i.op m
    have hr : ar • mr = 0 := by
      have hh := congrArg (fun z => L.sheaf.presheaf.map i.op z) h
      simpa only [L.sheaf.map_smul, map_zero] using hh
    let ar' : Γ(T.toScheme, V) := (T.ι.appIso V).hom ar
    let mr' : Γ(L.sheaf.restrict T.ι, V) := (L.sheaf.restrictAppIso T.ι V).inv mr
    let cr : Γ(T.toScheme, V) := e.hom.app V mr'
    have hr' : ar' • mr' = 0 := by
      rw [← Scheme.Modules.smul_restrictAppIso_inv_apply]
      simp only [hr, map_zero]
    have hmul : ar' * cr = 0 := by
      have hh := e.hom.app_smul (r := ar') (x := mr')
      change e.hom.app V (ar' • mr') = ar' * cr at hh
      rw [hr', map_zero] at hh
      exact hh.symm
    rcases mul_eq_zero.mp hmul with ha | hm
    · left
      apply map_injective_of_isIntegral X i
      have hinj := (ConcreteCategory.bijective_of_isIso (T.ι.appIso V).hom).injective
      apply hinj
      simpa only [map_zero] using ha
    · right
      apply L.restriction_injective i
      have hinj := (ConcreteCategory.bijective_of_isIso
        (((Scheme.Modules.toPresheaf T.toScheme).mapIso e).app (Opposite.op V)).hom).injective
      apply (ConcreteCategory.bijective_of_isIso (L.sheaf.restrictAppIso T.ι V).inv).injective
      apply hinj
      change cr = e.hom.app V ((L.sheaf.restrictAppIso T.ι V).inv
        (L.sheaf.presheaf.map i.op 0))
      simp only [map_zero]
      exact hm
theorem LineBundle.mono_section (L : LineBundle X)
    (s : GlobalSections X L.sheaf) (hs : s ≠ 0) : Mono s := by
  have hmono : Mono s.val := by
    apply PresheafOfModules.mono_of_injective
    intro U
    by_cases hU : Nonempty U.unop
    · let := hU
      let := L.noZeroSMulDivisors U.unop
      intro a b hab
      change Γ(X, U.unop) at a b
      have hc : s.app U.unop (1 : Γ(X, U.unop)) ≠ 0 := by
        intro h
        apply hs
        apply L.section_restriction_injective U.unop
        exact h
      have hscalar (a : Γ(X, U.unop)) : s.app U.unop a =
          a • s.app U.unop (1 : Γ(X, U.unop)) := by
        have hh := s.app_smul (r := a) (x := (1 : Γ(X, U.unop)))
        change s.app U.unop (a * 1 : Γ(X, U.unop)) = _ at hh
        simpa only [mul_one] using hh
      have heq : s.app U.unop a = s.app U.unop b := hab
      rw [hscalar a, hscalar b] at heq
      exact (smul_left_injective Γ(X, U.unop) hc) heq
    · have he : U.unop = ⊥ := by
        apply Opens.ext
        ext x
        exact ⟨fun hx => (hU ⟨⟨x, hx⟩⟩).elim, fun h => h.elim⟩
      have : Subsingleton Γ(X, U.unop) := by rw [he]; infer_instance
      intro a b _
      change Γ(X, U.unop) at a b
      exact Subsingleton.elim a b
  exact (SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map hmono
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 114: OAI.AlgebraicGeometry.Seshadri.Intersection.EulerExact
section
noncomputable section
section
namespace MaximalSeshadri.Cohomology
noncomputable section
open CategoryTheory CategoryTheory.Abelian
public def alternatingTrunc (a : ℕ → ℤ) (d : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (d+1), (-1 : ℤ)^i * a i
lemma alternatingTrunc_succ (a : ℕ → ℤ) (d : ℕ) :
    alternatingTrunc a (d+1) = alternatingTrunc a d + (-1 : ℤ)^(d+1) * a (d+1) := by
  exact Finset.sum_range_succ _ _
lemma alternating_rank_identity (a b c f g h : ℕ → ℤ)
    (hB : ∀ n, b n = f n + g n) (hC : ∀ n, c n = g n + h n)
    (hA0 : a 0 = f 0) (hA : ∀ n, a (n+1) = h n + f (n+1)) (d : ℕ) :
    alternatingTrunc b d - alternatingTrunc a d - alternatingTrunc c d =
      (-1 : ℤ)^(d+1) * h d := by
  induction d with
  | zero => simp [alternatingTrunc, hB, hC, hA0]
  | succ d ih =>
    simp only [alternatingTrunc_succ]
    calc
      _ = (alternatingTrunc b d - alternatingTrunc a d - alternatingTrunc c d) +
          (-1 : ℤ)^(d+1) * (b (d+1) - a (d+1) - c (d+1)) := by ring
      _ = _ := by rw [ih, hB, hC, hA, pow_succ _ (d+1)]; ring
lemma finrank_middle_of_exact {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (hfg : Function.Exact f g) :
    Module.finrank K V = Module.finrank K f.range + Module.finrank K g.range := by
  have hh := LinearMap.finrank_range_add_finrank_ker g
  rw [hfg.linearMap_ker_eq] at hh
  omega
universe w v u t
variable {K : Type t} [Field K] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear K C] [HasExt.{w} C]
public def extEuler (E M : C) (d : ℕ) : ℤ :=
  alternatingTrunc (fun n => Module.finrank K (Ext E M n)) d
variable (E : C) {S : ShortComplex C} (hS : S.ShortExact)
public def cohomologyMap₁ (n : ℕ) : Ext E S.X₁ n →ₗ[K] Ext E S.X₂ n :=
  (Ext.mk₀ S.f).postcompOfLinear K E (add_zero n)
public def cohomologyMap₂ (n : ℕ) : Ext E S.X₂ n →ₗ[K] Ext E S.X₃ n :=
  (Ext.mk₀ S.g).postcompOfLinear K E (add_zero n)
public def cohomologyBoundary (n : ℕ) : Ext E S.X₃ n →ₗ[K] Ext E S.X₁ (n+1) :=
  hS.extClass.postcompOfLinear K E rfl
include hS in
lemma cohomology_exact₂ (n : ℕ) :
    Function.Exact (cohomologyMap₁ (K := K) E (S := S) n)
      (cohomologyMap₂ (K := K) E (S := S) n) := by
  intro x
  constructor
  · exact Ext.covariant_sequence_exact₂ E hS x
  · rintro ⟨y, rfl⟩
    change (y.comp (Ext.mk₀ S.f) (add_zero n)).comp (Ext.mk₀ S.g) (add_zero n) = 0
    simp [Ext.mk₀_comp_mk₀]
lemma cohomology_exact₃ (n : ℕ) :
    Function.Exact (cohomologyMap₂ (K := K) E (S := S) n)
      (cohomologyBoundary (K := K) E hS n) := by
  intro x
  constructor
  · exact Ext.covariant_sequence_exact₃ E hS x rfl
  · rintro ⟨y, rfl⟩
    change (y.comp (Ext.mk₀ S.g) (add_zero n)).comp hS.extClass rfl = 0
    rw [Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
lemma cohomology_exact₁ (n : ℕ) :
    Function.Exact (cohomologyBoundary (K := K) E hS n)
      (cohomologyMap₁ (K := K) E (S := S) (n+1)) := by
  intro x
  constructor
  · exact fun hx => Ext.covariant_sequence_exact₁ E hS x hx rfl
  · rintro ⟨y, rfl⟩
    change (y.comp hS.extClass rfl).comp (Ext.mk₀ S.f) (add_zero (n+1)) = 0
    rw [Ext.comp_assoc_of_third_deg_zero, hS.extClass_comp, Ext.comp_zero]
theorem extEuler_add_of_boundary_zero (d : ℕ)
    (hfinite₁ : ∀ n ≤ d, FiniteDimensional K (Ext E S.X₁ n))
    (hfinite₂ : ∀ n ≤ d, FiniteDimensional K (Ext E S.X₂ n))
    (hfinite₃ : ∀ n ≤ d, FiniteDimensional K (Ext E S.X₃ n))
    (hvan : cohomologyBoundary (K := K) E hS d = 0) :
    extEuler (K := K) E S.X₂ d =
      extEuler (K := K) E S.X₁ d + extEuler (K := K) E S.X₃ d := by
  classical
  let a (n : ℕ) : ℤ := Module.finrank K (Ext E S.X₁ n)
  let b (n : ℕ) : ℤ := Module.finrank K (Ext E S.X₂ n)
  let c (n : ℕ) : ℤ := Module.finrank K (Ext E S.X₃ n)
  let f (n : ℕ) : ℤ := Module.finrank K (cohomologyMap₁ (K := K) E (S := S) n).range
  let g (n : ℕ) : ℤ := Module.finrank K (cohomologyMap₂ (K := K) E (S := S) n).range
  let h (n : ℕ) : ℤ := Module.finrank K (cohomologyBoundary (K := K) E hS n).range
  have hB (n : ℕ) (hn : n ≤ d) : b n = f n + g n := by
    let := hfinite₂ n hn
    dsimp only [b, f, g]
    exact_mod_cast finrank_middle_of_exact _ _ (cohomology_exact₂ (K := K) E hS n)
  have hC (n : ℕ) (hn : n ≤ d) : c n = g n + h n := by
    let := hfinite₃ n hn
    dsimp only [c, g, h]
    exact_mod_cast finrank_middle_of_exact _ _ (cohomology_exact₃ (K := K) E hS n)
  have hA0 : a 0 = f 0 := by
    have : Mono S.f := hS.mono_f
    dsimp only [a, f]
    exact_mod_cast (LinearMap.finrank_range_of_inj
      (f := cohomologyMap₁ (K := K) E (S := S) 0)
      (Ext.postcomp_mk₀_injective_of_mono E S.f)).symm
  have hA (n : ℕ) (hn : n+1 ≤ d) : a (n+1) = h n + f (n+1) := by
    let := hfinite₁ (n+1) hn
    dsimp only [a, h, f]
    exact_mod_cast finrank_middle_of_exact _ _ (cohomology_exact₁ (K := K) E hS n)
  have hind (n : ℕ) (hn : n ≤ d) :
      alternatingTrunc b n - alternatingTrunc a n - alternatingTrunc c n =
        (-1 : ℤ)^(n+1) * h n := by
    induction n with
    | zero => simp [alternatingTrunc, hB 0 hn, hC 0 hn, hA0]
    | succ n ih =>
      have hi := ih (by omega)
      simp only [alternatingTrunc_succ]
      calc
        _ = (alternatingTrunc b n - alternatingTrunc a n - alternatingTrunc c n) +
          (-1 : ℤ)^(n+1) * (b (n+1) - a (n+1) - c (n+1)) := by ring
        _ = _ := by rw [hi, hB (n+1) hn, hC (n+1) hn, hA n hn, pow_succ _ (n+1)]; ring
  have hd : h d = 0 := by
    dsimp only [h]
    rw [hvan, LinearMap.range_zero]
    rw [finrank_bot]
    rfl
  have hh := hind d le_rfl
  rw [hd, mul_zero] at hh
  change alternatingTrunc b d = alternatingTrunc a d + alternatingTrunc c d
  omega
include hS in
theorem extEuler_add (d : ℕ)
    (hfinite₁ : ∀ n ≤ d, FiniteDimensional K (Ext E S.X₁ n))
    (hfinite₂ : ∀ n ≤ d, FiniteDimensional K (Ext E S.X₂ n))
    (hfinite₃ : ∀ n ≤ d, FiniteDimensional K (Ext E S.X₃ n))
    [Subsingleton (Ext E S.X₁ (d+1))] :
    extEuler (K := K) E S.X₂ d =
      extEuler (K := K) E S.X₁ d + extEuler (K := K) E S.X₃ d :=
  extEuler_add_of_boundary_zero E hS d hfinite₁ hfinite₂ hfinite₃ (Subsingleton.elim _ _)
end
end MaximalSeshadri.Cohomology
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry
open scoped AlgebraicGeometry
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
public abbrev sheafComplexLinear : Linear ℂ X.Modules where
  homModule M N := Module.compHom _ (baseScalars f)
  smul_comp M N P r g h := by
    change ((baseScalars f r) • g) ≫ h = (baseScalars f r) • (g ≫ h)
    exact Linear.smul_comp _ _ _ _ _ _
  comp_smul M N P g r h := by
    change g ≫ ((baseScalars f r) • h) = (baseScalars f r) • (g ≫ h)
    exact Linear.comp_smul _ _ _ _ _ _
public abbrev complexExtModule (M : X.Modules) (n : ℕ) : Module ℂ (cohomology M n) :=
  letI := sheafComplexLinear f
  inferInstance
lemma complexExtModule_eq (M : X.Modules) (n : ℕ) :
    complexExtModule f M n = Module.compHom (cohomology M n) (baseScalars f) := by
  apply Module.ext'
  intro r x
  let := sheafComplexLinear f
  change r • x = (baseScalars f r) • x
  rw [Ext.smul_eq_comp_mk₀ (R := ℂ), Ext.smul_eq_comp_mk₀ (R := Γ(X, ⊤))]
  rfl
lemma eulerCharacteristic_eq_extEuler (M : X.Modules) (d : ℕ) :
    eulerCharacteristic f d M =
      letI := sheafComplexLinear f
      Cohomology.extEuler (K := ℂ) (structureSheaf X) M d := by
  unfold eulerCharacteristic Cohomology.extEuler Cohomology.alternatingTrunc
  apply Finset.sum_congr rfl
  intro n hn
  have hh := complexExtModule_eq f M n
  unfold cohomologyDimension
  rw [← hh]
theorem eulerCharacteristic_add {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (d : ℕ)
    (hfinite₁ : ∀ n ≤ d, letI := Module.compHom (cohomology S.X₁ n) (baseScalars f)
      FiniteDimensional ℂ (cohomology S.X₁ n))
    (hfinite₂ : ∀ n ≤ d, letI := Module.compHom (cohomology S.X₂ n) (baseScalars f)
      FiniteDimensional ℂ (cohomology S.X₂ n))
    (hfinite₃ : ∀ n ≤ d, letI := Module.compHom (cohomology S.X₃ n) (baseScalars f)
      FiniteDimensional ℂ (cohomology S.X₃ n))
    [Subsingleton (cohomology S.X₁ (d+1))] :
    eulerCharacteristic f d S.X₂ =
      eulerCharacteristic f d S.X₁ + eulerCharacteristic f d S.X₃ := by
  let := sheafComplexLinear f
  rw [eulerCharacteristic_eq_extEuler, eulerCharacteristic_eq_extEuler,
    eulerCharacteristic_eq_extEuler]
  apply Cohomology.extEuler_add (K := ℂ) (structureSheaf X) hS d
  · intro n hn
    have hh := complexExtModule_eq f S.X₁ n
    change @FiniteDimensional ℂ (cohomology S.X₁ n) _ _ (complexExtModule f S.X₁ n)
    rw [hh]
    exact hfinite₁ n hn
  · intro n hn
    have hh := complexExtModule_eq f S.X₂ n
    change @FiniteDimensional ℂ (cohomology S.X₂ n) _ _ (complexExtModule f S.X₂ n)
    rw [hh]
    exact hfinite₂ n hn
  · intro n hn
    have hh := complexExtModule_eq f S.X₃ n
    change @FiniteDimensional ℂ (cohomology S.X₃ n) _ _ (complexExtModule f S.X₃ n)
    rw [hh]
    exact hfinite₃ n hn
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 115: OAI.AlgebraicGeometry.Seshadri.Geometry.FiniteScheme
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {K : Type} [Field K] {X Y : Scheme}
lemma proper_finite_scheme_isFinite (f : X ⟶ Y) [IsProper f] [Finite X] : IsFinite f := by
  let : LocallyQuasiFinite f := .of_finite_preimage_singleton f (fun _ => Set.toFinite _)
  exact .of_isProper_of_locallyQuasiFinite f
lemma proper_finite_scheme_isAffine (f : X ⟶ Spec (CommRingCat.of K))
    [IsProper f] [Finite X] : IsAffine X := by
  let : IsFinite f := proper_finite_scheme_isFinite f
  exact isAffine_of_isAffineHom f
lemma proper_finite_functions (f : X ⟶ Spec (CommRingCat.of K))
    [IsProper f] [Finite X] :
    let _ : Algebra K Γ(X,⊤) :=
      (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
    FiniteDimensional K Γ(X,⊤) := by
  let : IsFinite f := proper_finite_scheme_isFinite f
  dsimp only
  exact f.finite_appTop.comp (RingHom.Finite.of_surjective
    (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom (by
      exact (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.surjective))
lemma proper_finite_germ_surjective (f : X ⟶ Spec (CommRingCat.of K))
    [IsProper f] [Finite X] (x : X) :
    Function.Surjective (X.presheaf.germ ⊤ x trivial) := by
  let : IsAffine X := proper_finite_scheme_isAffine f
  let : Algebra K Γ(X,⊤) :=
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
  let : FiniteDimensional K Γ(X,⊤) := proper_finite_functions f
  let : IsArtinianRing Γ(X,⊤) := IsArtinianRing.of_finite K Γ(X,⊤)
  let : Algebra Γ(X,⊤) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x,trivial⟩ : (⊤ : X.Opens))
  let : IsLocalization.AtPrime (X.presheaf.stalk x)
      ((isAffineOpen_top X).primeIdealOf ⟨x,trivial⟩).asIdeal :=
    (isAffineOpen_top X).isLocalization_stalk ⟨x,trivial⟩
  exact IsArtinianRing.localization_surjective
    ((isAffineOpen_top X).primeIdealOf ⟨x,trivial⟩).asIdeal.primeCompl (X.presheaf.stalk x)
theorem proper_finite_stalk_finrank_le (f : X ⟶ Spec (CommRingCat.of K))
    [IsProper f] [Finite X] (x : X) :
    let _ : Algebra K Γ(X,⊤) :=
      (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
    let _ : Algebra Γ(X,⊤) (X.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x,trivial⟩ : (⊤ : X.Opens))
    let _ : Algebra K (X.presheaf.stalk x) :=
      ((algebraMap Γ(X,⊤) (X.presheaf.stalk x)).comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)).toAlgebra
    FiniteDimensional K (X.presheaf.stalk x) ∧
      Module.finrank K (X.presheaf.stalk x) ≤ Module.finrank K Γ(X,⊤) := by
  dsimp only
  let : Algebra K Γ(X,⊤) :=
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
  let : Algebra Γ(X,⊤) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x,trivial⟩ : (⊤ : X.Opens))
  let : Algebra K (X.presheaf.stalk x) :=
    ((algebraMap Γ(X,⊤) (X.presheaf.stalk x)).comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)).toAlgebra
  let : IsScalarTower K Γ(X,⊤) (X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional K Γ(X,⊤) := proper_finite_functions f
  let φ := (IsScalarTower.toAlgHom K Γ(X,⊤) (X.presheaf.stalk x)).toLinearMap
  have hφ : Function.Surjective φ := proper_finite_germ_surjective f x
  exact ⟨Module.Finite.of_surjective φ hφ, φ.finrank_le_finrank_of_surjective hφ⟩
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 116: OAI.AlgebraicGeometry.Seshadri.Intersection.FiniteEuler
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Abelian Opposite
variable {X : Scheme}
public def globalHomLinearEquiv (M : X.Modules) :
    GlobalSections X M ≃ₗ[Γ(X,⊤)] Γ(M,⊤) where
  toEquiv := FlasqueCohomology.globalHomEquiv X.ringCatSheaf M
  map_add' := by intro f g; rfl
  map_smul' := by
    intro r f
    change restrictScalar X ⊤ r • f.app ⊤ (1 : Γ(X,⊤)) = r • f.app ⊤ (1 : Γ(X,⊤))
    congr 1
    change (X.presheaf.map (𝟙 (op ⊤))) r = r
    rw [X.presheaf.map_id]
    rfl
public def cohomologyZeroSections (f : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) :
    let _ : Module ℂ (cohomology M 0) := Module.compHom _ (baseScalars f)
    let _ : Module ℂ Γ(M,⊤) := Module.compHom _ (baseScalars f)
    cohomology M 0 ≃ₗ[ℂ] Γ(M,⊤) := by
  dsimp only
  letI : Module ℂ (cohomology M 0) := Module.compHom _ (baseScalars f)
  letI : Module ℂ Γ(M,⊤) := Module.compHom _ (baseScalars f)
  let e := (Ext.linearEquiv₀ (R := Γ(X,⊤)) (X := structureSheaf X) (Y := M)).trans
    (globalHomLinearEquiv M)
  exact { e.toAddEquiv with map_smul' := fun r x => e.map_smul (baseScalars f r) x }
lemma cohomologyDimension_zero (f : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) :
    cohomologyDimension f M 0 =
      let _ : Module ℂ Γ(M,⊤) := Module.compHom _ (baseScalars f)
      Module.finrank ℂ Γ(M,⊤) := by
  let : Module ℂ (cohomology M 0) := Module.compHom _ (baseScalars f)
  let : Module ℂ Γ(M,⊤) := Module.compHom _ (baseScalars f)
  exact (cohomologyZeroSections f M).finrank_eq
theorem affine_eulerCharacteristic (f : X ⟶ Spec (CommRingCat.of ℂ))
    [IsAffine X] [IsNoetherian X] (M : X.Modules) [M.IsQuasicoherent] (d : ℕ) :
    eulerCharacteristic f d M =
      let _ : Module ℂ Γ(M,⊤) := Module.compHom _ (baseScalars f)
      (Module.finrank ℂ Γ(M,⊤) : ℤ) := by
  unfold eulerCharacteristic
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, one_mul, cohomologyDimension_zero]
  · intro n hn hn0
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have : Subsingleton (cohomology M (m+1)) :=
      ⟨fun x y => (AffineSchemeCohomology.affine_ext_zero X M m x).trans
        (AffineSchemeCohomology.affine_ext_zero X M m y).symm⟩
    simp [cohomologyDimension, Module.finrank_zero_of_subsingleton]
  · simp
theorem proper_finite_euler (f : X ⟶ Spec (CommRingCat.of ℂ))
    [IsProper f] [Finite X] (d : ℕ) :
    eulerCharacteristic f d (structureSheaf X) =
      let _ : Algebra ℂ Γ(X,⊤) := (baseScalars f).toAlgebra
      (Module.finrank ℂ Γ(X,⊤) : ℤ) := by
  let : IsAffine X := proper_finite_scheme_isAffine f
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : IsNoetherian X := ⟨⟩
  let : (structureSheaf X).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (CategoryTheory.Limits.coproductUniqueIso
        (fun (_ : PUnit) => SheafOfModules.unit X.ringCatSheaf))
      (inferInstanceAs (SheafOfModules.free (R := X.ringCatSheaf) PUnit).IsQuasicoherent)
  exact affine_eulerCharacteristic f (structureSheaf X) d
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 117: OAI.AlgebraicGeometry.Seshadri.Intersection.SectionEuler
section
noncomputable section
section
namespace MaximalSeshadri.Cohomology
noncomputable section
open CategoryTheory CategoryTheory.Abelian
lemma finite_middle_of_exact {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module.Finite K U] [Module.Finite K W]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (h : Function.Exact f g) :
    Module.Finite K V := by
  have he : Function.Exact f g.rangeRestrict := by
    intro x
    rw [Subtype.ext_iff]
    exact h x
  exact Module.Finite.of_exact he g.surjective_rangeRestrict
end
end MaximalSeshadri.Cohomology
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Projective MaximalSeshadri.Frames
variable {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
omit [AlgebraicGeometry.IsNoetherian X] in
lemma LineBundle.section_shortExact (L : LineBundle X) (s : O X ⟶ L.sheaf)
    (hs : s ≠ 0) : (ShortComplex.mk s (cokernel.π s) (cokernel.condition s)).ShortExact := by
  exact {
    exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel s)
    mono_f := L.mono_section s hs }
lemma LineBundle.cokernel_ext_zero (hd : topologicalKrullDim X ≤ 1)
    (L : LineBundle X) (s : O X ⟶ L.sheaf) (hs : s ≠ 0)
    (n : ℕ) (z : cohomology (cokernel s) (n+1)) : z = 0 := by
  let := L.cokernel_flasque hd s hs
  exact FlasqueCohomology.flasque_ext_zero X.ringCatSheaf n (cokernel s) z
theorem projective_section_cokernel_finite {σ : Type} [Fintype σ]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {M : X.Modules}
    (a : σ → (O X ⟶ M)) (ha : (⨆ i, SectionOpens.isoOpen (a i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (baseScalars p) a ha)]
    (L : LineBundle X) (s : O X ⟶ L.sheaf) (hs : s ≠ 0) (n : ℕ) :
    letI := Module.compHom (cohomology (cokernel s) n) (baseScalars p)
    Module.Finite ℂ (cohomology (cokernel s) n) := by
  let : IsClosedImmersion (sectionsMorphism
      (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) a ha) :=
    inferInstanceAs (IsClosedImmersion (sectionsMorphism (baseScalars p) a ha))
  cases n with
  | succ n =>
    let := Module.compHom (cohomology (cokernel s) (n+1)) (baseScalars p)
    let : Subsingleton (cohomology (cokernel s) (n+1)) := ⟨fun x y =>
      (L.cokernel_ext_zero hd.le s hs n x).trans (L.cokernel_ext_zero hd.le s hs n y).symm⟩
    infer_instance
  | zero =>
    let := sheafComplexLinear p
    let B : LineBundle X := ⟨O X, fun x =>
      ⟨⊤,trivial,⟨Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι⟩⟩⟩
    let S := ShortComplex.mk s (cokernel.π s) (cokernel.condition s)
    have hS := L.section_shortExact s hs
    let hL : Module.Finite ℂ (cohomology L.sheaf 0) := by
      change @Module.Finite ℂ (cohomology L.sheaf 0) _ _ (complexExtModule p L.sheaf 0)
      rw [complexExtModule_eq]
      exact projective_curve_cohomology_finite p hd a ha L 0
    let hO : Module.Finite ℂ (cohomology (O X) 1) := by
      change @Module.Finite ℂ (cohomology (O X) 1) _ _ (complexExtModule p (O X) 1)
      rw [complexExtModule_eq]
      exact projective_curve_cohomology_finite p hd a ha B 1
    let : Module.Finite ℂ (Ext (O X) S.X₂ 0) := hL
    let : Module.Finite ℂ (Ext (O X) S.X₁ (0+1)) := hO
    have he := Cohomology.finite_middle_of_exact
      (Cohomology.cohomologyMap₂ (K := ℂ) (O X) (S := S) 0)
      (Cohomology.cohomologyBoundary (K := ℂ) (O X) hS 0)
      (Cohomology.cohomology_exact₃ (K := ℂ) (O X) hS 0)
    change @Module.Finite ℂ (cohomology (cokernel s) 0) _ _
      (complexExtModule p (cokernel s) 0) at he
    rw [complexExtModule_eq] at he
    exact he
theorem projective_section_euler_difference {σ : Type} [Fintype σ]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {M : X.Modules}
    (a : σ → (O X ⟶ M)) (ha : (⨆ i, SectionOpens.isoOpen (a i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (baseScalars p) a ha)]
    (L : LineBundle X) (s : O X ⟶ L.sheaf) (hs : s ≠ 0) :
    eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (O X) =
      letI := Module.compHom Γ(cokernel s, ⊤) (baseScalars p)
      (Module.finrank ℂ Γ(cokernel s,⊤) : ℤ) := by
  let : IsClosedImmersion (sectionsMorphism
      (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) a ha) :=
    inferInstanceAs (IsClosedImmersion (sectionsMorphism (baseScalars p) a ha))
  let B : LineBundle X := ⟨O X, fun x =>
    ⟨⊤,trivial,⟨Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι⟩⟩⟩
  let : (O X).IsQuasicoherent := B.quasicoherent
  let : Subsingleton (cohomology (O X) (1+1)) := ⟨fun x y =>
    (projective_curve_ext_zero p hd a ha (O X) 0 x).trans
      (projective_curve_ext_zero p hd a ha (O X) 0 y).symm⟩
  have he := eulerCharacteristic_add p (L.section_shortExact s hs) 1
    (fun n _ => projective_curve_cohomology_finite p hd a ha B n)
    (fun n _ => projective_curve_cohomology_finite p hd a ha L n)
    (fun n _ => projective_section_cokernel_finite p hd a ha L s hs n)
  change eulerCharacteristic p 1 L.sheaf =
    eulerCharacteristic p 1 (O X) + eulerCharacteristic p 1 (cokernel s) at he
  rw [he, add_sub_cancel_left]
  rw [eulerCharacteristic, Finset.sum_range_succ, Finset.sum_range_succ]
  let : Subsingleton (cohomology (cokernel s) 1) := ⟨fun x y =>
    (L.cokernel_ext_zero hd.le s hs 0 x).trans (L.cokernel_ext_zero hd.le s hs 0 y).symm⟩
  have hz : cohomologyDimension p (cokernel s) 1 = 0 := by
    let := Module.compHom (cohomology (cokernel s) 1) (baseScalars p)
    exact Module.finrank_zero_of_subsingleton
  simp only [Finset.sum_range_zero, zero_add, pow_zero, one_mul,
    hz, Nat.cast_zero, mul_zero, add_zero]
  rw [cohomologyDimension_zero]
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 118: OAI.AlgebraicGeometry.Seshadri.Divisors.AffineSectionQuotient
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Frames
variable {X : Scheme.{0}}
lemma global_sections_exact {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    Function.Exact (S.f.app ⊤) (S.g.app ⊤) := by
  let := hS.mono_f
  intro m
  constructor
  · intro hm
    let t : O X ⟶ S.X₂ := (FlasqueCohomology.globalHomEquiv X.ringCatSheaf S.X₂).symm m
    have ht : t ≫ S.g = 0 := by
      apply (FlasqueCohomology.globalHomEquiv X.ringCatSheaf S.X₃).injective
      change S.g.app ⊤ ((FlasqueCohomology.globalHomEquiv X.ringCatSheaf S.X₂) t) = 0
      exact (congrArg (S.g.app ⊤) (Equiv.apply_symm_apply _ m)).trans hm
    obtain ⟨u,hu⟩ := hS.exact.lift' t ht
    refine ⟨FlasqueCohomology.globalHomEquiv X.ringCatSheaf S.X₁ u, ?_⟩
    change FlasqueCohomology.globalHomEquiv X.ringCatSheaf S.X₂ (u ≫ S.f) = m
    exact (congrArg (FlasqueCohomology.globalHomEquiv X.ringCatSheaf S.X₂) hu).trans
      (Equiv.apply_symm_apply _ m)
  · rintro ⟨a,rfl⟩
    have h := congrArg (fun t : S.X₁ ⟶ S.X₃ => t.app ⊤ a) S.zero
    exact h
lemma affine_global_sections_surjective [IsAffine X] [IsNoetherian X]
    {S : ShortComplex X.Modules} (hS : S.ShortExact) [S.X₁.IsQuasicoherent] :
    Function.Surjective (S.g.app ⊤) := by
  intro m
  let t : O X ⟶ S.X₃ := (FlasqueCohomology.globalHomEquiv X.ringCatSheaf S.X₃).symm m
  have hz : (Ext.mk₀ t).comp hS.extClass (show 0+1=1 from rfl) = 0 :=
    AffineSchemeCohomology.affine_ext_zero X S.X₁ 0 _
  obtain ⟨z,hz⟩ := Ext.covariant_sequence_exact₃ (O X) hS (Ext.mk₀ t) rfl hz
  obtain ⟨u,rfl⟩ := (Ext.mk₀_bijective _ _).surjective z
  have hu : u ≫ S.g = t := by
    apply (Ext.mk₀_bijective _ _).injective
    rwa [Ext.mk₀_comp_mk₀] at hz
  refine ⟨FlasqueCohomology.globalHomEquiv X.ringCatSheaf S.X₂ u, ?_⟩
  change FlasqueCohomology.globalHomEquiv X.ringCatSheaf S.X₃ (u ≫ S.g) = m
  exact (congrArg (FlasqueCohomology.globalHomEquiv X.ringCatSheaf S.X₃) hu).trans
    (Equiv.apply_symm_apply _ m)
public def frameCokernelMap {M : X.Modules} (e : M ≅ O X) (s : O X ⟶ M) :
    Γ(X,⊤) →ₗ[Γ(X,⊤)] Γ(cokernel s,⊤) where
  toFun r := (cokernel.π s).app ⊤ (e.inv.app ⊤ r)
  map_add' := by
    intro first second
    exact ((e.inv ≫ cokernel.π s).app ⊤).hom.map_add first second
  map_smul' := by
    intro scalar value
    exact (e.inv ≫ cokernel.π s).app_smul scalar value
lemma frameCokernelMap_ker [IsIntegral X] [IsNoetherian X]
    (L : LineBundle X) (e : L.sheaf ≅ O X) (s : O X ⟶ L.sheaf) (hs : s ≠ 0) :
    LinearMap.ker (frameCokernelMap e s) = Ideal.span {coefficient e s} := by
  ext r
  rw [LinearMap.mem_ker]
  change (cokernel.π s).app ⊤ (e.inv.app ⊤ r) = 0 ↔ r ∈ Ideal.span {coefficient e s}
  rw [global_sections_exact (L.section_shortExact s hs), Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a,ha⟩
    change Γ(X,⊤) at a
    refine ⟨a, ?_⟩
    have he := congrArg (fun m => e.hom.app ⊤ m) ha
    have scal : e.hom.app ⊤ (s.app ⊤ a) = a * coefficient e s := by
      have h := (s ≫ e.hom).app_smul (r := a) (x := (1 : Γ(X,⊤)))
      change e.hom.app ⊤ (s.app ⊤ (a * (1 : Γ(X,⊤)) : Γ(X,⊤))) = a * coefficient e s at h
      simpa only [mul_one] using h
    rw [scal] at he
    have hf : e.hom.app ⊤ (e.inv.app ⊤ r) = r := by
      have h := congrArg (fun t : O X ⟶ O X => t.app ⊤ r) e.inv_hom_id
      exact h
    rw [hf] at he
    exact he.symm.trans (mul_comm a (coefficient e s))
  · rintro ⟨a,ha⟩
    refine ⟨a, ?_⟩
    have hinj := (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.toPresheaf X).mapIso e).app (Opposite.op ⊤)).hom).injective
    apply hinj
    change e.hom.app ⊤ (s.app ⊤ a) = e.hom.app ⊤ (e.inv.app ⊤ r)
    have h := (s ≫ e.hom).app_smul (r := a) (x := (1 : Γ(X,⊤)))
    change e.hom.app ⊤ (s.app ⊤ (a * (1 : Γ(X,⊤)) : Γ(X,⊤))) = a * coefficient e s at h
    rw [mul_one] at h
    rw [h]
    have hf := congrArg (fun t : O X ⟶ O X => t.app ⊤ r) e.inv_hom_id
    change e.hom.app ⊤ (e.inv.app ⊤ r) = r at hf
    rw [hf, ha, mul_comm]
lemma frameCokernelMap_surjective [IsIntegral X] [IsNoetherian X] [IsAffine X]
    (L : LineBundle X) (e : L.sheaf ≅ O X) (s : O X ⟶ L.sheaf) (hs : s ≠ 0) :
    Function.Surjective (frameCokernelMap e s) := by
  let B : LineBundle X := ⟨O X, fun _ =>
    ⟨⊤,trivial,⟨Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι⟩⟩⟩
  let : (O X).IsQuasicoherent := B.quasicoherent
  have hp := affine_global_sections_surjective (L.section_shortExact s hs)
  have he := (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.toPresheaf X).mapIso e.symm).app (Opposite.op ⊤)).hom).surjective
  exact hp.comp he
public def affine_section_quotient [IsIntegral X] [IsNoetherian X] [IsAffine X]
    (L : LineBundle X) (e : L.sheaf ≅ O X) (s : O X ⟶ L.sheaf) (hs : s ≠ 0) :
    (Γ(X,⊤) ⧸ Ideal.span {coefficient e s}) ≃ₗ[Γ(X,⊤)] Γ(cokernel s,⊤) := by
  have he := (frameCokernelMap e s).quotKerEquivOfSurjective
    (frameCokernelMap_surjective L e s hs)
  rw [frameCokernelMap_ker L e s hs] at he
  exact he
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 119: OAI.AlgebraicGeometry.Seshadri.Intersection.LocalSectionDegree
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
variable {X Y : Scheme.{0}}
public def sectionRestrictionLinear (M : X.Modules) (f : Y ⟶ X) [IsOpenImmersion f] :
    Γ(M,⊤) →ₛₗ[f.appTop.hom] Γ(M.restrict f,⊤) where
  toFun m := (M.restrictAppIso f ⊤).inv
    (M.presheaf.map (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op m)
  map_add' := by intro a b; simp only [map_add]
  map_smul' r m := by
    change (M.restrictAppIso f ⊤).inv
      (M.presheaf.map (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op (r • m)) = _
    rw [M.map_smul, Scheme.Modules.smul_restrictAppIso_inv_apply]
    congr 1
    have hm := Scheme.Hom.appLE_appIso_inv f (U := ⊤) (V := ⊤) (by simp)
    have hApp : f.appLE ⊤ ⊤ (by simp) = f.appTop := f.appLE_eq_app
    rw [hApp] at hm
    have he := CategoryTheory.congr_fun hm r
    change (f.appIso ⊤).hom _ = f.appTop r
    rw [← he]
    exact ConcreteCategory.congr_hom (f.appIso ⊤).inv_hom_id (f.appTop r)
lemma sectionRestrictionLinear_surjective (M : X.Modules) (f : Y ⟶ X)
    [IsOpenImmersion f]
    [TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)] :
    Function.Surjective (sectionRestrictionLinear M f) := by
  have hs : Function.Surjective
      (M.presheaf.map (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op) :=
    (AddCommGrpCat.epi_iff_surjective _).mp
      (TopCat.Presheaf.IsFlasque.epi (F := ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).obj)
        (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op)
  exact (ConcreteCategory.bijective_of_isIso (M.restrictAppIso f ⊤).inv).surjective.comp hs
public def restrictCokernelIso {M : X.Modules} (s : O X ⟶ M)
    (f : Y ⟶ X) [IsOpenImmersion f] :
    (cokernel s).restrict f ≅ cokernel (restrictSection f s) :=
  PreservesCokernel.iso (Scheme.Modules.restrictFunctor f) s ≪≫
    cokernel.mapIso _ _ (Scheme.Modules.restrictUnitIso f) (Iso.refl _)
      (by
        let unitIso : (O X).restrict f ≅ O Y := Scheme.Modules.restrictUnitIso f
        change (Scheme.Modules.restrictFunctor f).map s ≫ 𝟙 _ =
          unitIso.hom ≫ unitIso.inv ≫ (Scheme.Modules.restrictFunctor f).map s
        rw [Category.comp_id, unitIso.hom_inv_id_assoc])
public def moduleIsoTop {M N : X.Modules} (e : M ≅ N) :
    Γ(M,⊤) ≃ₗ[Γ(X,⊤)] Γ(N,⊤) where
  toFun := e.hom.app ⊤
  invFun := e.inv.app ⊤
  left_inv x := congrArg (fun t : M ⟶ M => t.app ⊤ x) e.hom_inv_id
  right_inv x := congrArg (fun t : N ⟶ N => t.app ⊤ x) e.inv_hom_id
  map_add' := by intro a b; exact map_add _ a b
  map_smul' := by intro r m; exact e.hom.app_smul r m
lemma LineBundle.restrict_nonzero [IsIntegral X] (L : LineBundle X)
    (f : Y ⟶ X) [IsOpenImmersion f] [Nonempty Y]
    (s : O X ⟶ L.sheaf) (hs : s ≠ 0) : restrictSection f s ≠ 0 := by
  intro h
  apply hs
  apply L.restrict_sections_injective f
  let unitIso : (structureSheaf X).restrict f ≅ structureSheaf Y :=
    Scheme.Modules.restrictUnitIso f
  apply (cancel_epi unitIso.inv).mp
  change restrictSection f s = restrictSection f 0
  simpa only [restrictSection_zero] using h
public def sectionQuotientLocalMap [IsIntegral X] [IsNoetherian X]
    (L : LineBundle X) (s : O X ⟶ L.sheaf) (hs : s ≠ 0)
    (f : Y ⟶ X) [IsOpenImmersion f] [IsAffine Y] [IsNoetherian Y] [Nonempty Y]
    (e : L.sheaf.restrict f ≅ O Y) :
    Γ(cokernel s,⊤) →ₛₗ[f.appTop.hom]
      (Γ(Y,⊤) ⧸ Ideal.span {coefficient e (restrictSection f s)}) := by
  letI : IsIntegral Y := isIntegral_of_isOpenImmersion f
  let E := (moduleIsoTop (restrictCokernelIso s f)).trans
    (affine_section_quotient (L.restrict f) e (restrictSection f s)
      (L.restrict_nonzero f s hs)).symm
  exact E.toLinearMap.comp (sectionRestrictionLinear (cokernel s) f)
lemma sectionQuotientLocalMap_surjective [IsIntegral X] [IsNoetherian X]
    (hd : topologicalKrullDim X ≤ 1) (L : LineBundle X)
    (s : O X ⟶ L.sheaf) (hs : s ≠ 0)
    (f : Y ⟶ X) [IsOpenImmersion f] [IsAffine Y] [IsNoetherian Y] [Nonempty Y]
    (e : L.sheaf.restrict f ≅ O Y) :
    Function.Surjective (sectionQuotientLocalMap L s hs f e) := by
  let : IsIntegral Y := isIntegral_of_isOpenImmersion f
  exact ((moduleIsoTop (restrictCokernelIso s f)).trans
    (affine_section_quotient (L.restrict f) e (restrictSection f s)
      (L.restrict_nonzero f s hs)).symm).surjective.comp
    (@sectionRestrictionLinear_surjective X Y (cokernel s) f _
      (L.cokernel_flasque hd s hs))
lemma baseScalars_comp_actual (f : Y ⟶ X) (g : X ⟶ Spec (CommRingCat.of ℂ)) :
    baseScalars (f ≫ g) = f.appTop.hom.comp (baseScalars g) := by
  ext c
  simp only [baseScalars, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
    RingHom.comp_apply]
public def sectionQuotientLocalComplex [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle X) (s : O X ⟶ L.sheaf) (hs : s ≠ 0)
    (f : Y ⟶ X) [IsOpenImmersion f] [IsAffine Y] [IsNoetherian Y] [Nonempty Y]
    (e : L.sheaf.restrict f ≅ O Y) :
    letI := Module.compHom Γ(cokernel s,⊤) (baseScalars p)
    letI := Module.compHom
      (Γ(Y,⊤) ⧸ Ideal.span {coefficient e (restrictSection f s)}) (baseScalars (f ≫ p))
    Γ(cokernel s,⊤) →ₗ[ℂ]
      (Γ(Y,⊤) ⧸ Ideal.span {coefficient e (restrictSection f s)}) := by
  letI := Module.compHom Γ(cokernel s,⊤) (baseScalars p)
  letI := Module.compHom
    (Γ(Y,⊤) ⧸ Ideal.span {coefficient e (restrictSection f s)}) (baseScalars (f ≫ p))
  refine { toFun := sectionQuotientLocalMap L s hs f e
           map_add' := (sectionQuotientLocalMap L s hs f e).map_add
           map_smul' := ?_ }
  intro r x
  change (sectionQuotientLocalMap L s hs f e) (baseScalars p r • x) =
    baseScalars (f ≫ p) r • (sectionQuotientLocalMap L s hs f e) x
  rw [baseScalars_comp_actual]
  exact (sectionQuotientLocalMap L s hs f e).map_smulₛₗ (baseScalars p r) x
theorem projective_local_section_quotient_finite [IsIntegral X] [IsNoetherian X]
    {σ : Type} [Fintype σ]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {M : X.Modules}
    (a : σ → (O X ⟶ M)) (ha : (⨆ i, SectionOpens.isoOpen (a i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (baseScalars p) a ha)]
    (L : LineBundle X) (s : O X ⟶ L.sheaf) (hs : s ≠ 0)
    (f : Y ⟶ X) [IsOpenImmersion f] [IsAffine Y] [IsNoetherian Y] [Nonempty Y]
    (e : L.sheaf.restrict f ≅ O Y) :
    letI := Module.compHom
      (Γ(Y,⊤) ⧸ Ideal.span {coefficient e (restrictSection f s)}) (baseScalars (f ≫ p))
    Module.Finite ℂ (Γ(Y,⊤) ⧸ Ideal.span {coefficient e (restrictSection f s)}) := by
  let := Module.compHom Γ(cokernel s,⊤) (baseScalars p)
  let := Module.compHom
    (Γ(Y,⊤) ⧸ Ideal.span {coefficient e (restrictSection f s)}) (baseScalars (f ≫ p))
  let := Module.compHom (cohomology (cokernel s) 0) (baseScalars p)
  let := projective_section_cokernel_finite p hd a ha L s hs 0
  let : Module.Finite ℂ Γ(cokernel s,⊤) :=
    Module.Finite.of_surjective (cohomologyZeroSections p (cokernel s)).toLinearMap
      (cohomologyZeroSections p (cokernel s)).surjective
  exact Module.Finite.of_surjective (sectionQuotientLocalComplex p L s hs f e)
    (sectionQuotientLocalMap_surjective hd.le L s hs f e)
theorem projective_local_section_length_le_degree [IsIntegral X] [IsNoetherian X]
    {σ : Type} [Fintype σ]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {M : X.Modules}
    (a : σ → (O X ⟶ M)) (ha : (⨆ i, SectionOpens.isoOpen (a i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (baseScalars p) a ha)]
    (L : LineBundle X) (s : O X ⟶ L.sheaf) (hs : s ≠ 0)
    (f : Y ⟶ X) [IsOpenImmersion f] [IsAffine Y] [IsNoetherian Y] [Nonempty Y]
    (e : L.sheaf.restrict f ≅ O Y) :
    letI := Module.compHom
      (Γ(Y,⊤) ⧸ Ideal.span {coefficient e (restrictSection f s)}) (baseScalars (f ≫ p))
    (Module.finrank ℂ (Γ(Y,⊤) ⧸ Ideal.span {coefficient e (restrictSection f s)}) : ℤ) ≤
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (O X) := by
  let := Module.compHom Γ(cokernel s,⊤) (baseScalars p)
  let := Module.compHom
    (Γ(Y,⊤) ⧸ Ideal.span {coefficient e (restrictSection f s)}) (baseScalars (f ≫ p))
  let := Module.compHom (cohomology (cokernel s) 0) (baseScalars p)
  let := projective_section_cokernel_finite p hd a ha L s hs 0
  let : Module.Finite ℂ Γ(cokernel s,⊤) :=
    Module.Finite.of_surjective (cohomologyZeroSections p (cokernel s)).toLinearMap
      (cohomologyZeroSections p (cokernel s)).surjective
  have hb := LinearMap.finrank_le_finrank_of_surjective
    (f := sectionQuotientLocalComplex p L s hs f e)
    (sectionQuotientLocalMap_surjective hd.le L s hs f e)
  rw [projective_section_euler_difference p hd a ha L s hs]
  exact_mod_cast hb
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 120: OAI.AlgebraicGeometry.Seshadri.Intersection.QuotientIntersection
section
noncomputable section
section
namespace MaximalSeshadri.LocalComparison
noncomputable section
variable {K R B : Type*} [Field K] [CommRing R] [CommRing B]
  [Algebra K R] [Algebra K B]
public def principalIntersectionEquiv (π : R →ₐ[K] B) (hπ : Function.Surjective π)
    (g : R) (hg : RingHom.ker π.toRingHom = Ideal.span {g}) (f : R) :
    (R ⧸ Ideal.span {f,g}) ≃ₐ[K] (B ⧸ Ideal.span {π f}) := by
  let q := (Ideal.Quotient.mkₐ K (Ideal.span {π f})).comp π
  have hk : RingHom.ker q.toRingHom = Ideal.span {f,g} := by
    have hq : RingHom.ker q.toRingHom = (Ideal.span {π f}).comap π.toRingHom := by
      ext x
      change Ideal.Quotient.mk (Ideal.span {π f}) (π x) = 0 ↔ _
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [hq]
    have he : (Ideal.span {f}).map π.toRingHom = Ideal.span {π f} := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    rw [← he, Ideal.comap_map_of_surjective π.toRingHom hπ]
    change Ideal.span {f} ⊔ RingHom.ker π.toRingHom = _
    rw [hg, ← Ideal.span_union]
    congr 1
  exact (Ideal.quotientEquivAlgOfEq K hk.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective
      ((Ideal.Quotient.mk_surjective).comp hπ))
end
end MaximalSeshadri.LocalComparison
end
end
end
end
section -- MOD 121: OAI.AlgebraicGeometry.Seshadri.Analytic.ConvergentSeries
section
noncomputable section
section
namespace MaximalSeshadri
open scoped BigOperators Topology
open Filter Set
public abbrev Exponent := ℕ × ℕ
public noncomputable def monomialDeriv (n a : ℕ) (x : ℂ) : ℂ :=
  (n.descFactorial a : ℂ) * x ^ (n - a)
lemma monomialDeriv_eq (n a : ℕ) :
    monomialDeriv n a = iteratedDeriv a (fun x : ℂ => x ^ n) := by
  ext x
  simp only [monomialDeriv, iteratedDeriv_pow]
lemma deriv_monomialDeriv (n a : ℕ) :
    deriv (monomialDeriv n a) = monomialDeriv n (a + 1) := by
  simp only [monomialDeriv_eq, iteratedDeriv_succ]
lemma differentiable_monomialDeriv (n a : ℕ) :
    Differentiable ℂ (monomialDeriv n a) := by
  unfold monomialDeriv
  fun_prop
public noncomputable def seriesPartial (c : Exponent → ℂ) (a b : ℕ) (x z : ℂ) : ℂ :=
  ∑' p : Exponent, c p * monomialDeriv p.1 a x * monomialDeriv p.2 b z
public noncomputable def seriesEval (c : Exponent → ℂ) (x z : ℂ) : ℂ :=
  ∑' p : Exponent, c p * x ^ p.1 * z ^ p.2
lemma seriesPartial_zero (c : Exponent → ℂ) : seriesPartial c 0 0 = seriesEval c := by
  ext x z
  simp [seriesPartial, seriesEval, monomialDeriv]
public noncomputable def derivativeMajorant (c : Exponent → ℂ) (R : ℝ) (a b : ℕ)
    (p : Exponent) : ℝ :=
  ‖c p‖ * ((p.1.descFactorial a : ℝ) * R ^ (p.1 - a)) *
    ((p.2.descFactorial b : ℝ) * R ^ (p.2 - b))
public def DerivativeSummable (c : Exponent → ℂ) (R : ℝ) : Prop :=
  ∀ a b : ℕ, Summable (derivativeMajorant c R a b)
lemma norm_monomialDeriv_le (n a : ℕ) (x : ℂ) (R : ℝ) (hx : ‖x‖ ≤ R) :
    ‖monomialDeriv n a x‖ ≤ (n.descFactorial a : ℝ) * R ^ (n - a) := by
  simp only [monomialDeriv, norm_mul, norm_natCast, norm_pow]
  gcongr
lemma norm_seriesTerm_le (c : Exponent → ℂ) (R : ℝ) (a b : ℕ) (p : Exponent)
    (x z : ℂ) (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖c p * monomialDeriv p.1 a x * monomialDeriv p.2 b z‖ ≤
      derivativeMajorant c R a b p := by
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_monomialDeriv_le _ _ _ _ hx)
    (norm_nonneg _)) (norm_monomialDeriv_le _ _ _ _ hz) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
      ((norm_nonneg x).trans hx) _)))
lemma summable_seriesPartial (c : Exponent → ℂ) (R : ℝ) (hs : DerivativeSummable c R)
    (a b : ℕ) (x z : ℂ) (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) :
    Summable (fun p : Exponent => c p * monomialDeriv p.1 a x * monomialDeriv p.2 b z) :=
  (hs a b).of_norm_bounded (fun p => norm_seriesTerm_le c R a b p x z hx hz)
lemma deriv_seriesPartial_left (c : Exponent → ℂ) (R : ℝ)
    (hs : DerivativeSummable c R) (a b : ℕ) (x z : ℂ)
    (hx : ‖x‖ < R) (hz : ‖z‖ ≤ R) :
    deriv (fun w => seriesPartial c a b w z) x = seriesPartial c (a + 1) b x z := by
  have hsum := Complex.hasSum_deriv_of_summable_norm (hs a b)
    (U := Metric.ball (0 : ℂ) R)
    (F := fun p : Exponent => fun w : ℂ => c p * monomialDeriv p.1 a w *
      monomialDeriv p.2 b z)
    (fun p => ((differentiable_monomialDeriv p.1 a).const_mul (c p)).mul_const
      (monomialDeriv p.2 b z) |>.differentiableOn)
    Metric.isOpen_ball
    (fun p w hw => norm_seriesTerm_le c R a b p w z
      (by simpa only [dist_zero_right] using (Metric.mem_ball.mp hw).le) hz)
    (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  have he (p : Exponent) :
      deriv (fun w : ℂ => c p * monomialDeriv p.1 a w * monomialDeriv p.2 b z) x =
        c p * monomialDeriv p.1 (a + 1) x * monomialDeriv p.2 b z := by
    rw [deriv_mul_const_field, deriv_const_mul_field, deriv_monomialDeriv]
  simpa only [seriesPartial, he] using hsum.tsum_eq.symm
lemma deriv_seriesPartial_right (c : Exponent → ℂ) (R : ℝ)
    (hs : DerivativeSummable c R) (a b : ℕ) (x z : ℂ)
    (hx : ‖x‖ ≤ R) (hz : ‖z‖ < R) :
    deriv (fun w => seriesPartial c a b x w) z = seriesPartial c a (b + 1) x z := by
  have hsum := Complex.hasSum_deriv_of_summable_norm (hs a b)
    (U := Metric.ball (0 : ℂ) R)
    (F := fun p : Exponent => fun w : ℂ => c p * monomialDeriv p.1 a x *
      monomialDeriv p.2 b w)
    (fun p => ((differentiable_monomialDeriv p.2 b).const_mul
      (c p * monomialDeriv p.1 a x)).differentiableOn)
    Metric.isOpen_ball
    (fun p w hw => norm_seriesTerm_le c R a b p x w hx
      (by simpa only [dist_zero_right] using (Metric.mem_ball.mp hw).le))
    (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have he (p : Exponent) :
      deriv (fun w : ℂ => c p * monomialDeriv p.1 a x * monomialDeriv p.2 b w) z =
        c p * monomialDeriv p.1 a x * monomialDeriv p.2 (b + 1) z := by
    rw [deriv_const_mul_field, deriv_monomialDeriv]
  simpa only [seriesPartial, he] using hsum.tsum_eq.symm
lemma iteratedDeriv_series_left (c : Exponent → ℂ) (R : ℝ)
    (hs : DerivativeSummable c R) (a : ℕ) (x z : ℂ)
    (hx : ‖x‖ < R) (hz : ‖z‖ < R) :
    iteratedDeriv a (fun w => seriesEval c w z) x = seriesPartial c a 0 x z := by
  induction a generalizing x with
  | zero => simp [← seriesPartial_zero]
  | succ a ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv a (fun w => seriesEval c w z) =ᶠ[𝓝 x]
        (fun w => seriesPartial c a 0 w z) := by
      filter_upwards [((continuous_norm.tendsto x).eventually (gt_mem_nhds hx))] with w hw
      exact ih w hw
    rw [he.deriv_eq]
    exact deriv_seriesPartial_left c R hs a 0 x z hx hz.le
lemma iteratedDeriv_series_right (c : Exponent → ℂ) (R : ℝ)
    (hs : DerivativeSummable c R) (a b : ℕ) (x z : ℂ)
    (hx : ‖x‖ < R) (hz : ‖z‖ < R) :
    iteratedDeriv b (fun w => seriesPartial c a 0 x w) z = seriesPartial c a b x z := by
  induction b generalizing z with
  | zero => rfl
  | succ b ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv b (fun w => seriesPartial c a 0 x w) =ᶠ[𝓝 z]
        (fun w => seriesPartial c a b x w) := by
      filter_upwards [((continuous_norm.tendsto z).eventually (gt_mem_nhds hz))] with w hw
      exact ih w hw
    rw [he.deriv_eq]
    exact deriv_seriesPartial_right c R hs a b x z hx.le hz
theorem mixedDeriv_seriesEval (c : Exponent → ℂ) (R : ℝ)
    (hs : DerivativeSummable c R) (a b : ℕ) (x z : ℂ)
    (hx : ‖x‖ < R) (hz : ‖z‖ < R) :
    iteratedDeriv b (fun v => iteratedDeriv a (fun u => seriesEval c u v) x) z =
      seriesPartial c a b x z := by
  have he : (fun v => iteratedDeriv a (fun u => seriesEval c u v) x) =ᶠ[𝓝 z]
      (fun v => seriesPartial c a 0 x v) := by
    filter_upwards [((continuous_norm.tendsto z).eventually (gt_mem_nhds hz))] with v hv
    exact iteratedDeriv_series_left c R hs a x v hx hv
  rw [he.iteratedDeriv_eq b]
  exact iteratedDeriv_series_right c R hs a b x z hx hz
public def AbsolutelyConvergentAt (c : Exponent → ℂ) (R : ℝ) : Prop :=
  Summable (fun p : Exponent => ‖c p‖ * R ^ (p.1 + p.2))
public def ConvergentSeries (c : Exponent → ℂ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ AbsolutelyConvergentAt c R
lemma descFactorial_radius_le (n a : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    (n.descFactorial a : ℝ) * ρ ^ (n - a) ≤
      (n : ℝ) ^ a * (ρ ^ n / ρ ^ a) := by
  by_cases h : a ≤ n
  · have he : ρ ^ (n - a) = ρ ^ n / ρ ^ a := by
      apply (eq_div_iff (pow_ne_zero _ hρ.ne')).2
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [← he]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow n a)
      (pow_nonneg hρ.le _)
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul]
    positivity
theorem derivativeSummable_of_absolute (c : Exponent → ℂ) (R ρ : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hsmall : ρ < R)
    (hc : AbsolutelyConvergentAt c R) : DerivativeSummable c ρ := by
  let C : ℝ := ∑' p : Exponent, ‖c p‖ * R ^ (p.1 + p.2)
  have hC : 0 ≤ C := tsum_nonneg (fun p => by positivity)
  have hb (p : Exponent) : ‖c p‖ ≤ C / R ^ (p.1 + p.2) := by
    apply (le_div_iff₀ (pow_pos hR _)).2
    exact hc.le_tsum p (fun p _ => by positivity)
  have ht0 : 0 ≤ ρ / R := div_nonneg hρ.le hR.le
  have ht : ‖ρ / R‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg ht0]
    exact (div_lt_one hR).2 hsmall
  intro a b
  have hsum := ((summable_pow_mul_geometric_of_norm_lt_one a ht).mul_of_nonneg
    (summable_pow_mul_geometric_of_norm_lt_one b ht)
    (fun n => by positivity) (fun n => by positivity)).mul_left (C / (ρ ^ a * ρ ^ b))
  refine Summable.of_nonneg_of_le (fun p => by unfold derivativeMajorant; positivity)
    (fun p => ?_) hsum
  unfold derivativeMajorant
  calc
    _ ≤ (C / R ^ (p.1 + p.2)) *
        ((p.1 : ℝ) ^ a * (ρ ^ p.1 / ρ ^ a)) *
        ((p.2 : ℝ) ^ b * (ρ ^ p.2 / ρ ^ b)) := by
      apply mul_le_mul _ (descFactorial_radius_le p.2 b ρ hρ) (by positivity) (by positivity)
      exact mul_le_mul (hb p) (descFactorial_radius_le p.1 a ρ hρ)
        (by positivity) (by positivity)
    _ = C / (ρ ^ a * ρ ^ b) *
        ((p.1 : ℝ) ^ a * (ρ / R) ^ p.1 * ((p.2 : ℝ) ^ b * (ρ / R) ^ p.2)) := by
      rw [pow_add, div_pow, div_pow]
      ring
end MaximalSeshadri
end
end
end
end
section -- MOD 122: OAI.AlgebraicGeometry.Seshadri.Analytic.TaylorCoefficients
section
noncomputable section
section
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open scoped BigOperators NNReal ENNReal
public def wordExponent {n : ℕ} (w : Fin n → Bool) : ℕ × ℕ :=
  ((Finset.univ.filter (fun i => w i = false)).card,
    (Finset.univ.filter (fun i => w i = true)).card)
lemma wordExponent_degree {n : ℕ} (w : Fin n → Bool) :
    (wordExponent w).1 + (wordExponent w).2 = n := by
  simpa [wordExponent] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => w i = false))
public def coordinateVector : Bool → ℂ × ℂ
  | false => (1, 0)
  | true => (0, 1)
@[simp] lemma norm_coordinateVector (b : Bool) : ‖coordinateVector b‖ = 1 := by
  cases b <;> simp [coordinateVector, Prod.norm_def]
lemma prod_coordinate_word {n : ℕ} (w : Fin n → Bool) (x z : ℂ) :
    (∏ i, if w i = false then x else z) = x ^ (wordExponent w).1 * z ^ (wordExponent w).2 := by
  simp [Finset.prod_ite, wordExponent]
theorem multilinear_coordinate_expansion {n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => ℂ × ℂ) ℂ) (x z : ℂ) :
    p (fun _ => (x, z)) =
      ∑ w : Fin n → Bool,
        p (fun i => coordinateVector (w i)) *
          x ^ (wordExponent w).1 * z ^ (wordExponent w).2 := by
  have h := p.map_sum (fun (_ : Fin n) (b : Bool) =>
    (if b = false then x else z) • coordinateVector b)
  have he : (fun _ : Fin n => ∑ b : Bool,
      (if b = false then x else z) • coordinateVector b) = fun _ => (x, z) := by
    ext i <;> simp [coordinateVector]
  rw [he] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro w _
  rw [p.map_smul_univ, smul_eq_mul, prod_coordinate_word]
  ring
public def ordinaryCoefficient (p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ) (a b : ℕ) : ℂ :=
  ∑ w : Fin (a + b) → Bool, if wordExponent w = (a, b) then
    p (a + b) (fun i => coordinateVector (w i)) else 0
lemma ordinaryCoefficient_norm_le (p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ) (a b : ℕ) :
    ‖ordinaryCoefficient p a b‖ ≤ (2 : ℝ) ^ (a + b) * ‖p (a + b)‖ := by
  calc
    _ ≤ ∑ _w : Fin (a + b) → Bool, ‖p (a + b)‖ := by
      apply norm_sum_le_of_le _
      intro w _
      split_ifs
      · simpa using (p (a + b)).le_opNorm (fun i => coordinateVector (w i))
      · simp
    _ = _ := by simp
lemma ordinaryCoefficient_eq_degree (p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ)
    {a b n : ℕ} (h : a + b = n) :
    ordinaryCoefficient p a b = ∑ w : Fin n → Bool, if wordExponent w = (a, b) then
      p n (fun i => coordinateVector (w i)) else 0 := by
  subst n
  rfl
theorem ordinaryCoefficient_homogeneous (p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ)
    (n : ℕ) (x z : ℂ) :
    (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
      ordinaryCoefficient p ab.1 ab.2 * x ^ ab.1 * z ^ ab.2) =
        p n (fun _ => (x, z)) := by
  rw [multilinear_coordinate_expansion]
  have he : (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
      ordinaryCoefficient p ab.1 ab.2 * x ^ ab.1 * z ^ ab.2) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ w : Fin n → Bool,
        if wordExponent w = ab then
          p n (fun i => coordinateVector (w i)) * x ^ ab.1 * z ^ ab.2 else 0 := by
    apply Finset.sum_congr rfl
    intro ab hab
    rw [ordinaryCoefficient_eq_degree p (Finset.HasAntidiagonal.mem_antidiagonal.mp hab)]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> simp
  rw [he, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp [Finset.HasAntidiagonal.mem_antidiagonal, wordExponent_degree]
theorem ordinaryCoefficient_geometric_bound (p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ)
    (ρ C : ℝ) (hρ : 0 < ρ)
    (hp : ∀ n, ‖p n‖ ≤ C / ρ ^ n) (a b : ℕ) :
    ‖ordinaryCoefficient p a b‖ * (ρ / 4) ^ (a + b) ≤ C * (1 / 2 : ℝ) ^ (a + b) := by
  calc
    _ ≤ ((2 : ℝ) ^ (a + b) * (C / ρ ^ (a + b))) * (ρ / 4) ^ (a + b) := by
      gcongr
      exact (ordinaryCoefficient_norm_le p a b).trans (mul_le_mul_of_nonneg_left
        (hp (a + b)) (by positivity))
    _ = _ := by
      rw [div_pow, div_pow]
      field_simp
      ring_nf
      rw [Nat.mul_comm a 2, Nat.mul_comm b 2, pow_mul, pow_mul]
      norm_num
theorem ordinaryCoefficient_absolutely_convergent
    (p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ) (ρ : ℝ≥0)
    (hρ : 0 < ρ) (hr : (ρ : ℝ≥0∞) < p.radius) :
    Summable (fun ab : ℕ × ℕ => ‖ordinaryCoefficient p ab.1 ab.2‖ *
      ((ρ : ℝ) / 4) ^ (ab.1 + ab.2)) := by
  obtain ⟨C, _, hp⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hρ hr
  have hs : Summable (fun ab : ℕ × ℕ => C * ((1 / 2 : ℝ) ^ (ab.1 + ab.2))) := by
    have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1))
    simpa only [pow_add] using (h.mul_of_nonneg h (fun _ => by positivity)
      (fun _ => by positivity)).mul_left C
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun ab => ordinaryCoefficient_geometric_bound p ρ C hρ hp ab.1 ab.2) hs
lemma ordinary_hasSum_by_degree (c : ℕ × ℕ → ℂ) (hc : Summable c) :
    HasSum (fun n : ℕ => ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n, c ab) (∑' ab, c ab) := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hs : HasSum (fun s : Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n => c s.2.val)
      (∑' ab, c ab) := e.hasSum_iff.mpr hc.hasSum
  apply hs.sigma
  intro n
  simpa only [Finset.sum_coe_sort] using
    (hasSum_fintype (fun ab : Finset.HasAntidiagonal.antidiagonal n => c ab.val))
lemma ordinary_terms_summable (c : ℕ × ℕ → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hc : Summable (fun ab => ‖c ab‖ * R ^ (ab.1 + ab.2)))
    (x z : ℂ) (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) :
    Summable (fun ab => c ab * x ^ ab.1 * z ^ ab.2) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hc
  intro ab
  simp only [norm_mul, norm_pow, pow_add, ← mul_assoc]
  gcongr
theorem hasFPowerSeriesOnBall_ordinary_expansion
    (f : ℂ × ℂ → ℂ) (p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ)
    (r : ℝ≥0∞) (hf : HasFPowerSeriesOnBall f p 0 r)
    (ρ : ℝ≥0) (hρ : 0 < ρ) (hr : (ρ : ℝ≥0∞) < r)
    (x z : ℂ) (hx : ‖x‖ < (ρ : ℝ) / 4) (hz : ‖z‖ < (ρ : ℝ) / 4) :
    f (x,z) = ∑' ab : ℕ × ℕ, ordinaryCoefficient p ab.1 ab.2 * x ^ ab.1 * z ^ ab.2 := by
  have hc := ordinaryCoefficient_absolutely_convergent p ρ hρ (hr.trans_le hf.r_le)
  have hs := ordinary_terms_summable (fun ab => ordinaryCoefficient p ab.1 ab.2)
    ((ρ : ℝ) / 4) (by positivity) hc x z hx.le hz.le
  have hh := ordinary_hasSum_by_degree _ hs
  simp_rw [ordinaryCoefficient_homogeneous] at hh
  have hnorm : ‖(x,z)‖₊ < ρ := by
    change max ‖x‖ ‖z‖ < (ρ : ℝ)
    apply max_lt
    · linarith [show (0 : ℝ) < ρ from hρ]
    · linarith [show (0 : ℝ) < ρ from hρ]
  have hm : (x,z) ∈ Metric.eball (0 : ℂ × ℂ) r := by
    rw [mem_eball_zero_iff]
    exact (ENNReal.coe_lt_coe.mpr hnorm).trans hr
  have hh' := hf.hasSum hm
  simpa only [zero_add] using hh'.unique hh
theorem analyticAt_exists_ordinary_expansion (f : ℂ × ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) :
    ∃ c : ℕ × ℕ → ℂ, ∃ R : ℝ, 0 < R ∧
      Summable (fun ab => ‖c ab‖ * R ^ (ab.1 + ab.2)) ∧
      ∀ x z : ℂ, ‖x‖ < R → ‖z‖ < R →
        f (x,z) = ∑' ab : ℕ × ℕ, c ab * x ^ ab.1 * z ^ ab.2 := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨ρ, hρ, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hρ' : (0 : ℝ≥0) < ρ := by exact_mod_cast hρ
  refine ⟨fun ab => ordinaryCoefficient p ab.1 ab.2, (ρ : ℝ) / 4, by positivity,
    ordinaryCoefficient_absolutely_convergent p ρ hρ' (hr.trans_le hp.r_le), ?_⟩
  intro x z hx hz
  exact hasFPowerSeriesOnBall_ordinary_expansion f p r hp ρ hρ' hr x z hx hz
end
end MaximalSeshadri.AnalyticCoordinates
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open scoped BigOperators Topology
open Filter Set
lemma monomialDeriv_at_zero (n a : ℕ) :
    monomialDeriv n a 0 = if n = a then (a.factorial : ℂ) else 0 := by
  by_cases h : n = a
  · subst n
    simp [monomialDeriv, Nat.descFactorial_self]
  · rw [ite_eq_right_iff.mpr (fun he => (h he).elim)]
    by_cases hn : n < a
    · simp [monomialDeriv, Nat.descFactorial_eq_zero_iff_lt.mpr hn]
    · have hd : n - a ≠ 0 := by omega
      simp [monomialDeriv, zero_pow hd]
lemma seriesPartial_at_zero (c : Exponent → ℂ) (a b : ℕ) :
    seriesPartial c a b 0 0 = c (a,b) * (a.factorial : ℂ) * (b.factorial : ℂ) := by
  unfold seriesPartial
  rw [tsum_eq_single (a,b)]
  · simp [monomialDeriv_at_zero]
  · intro p hp
    by_cases h₁ : p.1 = a
    · have h₂ : p.2 ≠ b := by intro h₂; exact hp (Prod.ext h₁ h₂)
      simp [monomialDeriv_at_zero, h₂]
    · simp [monomialDeriv_at_zero, h₁]
theorem mixedDeriv_at_zero (c : Exponent → ℂ) (hc : ConvergentSeries c) (a b : ℕ) :
    iteratedDeriv b (fun z => iteratedDeriv a (fun x => seriesEval c x z) 0) 0 =
      c (a,b) * (a.factorial : ℂ) * (b.factorial : ℂ) := by
  obtain ⟨R, hR, hconv⟩ := hc
  rw [mixedDeriv_seriesEval c (R / 2)
    (derivativeSummable_of_absolute c R (R / 2) hR (by positivity) (by linarith) hconv)
    a b 0 0 (by simpa using (show (0 : ℝ) < R / 2 by positivity))
      (by simpa using (show (0 : ℝ) < R / 2 by positivity))]
  exact seriesPartial_at_zero c a b
lemma mixedDeriv_congr_germ (f g : ℂ × ℂ → ℂ) (h : f =ᶠ[𝓝 0] g) (a b : ℕ) :
    iteratedDeriv b (fun z => iteratedDeriv a (fun x => f (x,z)) 0) 0 =
      iteratedDeriv b (fun z => iteratedDeriv a (fun x => g (x,z)) 0) 0 := by
  obtain ⟨ε, hε, hfg⟩ := Metric.eventually_nhds_iff.mp h
  have hn : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < ε := by
    change {z : ℂ | ‖z‖ < ε} ∈ 𝓝 (0 : ℂ)
    simpa only [Metric.ball, dist_zero_right] using
      (Metric.ball_mem_nhds (0 : ℂ) hε)
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [hn] with z hz
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [hn] with x hx
  apply hfg
  simpa [Prod.dist_eq, dist_zero_right, max_lt_iff] using And.intro hx hz
theorem convergent_expansion_unique (c d : Exponent → ℂ)
    (hc : ConvergentSeries c) (hd : ConvergentSeries d)
    (heq : (fun q : ℂ × ℂ => seriesEval c q.1 q.2) =ᶠ[𝓝 0]
      (fun q : ℂ × ℂ => seriesEval d q.1 q.2)) : c = d := by
  ext ab
  have h := mixedDeriv_congr_germ _ _ heq ab.1 ab.2
  rw [mixedDeriv_at_zero c hc, mixedDeriv_at_zero d hd] at h
  exact mul_right_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero ab.1)
    (mul_right_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero ab.2) h)
public def analyticFunctionAlgebra : Subalgebra ℂ (ℂ × ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' := fun hf hg => hf.mul hg
  add_mem' := fun hf hg => hf.add hg
  algebraMap_mem' := fun _ => analyticAt_const
public def analyticCoefficients (f : analyticFunctionAlgebra) : Exponent → ℂ :=
  (analyticAt_exists_ordinary_expansion f f.property).choose
lemma analyticCoefficients_spec (f : analyticFunctionAlgebra) :
    ConvergentSeries (analyticCoefficients f) ∧
      (fun q : ℂ × ℂ => f.val q) =ᶠ[𝓝 0]
        (fun q : ℂ × ℂ => seriesEval (analyticCoefficients f) q.1 q.2) := by
  obtain ⟨R, hR, hsum, heq⟩ := (analyticAt_exists_ordinary_expansion f f.property).choose_spec
  refine ⟨⟨R, hR, hsum⟩, ?_⟩
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨R, hR, ?_⟩
  intro q hq
  have hq' : ‖q.1‖ < R ∧ ‖q.2‖ < R := by
    simpa [Prod.dist_eq, dist_zero_right, Prod.norm_def, max_lt_iff] using hq
  exact heq q.1 q.2 hq'.1 hq'.2
theorem analyticCoefficients_eq_derivative (f : analyticFunctionAlgebra) (a b : ℕ) :
    analyticCoefficients f (a,b) * (a.factorial : ℂ) * (b.factorial : ℂ) =
      iteratedDeriv b (fun z => iteratedDeriv a (fun x => f.val (x,z)) 0) 0 := by
  rw [mixedDeriv_congr_germ _ _ (analyticCoefficients_spec f).2 a b]
  exact (mixedDeriv_at_zero _ (analyticCoefficients_spec f).1 a b).symm
end
end MaximalSeshadri.AnalyticCoordinates
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open scoped BigOperators Topology
open Filter
local instance : Finset.HasAntidiagonal Exponent :=
  Finset.HasAntidiagonal.antidiagonalOfLocallyFinite
public def coeffConvolution (c d : Exponent → ℂ) (e : Exponent) : ℂ :=
  ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e, c ab.1 * d ab.2
lemma absolute_mono {c : Exponent → ℂ} {R ρ : ℝ}
    (hR : AbsolutelyConvergentAt c R) (hρ : 0 ≤ ρ) (h : ρ ≤ R) :
    AbsolutelyConvergentAt c ρ := by
  exact Summable.of_nonneg_of_le (fun p => by positivity)
    (fun p => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ h _) (norm_nonneg _)) hR
lemma absolute_terms_summable {c : Exponent → ℂ} {R : ℝ}
    (hc : AbsolutelyConvergentAt c R) {x z : ℂ} (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) :
    Summable (fun e : Exponent => ‖c e * x ^ e.1 * z ^ e.2‖) := by
  exact (ordinary_terms_summable c R ((norm_nonneg _).trans hx) hc x z hx hz).norm
lemma absolute_convolution {c d : Exponent → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hc : AbsolutelyConvergentAt c R) (hd : AbsolutelyConvergentAt d R) :
    AbsolutelyConvergentAt (coeffConvolution c d) R := by
  have hs := hc.mul_of_nonneg hd (fun e => by positivity) (fun e => by positivity)
  have ht := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
    (A := Exponent)).summable_iff.mpr hs
  have hu := ht.sigma
  change Summable (fun e : Exponent => ∑' ab : Finset.HasAntidiagonal.antidiagonal e,
    (‖c ab.val.1‖ * R ^ (ab.val.1.1 + ab.val.1.2)) *
      (‖d ab.val.2‖ * R ^ (ab.val.2.1 + ab.val.2.2))) at hu
  have hu' : Summable (fun e : Exponent => ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e,
    (‖c ab.1‖ * R ^ (ab.1.1 + ab.1.2)) *
      (‖d ab.2‖ * R ^ (ab.2.1 + ab.2.2))) := hu.congr (fun e => by
        rw [tsum_fintype]
        exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal e)
          (fun ab : Exponent × Exponent => (‖c ab.1‖ * R ^ (ab.1.1 + ab.1.2)) *
            (‖d ab.2‖ * R ^ (ab.2.1 + ab.2.2))))
  refine Summable.of_nonneg_of_le (fun e => by positivity) (fun e => ?_) hu'
  calc
    ‖coeffConvolution c d e‖ * R ^ (e.1 + e.2) ≤
      (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e, ‖c ab.1 * d ab.2‖) *
        R ^ (e.1 + e.2) := by
          exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hR _)
    _ = ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e,
      (‖c ab.1‖ * R ^ (ab.1.1 + ab.1.2)) *
        (‖d ab.2‖ * R ^ (ab.2.1 + ab.2.2)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ab hab
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have he₁ := congrArg Prod.fst he
      have he₂ := congrArg Prod.snd he
      simp only [Prod.fst_add, Prod.snd_add] at he₁ he₂
      rw [← he₁, ← he₂, norm_mul]
      simp only [pow_add]
      ring
lemma seriesEval_convolution {c d : Exponent → ℂ} {R : ℝ}
    (hc : AbsolutelyConvergentAt c R) (hd : AbsolutelyConvergentAt d R)
    {x z : ℂ} (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) :
    seriesEval (coeffConvolution c d) x z = seriesEval c x z * seriesEval d x z := by
  have hf := absolute_terms_summable hc hx hz
  have hg := absolute_terms_summable hd hx hz
  have hs := summable_mul_of_summable_norm hf hg
  let E := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := Exponent)
  have ht := E.summable_iff.mpr hs
  unfold seriesEval
  rw [tsum_mul_tsum_of_summable_norm hf hg, ← E.tsum_eq]
  have hsum := ht.tsum_sigma
  simp only [Function.comp_def] at hsum
  rw [hsum]
  apply tsum_congr
  intro e
  change _ = ∑' ab : Finset.HasAntidiagonal.antidiagonal e,
    (c ab.val.1 * x ^ ab.val.1.1 * z ^ ab.val.1.2) *
      (d ab.val.2 * x ^ ab.val.2.1 * z ^ ab.val.2.2)
  rw [tsum_fintype]
  have heq := Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal e)
    (fun ab : Exponent × Exponent =>
      (c ab.1 * x ^ ab.1.1 * z ^ ab.1.2) * (d ab.2 * x ^ ab.2.1 * z ^ ab.2.2))
  rw [heq]
  simp only [coeffConvolution, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add] at he₁ he₂
  rw [← he₁, ← he₂]
  simp only [pow_add]
  ring
end
end MaximalSeshadri.AnalyticCoordinates
end
end
end
end
section -- MOD 123: OAI.AlgebraicGeometry.Seshadri.Analytic.FormalSeries
section
noncomputable section
section
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open scoped BigOperators Topology
open Filter
local instance : Finset.HasAntidiagonal Exponent :=
  Finset.HasAntidiagonal.antidiagonalOfLocallyFinite
lemma absolute_add {c d : Exponent → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hc : AbsolutelyConvergentAt c R) (hd : AbsolutelyConvergentAt d R) :
    AbsolutelyConvergentAt (c + d) R := by
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) (hc.add hd)
  change ‖c p + d p‖ * R ^ (p.1 + p.2) ≤ _
  calc
    _ ≤ (‖c p‖ + ‖d p‖) * R ^ (p.1 + p.2) :=
      mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hR _)
    _ = _ := by ring
lemma seriesEval_add {c d : Exponent → ℂ} {R : ℝ}
    (hc : AbsolutelyConvergentAt c R) (hd : AbsolutelyConvergentAt d R)
    {x z : ℂ} (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) :
    seriesEval (c + d) x z = seriesEval c x z + seriesEval d x z := by
  simp only [seriesEval, Pi.add_apply, add_mul]
  exact (absolute_terms_summable hc hx hz).of_norm.tsum_add
    (absolute_terms_summable hd hx hz).of_norm
lemma eventually_polydisk {R : ℝ} (hR : 0 < R) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 0, ‖q.1‖ < R ∧ ‖q.2‖ < R := by
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨R, hR, fun q hq => ?_⟩
  simpa only [dist_zero_right, Prod.norm_def, max_lt_iff] using hq
lemma common_absolute_radius {c d : Exponent → ℂ}
    (hc : ConvergentSeries c) (hd : ConvergentSeries d) :
    ∃ R : ℝ, 0 < R ∧ AbsolutelyConvergentAt c R ∧ AbsolutelyConvergentAt d R := by
  obtain ⟨R, hR, hc⟩ := hc
  obtain ⟨S, hS, hd⟩ := hd
  refine ⟨min R S, lt_min hR hS, ?_, ?_⟩
  · exact absolute_mono hc (le_min hR.le hS.le) (min_le_left _ _)
  · exact absolute_mono hd (le_min hR.le hS.le) (min_le_right _ _)
lemma analyticCoefficients_add (f g : analyticFunctionAlgebra) :
    analyticCoefficients (f + g) = analyticCoefficients f + analyticCoefficients g := by
  obtain ⟨R, hR, hf, hg⟩ := common_absolute_radius
    (analyticCoefficients_spec f).1 (analyticCoefficients_spec g).1
  apply convergent_expansion_unique _ _ (analyticCoefficients_spec (f + g)).1
    ⟨R, hR, absolute_add hR.le hf hg⟩
  filter_upwards [(analyticCoefficients_spec (f + g)).2,
    (analyticCoefficients_spec f).2, (analyticCoefficients_spec g).2,
    eventually_polydisk hR] with q hfg hfe hge hq
  rw [← hfg, seriesEval_add hf hg hq.1.le hq.2.le]
  change f.val q + g.val q = _
  rw [hfe, hge]
lemma analyticCoefficients_mul (f g : analyticFunctionAlgebra) :
    analyticCoefficients (f * g) = coeffConvolution (analyticCoefficients f)
      (analyticCoefficients g) := by
  obtain ⟨R, hR, hf, hg⟩ := common_absolute_radius
    (analyticCoefficients_spec f).1 (analyticCoefficients_spec g).1
  apply convergent_expansion_unique _ _ (analyticCoefficients_spec (f * g)).1
    ⟨R, hR, absolute_convolution hR.le hf hg⟩
  filter_upwards [(analyticCoefficients_spec (f * g)).2,
    (analyticCoefficients_spec f).2, (analyticCoefficients_spec g).2,
    eventually_polydisk hR] with q hfg hfe hge hq
  rw [← hfg, seriesEval_convolution hf hg hq.1.le hq.2.le]
  change f.val q * g.val q = _
  rw [hfe, hge]
lemma analyticCoefficients_const (a : ℂ) :
    analyticCoefficients (algebraMap ℂ analyticFunctionAlgebra a) =
      fun e => if e = (0,0) then a else 0 := by
  let c : Exponent → ℂ := fun e => if e = (0,0) then a else 0
  have hc : ConvergentSeries c := by
    refine ⟨1, zero_lt_one, ?_⟩
    simp only [AbsolutelyConvergentAt, c, apply_ite, norm_zero, one_pow, mul_one]
    exact (hasSum_ite_eq (0,0) ‖a‖).summable
  have he (x z : ℂ) : seriesEval c x z = a := by
    simp [seriesEval, c, ite_mul]
  apply convergent_expansion_unique _ _ (analyticCoefficients_spec _).1 hc
  filter_upwards [(analyticCoefficients_spec (algebraMap ℂ analyticFunctionAlgebra a)).2]
    with q hq
  rw [← hq, he]
  rfl
public def analyticCoefficientLinear : analyticFunctionAlgebra →ₗ[ℂ] (Exponent → ℂ) where
  toFun := analyticCoefficients
  map_add' := analyticCoefficients_add
  map_smul' a f := by
    have h := analyticCoefficients_mul (algebraMap ℂ analyticFunctionAlgebra a) f
    rw [Algebra.smul_def, h, analyticCoefficients_const]
    ext e
    simp only [coeffConvolution, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (0,e)]
    · simp [show (0 : Exponent) = (0,0) from rfl]
    · intro ab hab hne
      have ha : ab.1 ≠ 0 := by
        intro hh
        have hx := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        simp only [hh, zero_add] at hx
        exact hne (Prod.ext hh hx)
      have ha' : ab.1 ≠ (0,0) := ha
      simp [ha']
    · simp
end
end MaximalSeshadri.AnalyticCoordinates
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open scoped BigOperators Topology
open PowerSeries Filter
local instance : Finset.HasAntidiagonal Exponent :=
  Finset.HasAntidiagonal.antidiagonalOfLocallyFinite
public abbrev BiSeries := PowerSeries (PowerSeries ℂ)
public def biCoeff (f : BiSeries) (e : Exponent) : ℂ := coeff e.1 (coeff e.2 f)
public def biSeries (c : Exponent → ℂ) : BiSeries :=
  PowerSeries.mk (fun b => PowerSeries.mk (fun a => c (a,b)))
@[simp] lemma biCoeff_biSeries (c : Exponent → ℂ) (e : Exponent) :
    biCoeff (biSeries c) e = c e := by simp [biCoeff, biSeries]
lemma biCoeff_injective : Function.Injective biCoeff := by
  intro f g h
  apply PowerSeries.ext
  intro b
  apply PowerSeries.ext
  intro a
  exact congrFun h (a,b)
lemma biCoeff_mul (f g : BiSeries) (e : Exponent) :
    biCoeff (f * g) e = coeffConvolution (biCoeff f) (biCoeff g) e := by
  classical
  simp only [biCoeff, coeff_mul, map_sum]
  rw [← Finset.sum_product _ _
    (fun ij : (ℕ × ℕ) × (ℕ × ℕ) =>
      (coeff ij.2.1 (coeff ij.1.1 f)) * (coeff ij.2.2 (coeff ij.1.2 g)))]
  apply Finset.sum_bij (fun ij _ => ((ij.2.1,ij.1.1),(ij.2.2,ij.1.2)))
  · intro ij hij
    rcases Finset.mem_product.mp hij with ⟨h₁,h₂⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h₁ h₂ ⊢
    exact Prod.ext h₂ h₁
  · intro i hi j hj he
    have h₁ := congrArg (fun p : Exponent × Exponent => (p.1.2,p.2.2)) he
    have h₂ := congrArg (fun p : Exponent × Exponent => (p.1.1,p.2.1)) he
    exact Prod.ext (by simpa using h₁) (by simpa using h₂)
  · intro p hp
    refine ⟨((p.1.2,p.2.2),(p.1.1,p.2.1)), ?_, rfl⟩
    rw [Finset.mem_product]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    refine ⟨congrArg Prod.snd hp, ?_⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    exact congrArg Prod.fst hp
  · intro ij hij
    rfl
public def analyticFormal : analyticFunctionAlgebra →ₐ[ℂ] BiSeries where
  toFun f := biSeries (analyticCoefficients f)
  map_one' := by
    apply biCoeff_injective
    ext e
    have h := analyticCoefficients_const 1
    simp only [map_one] at h
    simp only [biCoeff_biSeries, h]
    rcases e with ⟨a,b⟩
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [biCoeff, ha, hb]
  map_mul' f g := by
    apply biCoeff_injective
    ext e
    simp only [biCoeff_biSeries, analyticCoefficients_mul, biCoeff_mul]
    congr 1 <;> ext a <;> exact biCoeff_biSeries _ _ |>.symm
  map_zero' := by
    apply biCoeff_injective
    ext e
    have h := analyticCoefficients_const 0
    simp only [map_zero, ite_self] at h
    simp [h, biCoeff, biSeries]
  map_add' f g := by
    apply biCoeff_injective
    ext e
    simp [analyticCoefficients_add, biCoeff, biSeries]
  commutes' a := by
    apply biCoeff_injective
    ext e
    simp only [biCoeff_biSeries, analyticCoefficients_const]
    rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply]
    simp only [Algebra.algebraMap_self]
    rcases e with ⟨k,b⟩
    by_cases hk : k = 0 <;> by_cases hb : b = 0 <;> simp [biCoeff, coeff_C, hk, hb]
lemma analyticCoefficients_congr (f g : analyticFunctionAlgebra)
    (h : f.val =ᶠ[𝓝 0] g.val) : analyticCoefficients f = analyticCoefficients g := by
  apply convergent_expansion_unique _ _ (analyticCoefficients_spec f).1
    (analyticCoefficients_spec g).1
  exact (analyticCoefficients_spec f).2.symm.trans (h.trans (analyticCoefficients_spec g).2)
lemma analyticFormal_congr (f g : analyticFunctionAlgebra)
    (h : f.val =ᶠ[𝓝 0] g.val) : analyticFormal f = analyticFormal g := by
  exact congrArg biSeries (analyticCoefficients_congr f g h)
lemma analyticFormal_constantCoeff (f : analyticFunctionAlgebra) :
    constantCoeff (constantCoeff (analyticFormal f)) = f.val (0,0) := by
  have h := analyticCoefficients_eq_derivative f 0 0
  simpa [analyticFormal, biSeries, constantCoeff_mk, iteratedDeriv_zero] using h
lemma analyticCoefficients_monomial (f : analyticFunctionAlgebra) (e : Exponent) (c : ℂ)
    (heq : f.val =ᶠ[𝓝 0] (fun q => c * q.1 ^ e.1 * q.2 ^ e.2)) :
    analyticCoefficients f = fun p => if p = e then c else 0 := by
  let d : Exponent → ℂ := fun p => if p = e then c else 0
  have hd : ConvergentSeries d := by
    refine ⟨1, zero_lt_one, ?_⟩
    simp only [AbsolutelyConvergentAt, d, apply_ite, norm_zero, one_pow, mul_one]
    exact (hasSum_ite_eq e ‖c‖).summable
  have hde (x z : ℂ) : seriesEval d x z = c * x ^ e.1 * z ^ e.2 := by
    simp [seriesEval, d, ite_mul]
  apply convergent_expansion_unique _ _ (analyticCoefficients_spec f).1 hd
  filter_upwards [(analyticCoefficients_spec f).2, heq] with q hq hqq
  rw [← hq, hde, hqq]
end
end MaximalSeshadri.AnalyticCoordinates
namespace MaximalSeshadri.FormalCoordinates
noncomputable section
open PowerSeries
variable {F A B : Type*} [CommRing F] [CommRing A] [CommRing B]
  [Algebra F A] [Algebra F B]
public def powerSeriesMapEquiv (e : A ≃ₐ[F] B) : PowerSeries A ≃ₐ[F] PowerSeries B :=
  AlgEquiv.ofAlgHom (PowerSeries.mapAlgHom e.toAlgHom)
    (PowerSeries.mapAlgHom e.symm.toAlgHom)
    (by ext f n; simp [PowerSeries.mapAlgHom_apply])
    (by ext f n; simp [PowerSeries.mapAlgHom_apply])
@[simp] lemma powerSeriesMapEquiv_coeff (e : A ≃ₐ[F] B) (f : PowerSeries A) (n : ℕ) :
    coeff n (powerSeriesMapEquiv e f) = e (coeff n f) := by
  change coeff n (PowerSeries.map e.toRingHom f) = _
  exact coeff_map ..
public def binaryEquiv (F : Type*) [CommRing F] :
    MvPowerSeries (Fin 2) F ≃ₐ[F] PowerSeries (PowerSeries F) :=
  (MvPowerSeries.finSuccEquiv F 1).trans (powerSeriesMapEquiv
    ((MvPowerSeries.finSuccEquiv F 0).trans
      (powerSeriesMapEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) F))))
lemma binaryEquiv_coeff (f : MvPowerSeries (Fin 2) F) (a b : ℕ) :
    coeff a (coeff b (binaryEquiv F f)) =
      MvPowerSeries.coeff (Finsupp.cons b (Finsupp.cons a 0)) f := by
  simp only [binaryEquiv, AlgEquiv.trans_apply, powerSeriesMapEquiv_coeff]
  change MvPowerSeries.coeff 0 (coeff a (MvPowerSeries.finSuccEquiv F 0
    (coeff b (MvPowerSeries.finSuccEquiv F 1 f)))) = _
  rw [MvPowerSeries.coeff_coeff_finSuccEquiv, MvPowerSeries.coeff_coeff_finSuccEquiv]
@[simp] lemma binaryEquiv_X_zero :
    binaryEquiv F (MvPowerSeries.X 0) = (PowerSeries.X : PowerSeries (PowerSeries F)) := by
  simp [binaryEquiv, powerSeriesMapEquiv, PowerSeries.mapAlgHom_apply]
@[simp] lemma binaryEquiv_X_one :
    binaryEquiv F (MvPowerSeries.X 1) = PowerSeries.C (PowerSeries.X : PowerSeries F) := by
  unfold binaryEquiv
  rw [AlgEquiv.trans_apply]
  have hx : MvPowerSeries.finSuccEquiv F 1 (MvPowerSeries.X 1) =
      PowerSeries.C (MvPowerSeries.X 0) :=
    MvPowerSeries.finSuccEquiv_X_succ (R := F) (0 : Fin 1)
  rw [hx]
  simp [powerSeriesMapEquiv, PowerSeries.mapAlgHom_apply]
lemma binaryEquiv_constantCoeff (f : MvPowerSeries (Fin 2) F) :
    constantCoeff (constantCoeff (binaryEquiv F f)) = MvPowerSeries.constantCoeff f := by
  have h := binaryEquiv_coeff f 0 0
  simpa using h
end
end MaximalSeshadri.FormalCoordinates
end
end
end
end
section -- MOD 124: OAI.AlgebraicGeometry.Seshadri.Jets.FormalEtale
section
noncomputable section
section
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
public def quotientBaseMap (I : Ideal R) :
    R ⧸ I →ₐ[R] S ⧸ I.map (algebraMap R S) :=
  Ideal.quotientMapₐ _ (Algebra.ofId R S) Ideal.le_comap_map
@[simp] lemma quotientBaseMap_mk (I : Ideal R) (x : R) :
    quotientBaseMap (S := S) I (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk (I.map (algebraMap R S)) (algebraMap R S x) := rfl
lemma quotient_factor_pow_ker_nilpotent (I : Ideal R) (n : ℕ) (hn : 0 < n) :
    IsNilpotent (RingHom.ker
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_self hn.ne') : R ⧸ I ^ n →ₐ[R] R ⧸ I)) := by
  refine ⟨n, ?_⟩
  change RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self hn.ne')) ^ n = 0
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
  exact Ideal.map_quotient_self _
theorem quotientBaseMap_pow_bijective [Algebra.FormallyEtale R S]
    (I : Ideal R) (hI : Function.Bijective (quotientBaseMap (S := S) I))
    (n : ℕ) : Function.Bijective (quotientBaseMap (S := S) (I ^ n)) := by
  classical
  by_cases hn : n = 0
  · subst n
    have hR : I ^ 0 = (⊤ : Ideal R) := by simp
    have hS : (I ^ 0).map (algebraMap R S) = (⊤ : Ideal S) := by
      rw [hR, Ideal.map_top]
    let : Subsingleton (R ⧸ I ^ 0) := Ideal.Quotient.subsingleton_iff.mpr hR
    let : Subsingleton (S ⧸ (I ^ 0).map (algebraMap R S)) :=
      Ideal.Quotient.subsingleton_iff.mpr hS
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  have hn : 0 < n := Nat.pos_of_ne_zero hn
  let J := I.map (algebraMap R S)
  let mapn := quotientBaseMap (S := S) (I ^ n)
  let e : (R ⧸ I) ≃ₐ[R] (S ⧸ J) := AlgEquiv.ofBijective (quotientBaseMap I) hI
  let qR : R ⧸ I ^ n →ₐ[R] R ⧸ I := Ideal.Quotient.factorₐ R (Ideal.pow_le_self hn.ne')
  let qS : S ⧸ (I ^ n).map (algebraMap R S) →ₐ[R] S ⧸ J :=
    Ideal.Quotient.factorₐ R (Ideal.map_mono (Ideal.pow_le_self hn.ne'))
  have hqR : Function.Surjective qR := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk (I ^ n) x, rfl⟩
  have hnR : IsNilpotent (RingHom.ker qR) := quotient_factor_pow_ker_nilpotent I n hn
  have hnS : IsNilpotent (RingHom.ker qS) := by
    refine ⟨n, ?_⟩
    change RingHom.ker (Ideal.Quotient.factor
      (Ideal.map_mono (f := algebraMap R S) (Ideal.pow_le_self (I := I) hn.ne'))) ^ n = 0
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
    rw [← Ideal.map_pow]
    exact Ideal.map_quotient_self _
  let f : S →ₐ[R] R ⧸ I := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ R J)
  let g : S →ₐ[R] R ⧸ I ^ n := Algebra.FormallySmooth.liftOfSurjective f qR hqR hnR
  have hg : qR.comp g = f := Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _
  have hker : (I ^ n).map (algebraMap R S) ≤ RingHom.ker g := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change g (algebraMap R S x) = 0
    rw [g.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let inv : S ⧸ (I ^ n).map (algebraMap R S) →ₐ[R] R ⧸ I ^ n :=
    Ideal.Quotient.liftₐ _ g hker
  have hleft : inv.comp mapn = AlgHom.id R _ := by
    apply Ideal.Quotient.algHom_ext
    ext
  have hmod : qS.comp (mapn.comp g) = qS.comp (Ideal.Quotient.mkₐ R _) := by
    ext x
    have hx := AlgHom.congr_fun hg x
    apply e.symm.injective
    change e.symm (qS (mapn (g x))) = e.symm (Ideal.Quotient.mk J x)
    have hcompat (y : R ⧸ I ^ n) : e.symm (qS (mapn y)) = qR y := by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      change e.symm (e (Ideal.Quotient.mk I y)) = Ideal.Quotient.mk I y
      exact e.symm_apply_apply _
    rw [hcompat]
    exact hx
  have hright' : mapn.comp g = Ideal.Quotient.mkₐ R _ :=
    Algebra.FormallyUnramified.lift_unique' qS hnS _ _ hmod
  have hright : mapn.comp inv = AlgHom.id R _ := by
    apply Ideal.Quotient.algHom_ext
    exact hright'
  exact ⟨fun x y h => by
    change mapn x = mapn y at h
    calc
      x = inv (mapn x) := (AlgHom.congr_fun hleft x).symm
      _ = inv (mapn y) := congrArg inv h
      _ = y := AlgHom.congr_fun hleft y,
    fun y => ⟨inv y, AlgHom.congr_fun hright y⟩⟩
end
noncomputable section
open IsLocalRing
variable {F R S : Type*} [Field F] [CommRing R] [CommRing S]
  [Algebra F R] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
  [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
lemma quotientBaseMap_maximal_bijective
    (hmax : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (ρ : S →ₐ[F] F) :
    Function.Bijective (quotientBaseMap (S := S) (maximalIdeal R)) := by
  have hρ : Function.Surjective ρ := fun c => ⟨algebraMap F S c, by simp⟩
  have hker : RingHom.ker ρ = maximalIdeal S :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    have hmem : algebraMap R S (x - y) ∈ maximalIdeal S := by
      rw [← hmax]
      have hh := Ideal.Quotient.eq.mp h
      change algebraMap R S x - algebraMap R S y ∈ _ at hh
      simpa only [map_sub] using hh
    have hc : x - y ∈ (maximalIdeal S).comap (algebraMap R S) := hmem
    rwa [maximalIdeal_comap] at hc
  · intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk _ (algebraMap F R (ρ y)), ?_⟩
    apply Ideal.Quotient.eq.mpr
    rw [hmax, ← hker]
    change ρ (algebraMap R S (algebraMap F R (ρ y)) - y) = 0
    rw [← IsScalarTower.algebraMap_apply F R S]
    simp
theorem local_etale_jet_equiv [Algebra.EssFiniteType R S]
    [Algebra.FormallyEtale R S] (ρ : S →ₐ[F] F) (n : ℕ) :
    Nonempty ((R ⧸ (maximalIdeal R) ^ n) ≃ₐ[R]
      (S ⧸ (maximalIdeal S) ^ n)) := by
  have hmax : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S :=
    Algebra.FormallyUnramified.map_maximalIdeal
  have hbij := quotientBaseMap_pow_bijective (maximalIdeal R)
    (quotientBaseMap_maximal_bijective hmax ρ) n
  have heq : ((maximalIdeal R) ^ n).map (algebraMap R S) = (maximalIdeal S) ^ n := by
    rw [Ideal.map_pow, hmax]
  exact ⟨(AlgEquiv.ofBijective _ hbij).trans (Ideal.quotientEquivAlgOfEq R heq)⟩
end
noncomputable section
open IsLocalRing
variable {F R S : Type*} [Field F] [CommRing R] [CommRing S]
  [Algebra F R] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
public instance rationalKer_isMaximal (ρ : S →ₐ[F] F) : (RingHom.ker ρ).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective ρ
    (fun c => ⟨algebraMap F S c, by simp⟩)
public def rationalLocalMap (ρ : S →ₐ[F] F) :
    Localization.AtPrime (RingHom.ker ρ) →ₐ[F] F :=
  IsLocalization.liftAlgHom (f := ρ) fun u : (RingHom.ker ρ).primeCompl =>
    isUnit_iff_ne_zero.mpr (fun h => u.2 h)
theorem etale_rational_jet_equiv [Algebra.EssFiniteType R S]
    [Algebra.FormallyEtale R S] (ρ : S →ₐ[F] F) (n : ℕ) :
    Nonempty ((R ⧸ ((RingHom.ker ρ).under R) ^ n) ≃ₐ[F]
      (S ⧸ (RingHom.ker ρ) ^ n)) := by
  let q := RingHom.ker ρ
  let p := q.under R
  have hρ : Function.Surjective ρ := fun c => ⟨algebraMap F S c, by simp⟩
  let : q.IsMaximal := RingHom.ker_isMaximal_of_surjective ρ hρ
  have hp : p = RingHom.ker (ρ.comp (IsScalarTower.toAlgHom F R S)) := rfl
  let : p.IsMaximal := by
    rw [hp]
    exact RingHom.ker_isMaximal_of_surjective _
      (fun c => ⟨algebraMap F R c, by simp⟩)
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let : Algebra Rp Sq := Localization.AtPrime.algebraOfLiesOver p q
  let : Algebra.EssFiniteType Rp Sq := Algebra.EssFiniteType.of_comp R Rp Sq
  let : Algebra.FormallyEtale R Sq := Algebra.FormallyEtale.comp R S Sq
  let : Algebra.FormallyEtale Rp Sq := Algebra.FormallyEtale.of_restrictScalars (R := R)
  obtain ⟨e⟩ := local_etale_jet_equiv (R := Rp) (S := Sq) (rationalLocalMap ρ) n
  exact ⟨((IsLocalization.AtPrime.equivQuotMaximalIdealPow p Rp n).restrictScalars F).trans
    ((e.restrictScalars F).trans
      ((IsLocalization.AtPrime.equivQuotMaximalIdealPow q Sq n).restrictScalars F).symm)⟩
end
noncomputable section
open MvPolynomial
variable {σ F S : Type*} [Field F] [CommRing S] [Algebra F S]
public def specializeTaylor (n : ℕ) (τ : S →ₐ[F] JetAlgebra σ S n) (ρ : S →ₐ[F] F) :
    S →ₐ[F] JetAlgebra σ F n :=
  (mapJetAlgebra ρ n).comp τ
lemma specializeTaylor_augment (n : ℕ) (hn : 0 < n)
    (τ : S →ₐ[F] JetAlgebra σ S n) (hτ : ∀ s, jetAugment n hn (τ s) = s)
    (ρ : S →ₐ[F] F) (s : S) :
    jetAugment n hn (specializeTaylor n τ ρ s) = ρ s := by
  rw [specializeTaylor, AlgHom.comp_apply, jetAugment_map, hτ]
lemma specializeTaylor_ker_le (n : ℕ) (hn : 0 < n)
    (τ : S →ₐ[F] JetAlgebra σ S n) (hτ : ∀ s, jetAugment n hn (τ s) = s)
    (ρ : S →ₐ[F] F) :
    (RingHom.ker ρ)^n ≤ RingHom.ker (specializeTaylor n τ ρ) := by
  rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow]
  apply le_antisymm _ bot_le
  calc
    ((RingHom.ker ρ).map (specializeTaylor n τ ρ))^n ≤
        (RingHom.ker (jetAugment (σ := σ) (R := F) n hn))^n := by
      refine Ideal.pow_right_mono ?_ n
      rw [Ideal.map_le_iff_le_comap]
      intro s hs
      change jetAugment n hn (specializeTaylor n τ ρ s) = 0
      rw [specializeTaylor_augment n hn τ hτ]
      exact hs
    _ = ⊥ := jetAugment_ker_pow n hn
variable [Algebra (MvPolynomial σ F) S] [IsScalarTower F (MvPolynomial σ F) S]
lemma specializeTaylor_coordinate (n : ℕ) (τ : S →ₐ[F] JetAlgebra σ S n)
    (hcoord : ∀ i, τ (algebraMap (MvPolynomial σ F) S (X i)) =
      algebraMap S (JetAlgebra σ S n) (algebraMap (MvPolynomial σ F) S (X i)) +
        Ideal.Quotient.mk _ (X i)) (ρ : S →ₐ[F] F) :
    (specializeTaylor n τ ρ).comp (IsScalarTower.toAlgHom F (MvPolynomial σ F) S) =
      (Ideal.Quotient.mkₐ F _).comp (polynomialTranslate
        (fun i => ρ (algebraMap (MvPolynomial σ F) S (X i)))).toAlgHom := by
  ext i
  change mapJetAlgebra ρ n (τ (algebraMap (MvPolynomial σ F) S (X i))) = _
  rw [hcoord, map_add]
  change Ideal.Quotient.mk _ (MvPolynomial.map ρ.toRingHom
    (C (algebraMap (MvPolynomial σ F) S (X i)))) +
    Ideal.Quotient.mk _ (MvPolynomial.map ρ.toRingHom (X i)) = _
  simp [polynomialTranslate, add_comm]
lemma specializeTaylor_surjective (n : ℕ) (τ : S →ₐ[F] JetAlgebra σ S n)
    (hcoord : ∀ i, τ (algebraMap (MvPolynomial σ F) S (X i)) =
      algebraMap S (JetAlgebra σ S n) (algebraMap (MvPolynomial σ F) S (X i)) +
        Ideal.Quotient.mk _ (X i)) (ρ : S →ₐ[F] F) :
    Function.Surjective (specializeTaylor n τ ρ) := by
  have h := specializeTaylor_coordinate n τ hcoord ρ
  have hs : Function.Surjective ((specializeTaylor n τ ρ).comp
      (IsScalarTower.toAlgHom F (MvPolynomial σ F) S)) := by
    rw [h]
    exact Ideal.Quotient.mk_surjective.comp (polynomialTranslate _).surjective
  exact Function.Surjective.of_comp hs
theorem regularTaylor_detects_ideal_power [Finite σ] [Algebra.FormallyEtale (MvPolynomial σ F) S]
    [Algebra.EssFiniteType (MvPolynomial σ F) S]
    (n : ℕ) (hn : 0 < n) (τ : S →ₐ[F] JetAlgebra σ S n)
    (hτ : ∀ s, jetAugment n hn (τ s) = s)
    (hcoord : ∀ i, τ (algebraMap (MvPolynomial σ F) S (X i)) =
      algebraMap S (JetAlgebra σ S n) (algebraMap (MvPolynomial σ F) S (X i)) +
        Ideal.Quotient.mk _ (X i)) (ρ : S →ₐ[F] F) :
    RingHom.ker (specializeTaylor n τ ρ) = (RingHom.ker ρ)^n := by
  classical
  let I := (RingHom.ker ρ)^n
  let ψ : (S ⧸ I) →ₐ[F] JetAlgebra σ F n :=
    Ideal.Quotient.liftₐ I (specializeTaylor n τ ρ)
      (specializeTaylor_ker_le n hn τ hτ ρ)
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨s, hs⟩ := specializeTaylor_surjective n τ hcoord ρ y
    exact ⟨Ideal.Quotient.mk I s, hs⟩
  let x : σ → F := fun i => ρ (algebraMap (MvPolynomial σ F) S (X i))
  have hres : (RingHom.ker ρ).under (MvPolynomial σ F) = RingHom.ker (eval x) := by
    have heq : ρ.toRingHom.comp (algebraMap (MvPolynomial σ F) S) = eval x := by
      apply ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, eval_C]
        change ρ (algebraMap (MvPolynomial σ F) S (algebraMap F (MvPolynomial σ F) c)) = c
        rw [← IsScalarTower.algebraMap_apply F (MvPolynomial σ F) S]
        exact ρ.commutes c
      · intro i
        exact (eval_X (f := x) i).symm
    change RingHom.ker (ρ.toRingHom.comp (algebraMap (MvPolynomial σ F) S)) = _
    rw [heq]
  obtain ⟨e⟩ := etale_rational_jet_equiv (R := MvPolynomial σ F) ρ n
  let e' : (S ⧸ I) ≃ₗ[F] (JetIndex σ n → F) :=
    e.symm.toLinearEquiv.trans
      (((Ideal.quotientEquivAlgOfEq F (congrArg (fun J => J ^ n) hres)).toLinearEquiv).trans
        (polynomialJetEquivAt x n))
  let e'' : JetAlgebra σ F n ≃ₗ[F] (JetIndex σ n → F) := polynomialJetEquiv n
  let : FiniteDimensional F (JetIndex σ n → F) := Module.Finite.pi
  let : FiniteDimensional F (S ⧸ I) := Module.Finite.equiv e'.symm
  let : FiniteDimensional F (JetAlgebra σ F n) := Module.Finite.equiv e''.symm
  have hinj : Function.Injective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (e'.finrank_eq.trans e''.finrank_eq.symm) (f := ψ.toLinearMap)).mpr hsurj
  apply le_antisymm _ (specializeTaylor_ker_le n hn τ hτ ρ)
  intro s hs
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hinj
  change specializeTaylor n τ ρ s = ψ 0
  rw [map_zero]
  exact hs
end
noncomputable section
open MvPolynomial
variable {σ F S : Type*} [Finite σ] [Field F] [CommRing S] [Algebra F S]
public def regularTaylorCoeffs (n : ℕ) (τ : S →ₐ[F] JetAlgebra σ S n) :
    S →ₗ[F] (JetIndex σ n → S) :=
  ((polynomialJetEquiv (σ := σ) (R := S) n).toLinearMap.restrictScalars F).comp τ.toLinearMap
lemma specializedTaylor_coeff (n : ℕ) (τ : S →ₐ[F] JetAlgebra σ S n)
    (ρ : S →ₐ[F] F) (s : S) (d : JetIndex σ n) :
    polynomialJetEquiv n (specializeTaylor n τ ρ s) d =
      ρ (regularTaylorCoeffs n τ s d) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (τ s)
  change polynomialJetEquiv n (mapJetAlgebra ρ n (τ s)) d =
    ρ (polynomialJetEquiv n (τ s) d)
  rw [← hp, mapJetAlgebra_mk, polynomialJetEquiv_mk, polynomialJetEquiv_mk]
  exact coeff_map _ _ _
variable [Algebra (MvPolynomial σ F) S] [IsScalarTower F (MvPolynomial σ F) S]
theorem regularTaylor_vanishing_iff [Algebra.FormallyEtale (MvPolynomial σ F) S]
    [Algebra.EssFiniteType (MvPolynomial σ F) S]
    (n : ℕ) (hn : 0 < n) (τ : S →ₐ[F] JetAlgebra σ S n)
    (hτ : ∀ s, jetAugment n hn (τ s) = s)
    (hcoord : ∀ i, τ (algebraMap (MvPolynomial σ F) S (X i)) =
      algebraMap S (JetAlgebra σ S n) (algebraMap (MvPolynomial σ F) S (X i)) +
        Ideal.Quotient.mk _ (X i)) (ρ : S →ₐ[F] F) (s : S) :
    s ∈ (RingHom.ker ρ)^n ↔ ∀ d, ρ (regularTaylorCoeffs n τ s d) = 0 := by
  rw [← regularTaylor_detects_ideal_power n hn τ hτ hcoord ρ]
  change specializeTaylor n τ ρ s = 0 ↔ _
  rw [← (polynomialJetEquiv (σ := σ) (R := F) n).map_eq_zero_iff]
  rw [funext_iff]
  exact forall_congr' fun d => by rw [specializedTaylor_coeff]; rfl
end
noncomputable section
open MvPolynomial
variable {σ F S : Type*} [Finite σ] [Field F] [CommRing S] [Algebra F S]
  [Algebra (MvPolynomial σ F) S] [IsScalarTower F (MvPolynomial σ F) S]
  [Algebra.FormallyEtale (MvPolynomial σ F) S]
  [Algebra.EssFiniteType (MvPolynomial σ F) S]
theorem exists_regular_jet_coeffs (n : ℕ) (hn : 0 < n) :
    ∃ D : S →ₗ[F] (JetIndex σ n → S),
      ∀ (ρ : S →ₐ[F] F) s, s ∈ (RingHom.ker ρ)^n ↔ ∀ d, ρ (D s d) = 0 := by
  obtain ⟨τ, hτ, hcoord⟩ := exists_regular_taylor (σ := σ) (F := F) (S := S) n hn
  exact ⟨regularTaylorCoeffs n τ, regularTaylor_vanishing_iff n hn τ hτ hcoord⟩
end
end MaximalSeshadri.AlgebraicJets
end
end
end
end
section -- MOD 125: OAI.AlgebraicGeometry.Seshadri.Analytic.CoordinateJets
section
noncomputable section
section
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open scoped Topology
open Filter PowerSeries
open MaximalSeshadri.FormalCoordinates
public def analyticFirst : analyticFunctionAlgebra := ⟨Prod.fst, analyticAt_fst⟩
public def analyticSecond : analyticFunctionAlgebra := ⟨Prod.snd, analyticAt_snd⟩
lemma analyticFormal_first : analyticFormal analyticFirst = C (X : PowerSeries ℂ) := by
  have hc := analyticCoefficients_monomial analyticFirst (1,0) 1 (by
    apply Filter.Eventually.of_forall
    intro z
    simp [analyticFirst])
  apply biCoeff_injective
  ext e
  change biCoeff (biSeries (analyticCoefficients analyticFirst)) e = _
  rw [biCoeff_biSeries, hc]
  rcases e with ⟨a,b⟩
  by_cases hb : b = 0 <;> simp [biCoeff, coeff_C, coeff_X, hb, Prod.ext_iff]
lemma analyticFormal_second : analyticFormal analyticSecond = (X : BiSeries) := by
  have hc := analyticCoefficients_monomial analyticSecond (0,1) 1 (by
    apply Filter.Eventually.of_forall
    intro z
    simp [analyticSecond])
  apply biCoeff_injective
  ext e
  change biCoeff (biSeries (analyticCoefficients analyticSecond)) e = _
  rw [biCoeff_biSeries, hc]
  rcases e with ⟨a,b⟩
  by_cases hb : b = 1 <;> simp [biCoeff, coeff_X, hb, Prod.ext_iff]
variable {S : Type*} [CommRing S] [Algebra ℂ S]
public def analyticPullback (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0) : S →ₐ[ℂ] analyticFunctionAlgebra where
  toFun s := ⟨fun z => q z s, hq s⟩
  map_one' := Subtype.ext (funext fun z => (q z).map_one)
  map_mul' s t := Subtype.ext (funext fun z => (q z).map_mul s t)
  map_zero' := Subtype.ext (funext fun z => (q z).map_zero)
  map_add' s t := Subtype.ext (funext fun z => (q z).map_add s t)
  commutes' c := Subtype.ext (funext fun z => (q z).commutes c)
public def analyticTaylor (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0) :
    S →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ :=
  (binaryEquiv ℂ).symm.toAlgHom.comp (analyticFormal.comp (analyticPullback q hq))
lemma analyticTaylor_constantCoeff (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0) (s : S) :
    MvPowerSeries.constantCoeff (analyticTaylor q hq s) = q 0 s := by
  rw [← binaryEquiv_constantCoeff]
  simp only [analyticTaylor, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.apply_symm_apply]
  exact analyticFormal_constantCoeff _
lemma analyticTaylor_affineFirst (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0) (s : S) (c : ℂ)
    (hs : ∀ᶠ z in 𝓝 0, q z s = c + z.1) :
    analyticTaylor q hq s = MvPowerSeries.C c + MvPowerSeries.X 1 := by
  apply (binaryEquiv ℂ).injective
  simp only [analyticTaylor, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.apply_symm_apply, map_add, binaryEquiv_X_one]
  have heq : analyticFormal (analyticPullback q hq s) =
      analyticFormal (algebraMap ℂ analyticFunctionAlgebra c + analyticFirst) :=
    analyticFormal_congr _ _ hs
  rw [heq, map_add, analyticFormal_first, AlgHom.commutes]
  congr 1
  exact ((binaryEquiv ℂ).commutes c).symm
lemma analyticTaylor_affineSecond (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0) (s : S) (c : ℂ)
    (hs : ∀ᶠ z in 𝓝 0, q z s = c + z.2) :
    analyticTaylor q hq s = MvPowerSeries.C c + MvPowerSeries.X 0 := by
  apply (binaryEquiv ℂ).injective
  simp only [analyticTaylor, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.apply_symm_apply, map_add, binaryEquiv_X_zero]
  have heq : analyticFormal (analyticPullback q hq s) =
      analyticFormal (algebraMap ℂ analyticFunctionAlgebra c + analyticSecond) :=
    analyticFormal_congr _ _ hs
  rw [heq, map_add, analyticFormal_second, AlgHom.commutes]
  congr 1
  exact ((binaryEquiv ℂ).commutes c).symm
end
end MaximalSeshadri.AnalyticCoordinates
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open MvPolynomial
variable {σ F S : Type*} [Finite σ] [Field F] [CommRing S] [Algebra F S]
  [Algebra (MvPolynomial σ F) S] [IsScalarTower F (MvPolynomial σ F) S]
omit [Finite σ] in
lemma jetChart_unique [Algebra.FormallyUnramified (MvPolynomial σ F) S]
    (n : ℕ) (hn : 0 < n)
    (τ₁ τ₂ : S →ₐ[F] JetAlgebra σ F n)
    (hc : τ₁.comp (IsScalarTower.toAlgHom F (MvPolynomial σ F) S) =
      τ₂.comp (IsScalarTower.toAlgHom F (MvPolynomial σ F) S))
    (haug : ∀ s, jetAugment n hn (τ₁ s) = jetAugment n hn (τ₂ s)) : τ₁ = τ₂ := by
  let β := τ₁.comp (IsScalarTower.toAlgHom F (MvPolynomial σ F) S)
  let : Algebra (MvPolynomial σ F) (JetAlgebra σ F n) := β.toRingHom.toAlgebra
  let f₁ : S →ₐ[MvPolynomial σ F] JetAlgebra σ F n :=
    { τ₁.toRingHom with commutes' := fun _ => rfl }
  let f₂ : S →ₐ[MvPolynomial σ F] JetAlgebra σ F n :=
    { τ₂.toRingHom with commutes' := fun p => (AlgHom.congr_fun hc p).symm }
  have heq := Algebra.FormallyUnramified.lift_unique_of_ringHom
    (R := MvPolynomial σ F) (jetAugment (σ := σ) (R := F) n hn).toRingHom
    (jetAugment_ker_nilpotent n hn) f₁ f₂ (RingHom.ext haug)
  apply AlgHom.ext
  intro s
  have hs : f₁ s = f₂ s := AlgHom.congr_fun heq s
  exact hs
public def formalTrunc (n : ℕ) : MvPowerSeries σ F →ₐ[F] JetAlgebra σ F n :=
  (MvPowerSeries.truncTotalAlgHom σ F n).restrictScalars F
lemma formalTrunc_augment (n : ℕ) (hn : 0 < n) (f : MvPowerSeries σ F) :
    jetAugment n hn (formalTrunc n f) = MvPowerSeries.constantCoeff f := by
  change jetAugment n hn (Ideal.Quotient.mk _ (MvPowerSeries.truncTotal n f)) = _
  rw [jetAugment_mk, MvPowerSeries.constantCoeff_truncTotal_eq_ite, if_pos hn]
lemma formalTrunc_polynomial (n : ℕ) (p : MvPolynomial σ F) :
    formalTrunc n (p : MvPowerSeries σ F) = Ideal.Quotient.mk _ p :=
  (MvPowerSeries.truncTotalAlgHom σ F n).commutes p
variable [Algebra.FormallyEtale (MvPolynomial σ F) S]
  [Algebra.EssFiniteType (MvPolynomial σ F) S]
theorem formalTaylor_detects_ideal_power
    (ρ : S →ₐ[F] F) (τ : S →ₐ[F] MvPowerSeries σ F)
    (hconst : ∀ s, MvPowerSeries.constantCoeff (τ s) = ρ s)
    (hcoord : ∀ i, τ (algebraMap (MvPolynomial σ F) S (X i)) =
      MvPowerSeries.C (ρ (algebraMap (MvPolynomial σ F) S (X i))) + MvPowerSeries.X i)
    (n : ℕ) (hn : 0 < n) :
    RingHom.ker ((formalTrunc n).comp τ) = (RingHom.ker ρ)^n := by
  obtain ⟨g, hg, hgc⟩ := exists_regular_taylor (σ := σ) (F := F) (S := S) n hn
  have heq : (formalTrunc n).comp τ = specializeTaylor n g ρ := by
    apply jetChart_unique n hn
    · rw [specializeTaylor_coordinate n g hgc ρ]
      ext i
      change formalTrunc n (τ (algebraMap (MvPolynomial σ F) S (X i))) = _
      rw [hcoord]
      have hpoly := formalTrunc_polynomial n
        (C (ρ (algebraMap (MvPolynomial σ F) S (X i))) + X i)
      simpa [polynomialTranslate, add_comm] using hpoly
    · intro s
      rw [AlgHom.comp_apply, formalTrunc_augment n hn, hconst,
        specializeTaylor_augment n hn g hg]
  rw [heq]
  exact regularTaylor_detects_ideal_power n hn g hg hgc ρ
theorem formalTaylor_injective [IsNoetherianRing S] [IsDomain S]
    (ρ : S →ₐ[F] F) (τ : S →ₐ[F] MvPowerSeries σ F)
    (hconst : ∀ s, MvPowerSeries.constantCoeff (τ s) = ρ s)
    (hcoord : ∀ i, τ (algebraMap (MvPolynomial σ F) S (X i)) =
      MvPowerSeries.C (ρ (algebraMap (MvPolynomial σ F) S (X i))) + MvPowerSeries.X i) :
    Function.Injective τ := by
  apply (injective_iff_map_eq_zero τ).mpr
  intro s hs
  have hproper : RingHom.ker ρ ≠ ⊤ := RingHom.ker_ne_top _
  have hmem : s ∈ ⨅ n : ℕ, (RingHom.ker ρ)^n := by
    rw [Ideal.mem_iInf]
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · rw [← formalTaylor_detects_ideal_power ρ τ hconst hcoord n (Nat.pos_of_ne_zero hn)]
      change formalTrunc n (τ s) = 0
      rw [hs, map_zero]
  have hsep : (⨅ n : ℕ, (RingHom.ker ρ)^n) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isDomain (I := RingHom.ker ρ) hproper
  rw [hsep] at hmem
  exact hmem
end
end MaximalSeshadri.AlgebraicJets
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open scoped Topology
open MaximalSeshadri.AlgebraicJets
variable {S : Type*} [CommRing S] [Algebra ℂ S]
  [Algebra (MvPolynomial (Fin 2) ℂ) S] [IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) S]
  [Algebra.FormallyEtale (MvPolynomial (Fin 2) ℂ) S]
  [Algebra.EssFiniteType (MvPolynomial (Fin 2) ℂ) S]
omit [IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) S]
  [Algebra.FormallyEtale (MvPolynomial (Fin 2) ℂ) S]
  [Algebra.EssFiniteType (MvPolynomial (Fin 2) ℂ) S] in
lemma analyticTaylor_coordinates
    (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0)
    (hc : ∀ᶠ z in 𝓝 0, ∀ i : Fin 2,
      q z (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) =
      q 0 (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) +
        (if i = 0 then z.2 else z.1)) (i : Fin 2) :
    analyticTaylor q hq (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) =
      MvPowerSeries.C (q 0 (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i))) +
        MvPowerSeries.X i := by
  fin_cases i
  · apply analyticTaylor_affineSecond
    filter_upwards [hc] with z hz
    simpa using hz 0
  · apply analyticTaylor_affineFirst
    filter_upwards [hc] with z hz
    simpa using hz 1
theorem analyticTaylor_detects_ideal_power
    (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0)
    (hc : ∀ᶠ z in 𝓝 0, ∀ i : Fin 2,
      q z (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) =
      q 0 (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) +
        (if i = 0 then z.2 else z.1)) (n : ℕ) (hn : 0 < n) :
    RingHom.ker ((formalTrunc n).comp (analyticTaylor q hq)) = (RingHom.ker (q 0))^n :=
  formalTaylor_detects_ideal_power (q 0) (analyticTaylor q hq)
    (analyticTaylor_constantCoeff q hq) (analyticTaylor_coordinates q hq hc) n hn
theorem analyticTaylor_injective [IsNoetherianRing S] [IsDomain S]
    (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0)
    (hc : ∀ᶠ z in 𝓝 0, ∀ i : Fin 2,
      q z (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) =
      q 0 (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) +
        (if i = 0 then z.2 else z.1)) :
    Function.Injective (analyticTaylor q hq) :=
  formalTaylor_injective (q 0) (analyticTaylor q hq)
    (analyticTaylor_constantCoeff q hq) (analyticTaylor_coordinates q hq hc)
end
end MaximalSeshadri.AnalyticCoordinates
end
end
end
end
section -- MOD 126: OAI.AlgebraicGeometry.Seshadri.Jets.FormalAdic
section
noncomputable section
section
namespace MaximalSeshadri.FormalAdic
noncomputable section
open IsLocalRing
variable {σ R : Type*} [Finite σ] [CommRing R]
lemma completion_eval_kernel (I : Ideal R) (hI : I.FG) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ I n).toRingHom =
      (I.map (algebraMap R (AdicCompletion I R))) ^ n := by
  ext x
  have h := AdicCompletion.pow_smul_top_eq_ker_eval (M := R) (n := n) hI
  have heval : AdicCompletion.evalₐ I n x = 0 ↔ AdicCompletion.eval I R n x = 0 := by
    let e := Ideal.quotientEquivAlgOfEq R (show (I ^ n • ⊤ : Ideal R) = I ^ n by simp)
    dsimp only [AdicCompletion.evalₐ, AlgHom.comp_apply, AlgHom.ofLinearMap_apply]
    exact map_eq_zero_iff e e.injective
  change AdicCompletion.evalₐ I n x = 0 ↔ _
  rw [heval, ← LinearMap.mem_ker, ← h]
  rw [← Ideal.map_pow]
  simp
lemma trunc_eq_completion_eval (n : ℕ) :
    (MvPowerSeries.truncTotalAlgHom σ R n).toRingHom =
      (AdicCompletion.evalₐ (MvPolynomial.idealOfVars σ R) n).toRingHom.comp
        (MvPowerSeries.toAdicCompletionAlgEquiv σ R).toRingHom := by
  apply RingHom.ext
  intro f
  change (MvPowerSeries.truncTotalAlgHom σ R n) f =
    AdicCompletion.evalₐ _ n (MvPowerSeries.toAdicCompletion σ R f)
  unfold MvPowerSeries.toAdicCompletion
  erw [AdicCompletion.evalₐ_liftAlgHom]
  intro m n h
  apply AlgHom.ext
  intro p
  simpa [Ideal.Quotient.mk_eq_mk_iff_sub_mem] using
    MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars h (le_refl _) p
omit [Finite σ] in
lemma polynomials_map_vars :
    (MvPolynomial.idealOfVars σ R).map
        (algebraMap (MvPolynomial σ R) (MvPowerSeries σ R)) =
      Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R)) := by
  rw [MvPolynomial.idealOfVars, Ideal.map_span]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (MvPolynomial.coe_X i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, ⟨i, rfl⟩, MvPolynomial.coe_X i⟩
lemma trunc_kernel (n : ℕ) :
    RingHom.ker (MvPowerSeries.truncTotalAlgHom σ R n).toRingHom =
      (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))) ^ n := by
  let e := MvPowerSeries.toAdicCompletionAlgEquiv σ R
  rw [trunc_eq_completion_eval, ← RingHom.comap_ker,
    completion_eval_kernel _ (MvPolynomial.idealOfVars_fg σ R)]
  have he : (algebraMap (MvPolynomial σ R) (AdicCompletion (MvPolynomial.idealOfVars σ R)
      (MvPolynomial σ R))) = e.toRingHom.comp
      (algebraMap (MvPolynomial σ R) (MvPowerSeries σ R)) := by
    apply RingHom.ext
    intro p
    exact (e.commutes p).symm
  rw [he, ← Ideal.map_map, ← Ideal.map_pow]
  change (Ideal.map e.toRingHom _).comap e.toRingHom = _
  rw [Ideal.comap_map_of_bijective e.toRingHom e.bijective, polynomials_map_vars]
variable {K : Type*} [Field K]
omit [Finite σ] in
lemma maximalIdeal_eq_ker_constantCoeff :
    maximalIdeal (MvPowerSeries σ K) =
      RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries σ K →+* K) := by
  ext f
  rw [mem_maximalIdeal, mem_nonunits_iff, RingHom.mem_ker, MvPowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not]
lemma maximalIdeal_eq_vars :
    maximalIdeal (MvPowerSeries σ K) =
      Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ K)) := by
  rw [← pow_one (Ideal.span _), ← trunc_kernel]
  ext f
  rw [maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker, RingHom.mem_ker]
  change _ ↔ Ideal.Quotient.mk _ (MvPowerSeries.truncTotal 1 f) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_pow_idealOfVars_iff']
  constructor
  · intro hf d hd
    have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    rw [MvPowerSeries.coeff_truncTotal _ hd, hd0]
    exact hf
  · intro hf
    simpa [MvPowerSeries.coeff_truncTotal _ (show (0 : σ →₀ ℕ).degree < 1 by simp)]
      using hf 0 (by simp)
lemma trunc_kernel_maximalIdeal (n : ℕ) :
    RingHom.ker (MvPowerSeries.truncTotalAlgHom σ K n).toRingHom =
      maximalIdeal (MvPowerSeries σ K) ^ n := by
  rw [trunc_kernel, maximalIdeal_eq_vars]
end
end MaximalSeshadri.FormalAdic
namespace MaximalSeshadri.LocalComparison
noncomputable section
open IsLocalRing
variable {R S : Type*} [CommRing R] [CommRing S]
lemma comap_extension_sup (f : R →+* S) (a : Ideal R) (b : Ideal S) (n : ℕ)
    (hs : Function.Surjective ((Ideal.Quotient.mk (b ^ n)).comp f))
    (hk : RingHom.ker ((Ideal.Quotient.mk (b ^ n)).comp f) = a ^ n)
    (I : Ideal R) :
    (I.map f ⊔ b ^ n).comap f = I ⊔ a ^ n := by
  have hq := Ideal.comap_map_of_surjective' (Ideal.Quotient.mk (b ^ n))
    Ideal.Quotient.mk_surjective (I.map f)
  rw [Ideal.mk_ker] at hq
  rw [← hq, Ideal.comap_comap, Ideal.map_map,
    Ideal.comap_map_of_surjective' _ hs, hk]
lemma adicClosed [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R) :
    (⨅ n : ℕ, I ⊔ maximalIdeal R ^ n) = I := by
  by_cases hI : I = ⊤
  · simp [hI]
  let : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  let : IsLocalRing (R ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  apply le_antisymm
  · intro x hx
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hx' : Ideal.Quotient.mk I x ∈
        (⨅ n : ℕ, maximalIdeal (R ⧸ I) ^ n) := by
      rw [Submodule.mem_iInf] at hx ⊢
      intro n
      have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) (hx n)
      rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq,
        Ideal.map_pow, map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at h
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top] at hx'
    exact hx'
  · exact le_iInf fun n => le_sup_left
theorem contractExtension [IsNoetherianRing R] [IsLocalRing R]
    (f : R →+* S) (b : Ideal S)
    (hs : ∀ n : ℕ, Function.Surjective ((Ideal.Quotient.mk (b ^ n)).comp f))
    (hk : ∀ n : ℕ, RingHom.ker ((Ideal.Quotient.mk (b ^ n)).comp f) =
      maximalIdeal R ^ n) (I : Ideal R) :
    (I.map f).comap f = I := by
  apply le_antisymm
  · calc
      (I.map f).comap f ≤ ⨅ n : ℕ, I ⊔ maximalIdeal R ^ n := by
        apply le_iInf
        intro n
        rw [← comap_extension_sup f (maximalIdeal R) b n (hs n) (hk n) I]
        exact Ideal.comap_mono le_sup_left
      _ = I := adicClosed I
  · exact Ideal.le_comap_map
lemma quotientMap_surjective_of_finiteJet (f : R →+* S) (b : Ideal S)
    (I : Ideal R) (N : ℕ)
    (hs : Function.Surjective ((Ideal.Quotient.mk (b ^ N)).comp f))
    (hN : b ^ N ≤ I.map f) :
    Function.Surjective (Ideal.quotientMap (I.map f) f Ideal.le_comap_map) := by
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, hx⟩ := hs (Ideal.Quotient.mk (b ^ N) y)
  refine ⟨Ideal.Quotient.mk I x, ?_⟩
  rw [Ideal.quotientMap_mk]
  apply Ideal.Quotient.eq.mpr
  apply hN
  exact Ideal.Quotient.eq.mp hx
public def quotientEquiv [IsNoetherianRing R] [IsLocalRing R]
    {K : Type*} [CommRing K] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (b : Ideal S)
    (hs : ∀ n : ℕ, Function.Surjective ((Ideal.Quotient.mk (b ^ n)).comp f.toRingHom))
    (hk : ∀ n : ℕ, RingHom.ker ((Ideal.Quotient.mk (b ^ n)).comp f.toRingHom) =
      maximalIdeal R ^ n) (I : Ideal R) (N : ℕ)
    (hN : b ^ N ≤ I.map f.toRingHom) :
    (R ⧸ I) ≃ₐ[K] (S ⧸ I.map f.toRingHom) := by
  apply AlgEquiv.ofBijective (Ideal.quotientMapₐ (I.map f.toRingHom) f Ideal.le_comap_map)
  constructor
  · exact Ideal.quotientMap_injective' (f := f.toRingHom)
      (H := Ideal.le_comap_map) (contractExtension f.toRingHom b hs hk I).le
  · exact quotientMap_surjective_of_finiteJet f.toRingHom b I N (hs N) hN
theorem colength_eq [IsNoetherianRing R] [IsLocalRing R]
    {K : Type*} [Field K] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (b : Ideal S)
    (hs : ∀ n : ℕ, Function.Surjective ((Ideal.Quotient.mk (b ^ n)).comp f.toRingHom))
    (hk : ∀ n : ℕ, RingHom.ker ((Ideal.Quotient.mk (b ^ n)).comp f.toRingHom) =
      maximalIdeal R ^ n) (I : Ideal R) (N : ℕ)
    (hN : b ^ N ≤ I.map f.toRingHom) :
    Module.finrank K (R ⧸ I) = Module.finrank K (S ⧸ I.map f.toRingHom) :=
  (quotientEquiv f b hs hk I N hN).toLinearEquiv.finrank_eq
lemma exists_pow_le_of_finite [IsNoetherianRing S] [IsLocalRing S]
    {K : Type*} [Field K] [Algebra K S] (J : Ideal S)
    [FiniteDimensional K (S ⧸ J)] :
    ∃ N : ℕ, maximalIdeal S ^ N ≤ J := by
  by_cases hJ : J = ⊤
  · exact ⟨0, by simp [hJ]⟩
  let : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  let : IsLocalRing (S ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have : IsArtinianRing (S ⧸ J) := IsArtinianRing.of_finite K _
  obtain ⟨N, hN⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal (S ⧸ J)).mp this
  refine ⟨N, ?_⟩
  rw [← Ideal.mk_ker (I := J)]
  apply (Ideal.map_eq_bot_iff_le_ker (Ideal.Quotient.mk J)).mp
  rw [Ideal.map_pow, map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
  exact hN
public def finiteQuotientEquiv [IsNoetherianRing R] [IsLocalRing R]
    [IsNoetherianRing S] [IsLocalRing S]
    {K : Type*} [Field K] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S)
    (hs : ∀ n : ℕ, Function.Surjective
      ((Ideal.Quotient.mk (maximalIdeal S ^ n)).comp f.toRingHom))
    (hk : ∀ n : ℕ, RingHom.ker
      ((Ideal.Quotient.mk (maximalIdeal S ^ n)).comp f.toRingHom) = maximalIdeal R ^ n)
    (I : Ideal R) [FiniteDimensional K (S ⧸ I.map f.toRingHom)] :
    (R ⧸ I) ≃ₐ[K] (S ⧸ I.map f.toRingHom) :=
  quotientEquiv f (maximalIdeal S) hs hk I
    (exists_pow_le_of_finite (K := K) (I.map f.toRingHom)).choose
    (exists_pow_le_of_finite (K := K) (I.map f.toRingHom)).choose_spec
section Localization
variable (m : Ideal R) [m.IsPrime]
variable {A : Type*} [CommRing A] [Algebra R A]
  [IsLocalization.AtPrime A m] [IsLocalRing A]
lemma localizedJet_kernel (f : R →+* S) (F : A →+* S)
    (hF : F.comp (algebraMap R A) = f) (b : Ideal S) (n : ℕ)
    (hk : RingHom.ker ((Ideal.Quotient.mk (b ^ n)).comp f) = m ^ n) :
    RingHom.ker ((Ideal.Quotient.mk (b ^ n)).comp F) = maximalIdeal A ^ n := by
  let J := RingHom.ker ((Ideal.Quotient.mk (b ^ n)).comp F)
  have hc : J.under R = m ^ n := by
    change Ideal.comap (algebraMap R A) J = m ^ n
    dsimp only [J]
    rw [RingHom.comap_ker, RingHom.comp_assoc, hF, hk]
  calc
    J = (J.under R).map (algebraMap R A) :=
      (IsLocalization.map_under m.primeCompl A J).symm
    _ = (m ^ n).map (algebraMap R A) := by rw [hc]
    _ = maximalIdeal A ^ n := by
      rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal m A]
omit [IsLocalRing A] in
lemma localizedJet_surjective (f : R →+* S) (F : A →+* S)
    (hF : F.comp (algebraMap R A) = f) (b : Ideal S) (n : ℕ)
    (hs : Function.Surjective ((Ideal.Quotient.mk (b ^ n)).comp f)) :
    Function.Surjective ((Ideal.Quotient.mk (b ^ n)).comp F) := by
  intro y
  obtain ⟨x, hx⟩ := hs y
  refine ⟨algebraMap R A x, ?_⟩
  change (Ideal.Quotient.mk (b ^ n)) ((F.comp (algebraMap R A)) x) = y
  rwa [hF]
end Localization
lemma image_primeCompl_isUnit [IsLocalRing S] (m : Ideal R) [m.IsPrime]
    (f : R →+* S) (h : (maximalIdeal S).comap f = m) (s : m.primeCompl) :
    IsUnit (f s) := by
  apply notMem_maximalIdeal.mp
  intro hs
  have hm : (s : R) ∈ (maximalIdeal S).comap f := hs
  rw [h] at hm
  exact s.property hm
public def localTaylorLift [IsLocalRing S] {K : Type*} [CommRing K]
    [Algebra K R] [Algebra K S] (m : Ideal R) [m.IsPrime]
    (A : Type*) [CommRing A] [Algebra R A] [Algebra K A]
    [IsScalarTower K R A] [IsLocalization.AtPrime A m]
    (f : R →ₐ[K] S) (h : (maximalIdeal S).comap f.toRingHom = m) : A →ₐ[K] S :=
  IsLocalization.liftAlgHom (image_primeCompl_isUnit m f.toRingHom h)
lemma localTaylorLift_comp [IsLocalRing S] {K : Type*} [CommRing K]
    [Algebra K R] [Algebra K S] (m : Ideal R) [m.IsPrime]
    (A : Type*) [CommRing A] [Algebra R A] [Algebra K A]
    [IsScalarTower K R A] [IsLocalization.AtPrime A m]
    (f : R →ₐ[K] S) (h : (maximalIdeal S).comap f.toRingHom = m) :
    (localTaylorLift m A f h).toRingHom.comp (algebraMap R A) = f.toRingHom :=
  IsLocalization.lift_comp (image_primeCompl_isUnit m f.toRingHom h)
end
end MaximalSeshadri.LocalComparison
end
end
end
end
section -- MOD 127: OAI.AlgebraicGeometry.Seshadri.Jets.LocalQuotients
section
noncomputable section
section
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open MvPolynomial IsLocalRing
open MaximalSeshadri.FormalAdic MaximalSeshadri.LocalComparison
variable {σ F S : Type*} [Finite σ] [Field F] [CommRing S] [Algebra F S]
  [Algebra (MvPolynomial σ F) S] [IsScalarTower F (MvPolynomial σ F) S]
lemma formalTaylor_surjective_jet
    (ρ : S →ₐ[F] F) (τ : S →ₐ[F] MvPowerSeries σ F)
    (hcoord : ∀ i, τ (algebraMap (MvPolynomial σ F) S (X i)) =
      MvPowerSeries.C (ρ (algebraMap (MvPolynomial σ F) S (X i))) + MvPowerSeries.X i)
    (n : ℕ) : Function.Surjective ((formalTrunc n).comp τ) := by
  have heq : ((formalTrunc n).comp τ).comp
      (IsScalarTower.toAlgHom F (MvPolynomial σ F) S) =
      (Ideal.Quotient.mkₐ F _).comp (polynomialTranslate
        (fun i => ρ (algebraMap (MvPolynomial σ F) S (X i)))).toAlgHom := by
    ext i
    change formalTrunc n (τ (algebraMap (MvPolynomial σ F) S (X i))) = _
    rw [hcoord]
    have hpoly := formalTrunc_polynomial n
      (C (ρ (algebraMap (MvPolynomial σ F) S (X i))) + X i)
    simpa [polynomialTranslate, add_comm] using hpoly
  apply Function.Surjective.of_comp (g := IsScalarTower.toAlgHom F (MvPolynomial σ F) S)
  change Function.Surjective (((formalTrunc n).comp τ).comp
    (IsScalarTower.toAlgHom F (MvPolynomial σ F) S))
  rw [heq]
  exact Ideal.Quotient.mk_surjective.comp (polynomialTranslate _).surjective
lemma formalTaylor_surjective_localJet
    (ρ : S →ₐ[F] F) (τ : S →ₐ[F] MvPowerSeries σ F)
    (hcoord : ∀ i, τ (algebraMap (MvPolynomial σ F) S (X i)) =
      MvPowerSeries.C (ρ (algebraMap (MvPolynomial σ F) S (X i))) + MvPowerSeries.X i)
    (n : ℕ) : Function.Surjective
      ((Ideal.Quotient.mk (maximalIdeal (MvPowerSeries σ F) ^ n)).comp τ.toRingHom) := by
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨s, hs⟩ := formalTaylor_surjective_jet ρ τ hcoord n (formalTrunc n y)
  refine ⟨s, Ideal.Quotient.eq.mpr ?_⟩
  rw [← trunc_kernel_maximalIdeal, RingHom.mem_ker]
  change formalTrunc n (τ s - y) = 0
  rw [map_sub, sub_eq_zero]
  exact hs
variable [Algebra.FormallyEtale (MvPolynomial σ F) S]
  [Algebra.EssFiniteType (MvPolynomial σ F) S]
lemma formalTaylor_localJet_kernel
    (ρ : S →ₐ[F] F) (τ : S →ₐ[F] MvPowerSeries σ F)
    (hconst : ∀ s, MvPowerSeries.constantCoeff (τ s) = ρ s)
    (hcoord : ∀ i, τ (algebraMap (MvPolynomial σ F) S (X i)) =
      MvPowerSeries.C (ρ (algebraMap (MvPolynomial σ F) S (X i))) + MvPowerSeries.X i)
    (n : ℕ) : RingHom.ker
      ((Ideal.Quotient.mk (maximalIdeal (MvPowerSeries σ F) ^ n)).comp τ.toRingHom) =
      (RingHom.ker ρ) ^ n := by
  by_cases hn : n = 0
  · simp [hn, ← RingHom.comap_ker, Ideal.mk_ker]
  rw [← RingHom.comap_ker, Ideal.mk_ker, ← trunc_kernel_maximalIdeal,
    RingHom.comap_ker]
  exact formalTaylor_detects_ideal_power ρ τ hconst hcoord n (Nat.pos_of_ne_zero hn)
omit [Finite σ] [Algebra (MvPolynomial σ F) S] [IsScalarTower F (MvPolynomial σ F) S]
  [Algebra.FormallyEtale (MvPolynomial σ F) S]
  [Algebra.EssFiniteType (MvPolynomial σ F) S] in
lemma formalTaylor_comap_maximalIdeal
    (ρ : S →ₐ[F] F) (τ : S →ₐ[F] MvPowerSeries σ F)
    (hconst : ∀ s, MvPowerSeries.constantCoeff (τ s) = ρ s) :
    (maximalIdeal (MvPowerSeries σ F)).comap τ.toRingHom = RingHom.ker ρ := by
  ext s
  rw [Ideal.mem_comap, maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker, RingHom.mem_ker]
  exact (congrArg (· = 0) (hconst s)).to_iff
variable [IsNoetherianRing S]
public def finiteLocalTaylorQuotient
    (ρ : S →ₐ[F] F) (τ : S →ₐ[F] MvPowerSeries σ F)
    (hconst : ∀ s, MvPowerSeries.constantCoeff (τ s) = ρ s)
    (hcoord : ∀ i, τ (algebraMap (MvPolynomial σ F) S (X i)) =
      MvPowerSeries.C (ρ (algebraMap (MvPolynomial σ F) S (X i))) + MvPowerSeries.X i)
    (A : Type*) [CommRing A] [Algebra S A] [Algebra F A]
    [IsScalarTower F S A] [IsLocalization.AtPrime A (RingHom.ker ρ)]
    [IsLocalRing A] (I : Ideal A)
    [FiniteDimensional F (MvPowerSeries σ F ⧸ I.map
      (localTaylorLift (RingHom.ker ρ) A τ (formalTaylor_comap_maximalIdeal ρ τ hconst)).toRingHom)] :
    (A ⧸ I) ≃ₐ[F] (MvPowerSeries σ F ⧸ I.map
      (localTaylorLift (RingHom.ker ρ) A τ (formalTaylor_comap_maximalIdeal ρ τ hconst)).toRingHom) := by
  let T := localTaylorLift (RingHom.ker ρ) A τ (formalTaylor_comap_maximalIdeal ρ τ hconst)
  have hT : T.toRingHom.comp (algebraMap S A) = τ.toRingHom := localTaylorLift_comp _ _ _ _
  letI : IsNoetherianRing A := IsLocalization.isNoetherianRing (RingHom.ker ρ).primeCompl A inferInstance
  exact finiteQuotientEquiv T
    (fun n => localizedJet_surjective τ.toRingHom T.toRingHom hT _ n
      (formalTaylor_surjective_localJet ρ τ hcoord n))
    (fun n => localizedJet_kernel (RingHom.ker ρ) τ.toRingHom T.toRingHom hT _ n
      (formalTaylor_localJet_kernel ρ τ hconst hcoord n)) I
end
end MaximalSeshadri.AlgebraicJets
end
end
end
end
section -- MOD 128: OAI.AlgebraicGeometry.Seshadri.Jets.CoordinateEquivalences
section
noncomputable section
section
namespace MaximalSeshadri.FormalCoordinates
noncomputable section
open IsLocalRing
lemma ringEnd_injective_of_surjective {R : Type*} [CommRing R] [IsNoetherianRing R]
    (f : R →+* R) (hs : Function.Surjective f) : Function.Injective f := by
  let K : ℕ →o Ideal R := {
    toFun := fun n => RingHom.ker (f ^ n)
    monotone' := by
      apply monotone_nat_of_le_succ
      intro n x hx
      change (f ^ (n + 1)) x = 0
      rw [pow_succ', RingHom.coe_mul, Function.comp_apply]
      change (f ^ n) x = 0 at hx
      rw [hx, map_zero] }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (show IsNoetherian R R from inferInstance) K
  apply (RingHom.injective_iff_ker_eq_bot f).mpr
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨y, hy⟩ := hs.iterate n x
  have hy' : (f ^ n) y = x := hy
  have hm : y ∈ K (n + 1) := by
    change (f ^ (n + 1)) y = 0
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply, hy']
    exact hx
  rw [← hn (n + 1) (Nat.le_succ n)] at hm
  change (f ^ n) y = 0 at hm
  exact (hy'.symm.trans hm)
variable {σ K : Type*} [Finite σ] [Field K]
lemma complete_maximal : IsAdicComplete (maximalIdeal (MvPowerSeries σ K)) (MvPowerSeries σ K) := by
  rw [FormalAdic.maximalIdeal_eq_vars]
  infer_instance
lemma map_maximal_eq_of_cotangent (φ : (MvPowerSeries σ K) →ₐ[K] (MvPowerSeries σ K))
    (hlocal : ((maximalIdeal (MvPowerSeries σ K))).map φ.toRingHom ≤ (maximalIdeal (MvPowerSeries σ K)))
    (htangent : (maximalIdeal (MvPowerSeries σ K)) ≤ ((maximalIdeal (MvPowerSeries σ K))).map φ.toRingHom ⊔ (maximalIdeal (MvPowerSeries σ K)) ^ 2) :
    ((maximalIdeal (MvPowerSeries σ K))).map φ.toRingHom = (maximalIdeal (MvPowerSeries σ K)) := by
  apply le_antisymm hlocal
  apply Submodule.le_of_le_smul_of_le_jacobson_bot
    (IsNoetherian.noetherian (maximalIdeal (MvPowerSeries σ K)))
    (show (maximalIdeal (MvPowerSeries σ K)) ≤ Ideal.jacobson (⊥ : Ideal (MvPowerSeries σ K)) by
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top])
  simpa only [pow_two, Ideal.smul_eq_mul] using htangent
lemma bijective_of_cotangent (φ : (MvPowerSeries σ K) →ₐ[K] (MvPowerSeries σ K))
    (hlocal : ((maximalIdeal (MvPowerSeries σ K))).map φ.toRingHom ≤ (maximalIdeal (MvPowerSeries σ K)))
    (htangent : (maximalIdeal (MvPowerSeries σ K)) ≤ ((maximalIdeal (MvPowerSeries σ K))).map φ.toRingHom ⊔ (maximalIdeal (MvPowerSeries σ K)) ^ 2) :
    Function.Bijective φ := by
  let := complete_maximal (σ := σ) (K := K)
  have hm := map_maximal_eq_of_cotangent φ hlocal htangent
  let : IsHausdorff (((maximalIdeal (MvPowerSeries σ K))).map φ.toRingHom) (MvPowerSeries σ K) := by
    rw [hm]
    infer_instance
  have hs : Function.Surjective φ := by
    apply surjective_of_mk_map_comp_surjective (I := (maximalIdeal (MvPowerSeries σ K))) φ.toRingHom
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨algebraMap K (MvPowerSeries σ K) (MvPowerSeries.constantCoeff f), ?_⟩
    change Ideal.Quotient.mk _ (φ (algebraMap K (MvPowerSeries σ K) _)) = _
    rw [φ.commutes, Ideal.Quotient.eq]
    rw [hm, FormalAdic.maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker]
    simp [MvPowerSeries.algebraMap_apply]
  exact ⟨ringEnd_injective_of_surjective φ.toRingHom hs, hs⟩
public def equivOfCotangent (φ : (MvPowerSeries σ K) →ₐ[K] (MvPowerSeries σ K))
    (hlocal : ((maximalIdeal (MvPowerSeries σ K))).map φ.toRingHom ≤ (maximalIdeal (MvPowerSeries σ K)))
    (htangent : (maximalIdeal (MvPowerSeries σ K)) ≤ ((maximalIdeal (MvPowerSeries σ K))).map φ.toRingHom ⊔ (maximalIdeal (MvPowerSeries σ K)) ^ 2) : (MvPowerSeries σ K) ≃ₐ[K] (MvPowerSeries σ K) :=
  AlgEquiv.ofBijective φ (bijective_of_cotangent φ hlocal htangent)
omit [Finite σ] in
lemma equiv_comap_pow_maximal (e : (MvPowerSeries σ K) ≃ₐ[K] (MvPowerSeries σ K)) (n : ℕ) :
    ((maximalIdeal (MvPowerSeries σ K)) ^ n).comap e.toRingHom = (maximalIdeal (MvPowerSeries σ K)) ^ n := by
  have hm : ((maximalIdeal (MvPowerSeries σ K))).map e.toRingHom = (maximalIdeal (MvPowerSeries σ K)) := by
    apply IsLocalRing.eq_maximalIdeal
    change (Ideal.map e.toRingEquiv (maximalIdeal (MvPowerSeries σ K))).IsMaximal
    infer_instance
  calc
    ((maximalIdeal (MvPowerSeries σ K)) ^ n).comap e.toRingHom = (((maximalIdeal (MvPowerSeries σ K))).map e.toRingHom ^ n).comap e.toRingHom :=
      congrArg (fun J : Ideal (MvPowerSeries σ K) => (J ^ n).comap e.toRingHom) hm.symm
    _ = (maximalIdeal (MvPowerSeries σ K)) ^ n := by
      rw [← Ideal.map_pow, Ideal.comap_map_of_bijective e.toRingHom e.bijective]
lemma mem_maximal_pow_iff (f : (MvPowerSeries σ K)) (n : ℕ) :
    f ∈ (maximalIdeal (MvPowerSeries σ K)) ^ n ↔ ∀ d : σ →₀ ℕ, d.degree < n → MvPowerSeries.coeff d f = 0 := by
  rw [← FormalAdic.trunc_kernel_maximalIdeal, RingHom.mem_ker]
  change Ideal.Quotient.mk _ (MvPowerSeries.truncTotal n f) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_pow_idealOfVars_iff']
  constructor <;> intro h d hd
  · simpa only [MvPowerSeries.coeff_truncTotal _ hd] using h d hd
  · simpa only [MvPowerSeries.coeff_truncTotal _ hd] using h d hd
lemma mem_maximal_sq_iff (f : (MvPowerSeries σ K)) :
    f ∈ (maximalIdeal (MvPowerSeries σ K)) ^ 2 ↔ MvPowerSeries.constantCoeff f = 0 ∧
      ∀ i, MvPowerSeries.coeff (Finsupp.single i 1) f = 0 := by
  rw [mem_maximal_pow_iff]
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by simp), fun i => h _ (by simp)⟩
  · rintro ⟨h0, h1⟩ d hd
    by_cases he : d.degree = 0
    · have : d = 0 := (Finsupp.degree_eq_zero_iff d).mp he
      simpa [this] using h0
    · have he : d.degree = 1 := by omega
      obtain ⟨i, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one d).mpr he
      exact h1 i
variable [Fintype σ] [DecidableEq σ]
lemma subst_bijective_of_inverse_linear (a : σ → (MvPowerSeries σ K))
    (h0 : ∀ i, MvPowerSeries.constantCoeff (a i) = 0)
    (b : σ → σ → K)
    (hb : ∀ i j, ∑ l, b i l * MvPowerSeries.coeff (Finsupp.single j 1) (a l) =
      if i = j then 1 else 0) :
    Function.Bijective (MvPowerSeries.substAlgHom (R := K)
      (MvPowerSeries.hasSubst_of_constantCoeff_zero h0)) := by
  classical
  let φ : (MvPowerSeries σ K) →ₐ[K] (MvPowerSeries σ K) := MvPowerSeries.substAlgHom
    (MvPowerSeries.hasSubst_of_constantCoeff_zero h0)
  have hx (i : σ) : (MvPowerSeries.X i : (MvPowerSeries σ K)) ∈ (maximalIdeal (MvPowerSeries σ K)) := by
    rw [FormalAdic.maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker]
    simp
  have hlocal : ((maximalIdeal (MvPowerSeries σ K))).map φ.toRingHom ≤ (maximalIdeal (MvPowerSeries σ K)) := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply le_trans (FormalAdic.maximalIdeal_eq_vars (σ := σ) (K := K)).le
    apply Ideal.span_le.mpr
    rintro f ⟨i, rfl⟩
    change φ (MvPowerSeries.X i) ∈ (maximalIdeal (MvPowerSeries σ K))
    rw [MvPowerSeries.substAlgHom_X, FormalAdic.maximalIdeal_eq_ker_constantCoeff,
      RingHom.mem_ker]
    exact h0 i
  apply bijective_of_cotangent φ hlocal
  apply le_trans (FormalAdic.maximalIdeal_eq_vars (σ := σ) (K := K)).le
  apply Ideal.span_le.mpr
  rintro f ⟨i, rfl⟩
  let s : (MvPowerSeries σ K) := ∑ l, MvPowerSeries.C (b i l) * a l
  have hs : s ∈ ((maximalIdeal (MvPowerSeries σ K))).map φ.toRingHom := by
    apply Ideal.sum_mem
    intro l _
    apply Ideal.mul_mem_left
    have h := Ideal.mem_map_of_mem φ.toRingHom (hx l)
    simpa only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.substAlgHom_X] using h
  have hd : (MvPowerSeries.X i : (MvPowerSeries σ K)) - s ∈ (maximalIdeal (MvPowerSeries σ K)) ^ 2 := by
    rw [mem_maximal_sq_iff]
    constructor
    · simp [s, h0]
    · intro j
      simp only [s, map_sub, map_sum, MvPowerSeries.coeff_C_mul]
      rw [hb]
      simp only [MvPowerSeries.coeff_X]
      simp only [Finsupp.single_left_inj (show (1 : ℕ) ≠ 0 by omega), eq_comm,
        sub_self]
  have hh := Submodule.add_mem
    (((maximalIdeal (MvPowerSeries σ K))).map φ.toRingHom ⊔ (maximalIdeal (MvPowerSeries σ K)) ^ 2) ((show (maximalIdeal (MvPowerSeries σ K)) ^ 2 ≤ ((maximalIdeal (MvPowerSeries σ K))).map φ.toRingHom ⊔ (maximalIdeal (MvPowerSeries σ K)) ^ 2 from le_sup_right) hd)
      ((show ((maximalIdeal (MvPowerSeries σ K))).map φ.toRingHom ≤ ((maximalIdeal (MvPowerSeries σ K))).map φ.toRingHom ⊔ (maximalIdeal (MvPowerSeries σ K)) ^ 2 from le_sup_left) hs)
  change (MvPowerSeries.X i : (MvPowerSeries σ K)) ∈ ((maximalIdeal (MvPowerSeries σ K))).map φ.toRingHom ⊔ (maximalIdeal (MvPowerSeries σ K)) ^ 2
  convert hh using 1
  exact (sub_add_cancel _ _).symm
omit [Finite σ] [Fintype σ] [DecidableEq σ] in
lemma constantCoeff_equiv (e : (MvPowerSeries σ K) ≃ₐ[K] (MvPowerSeries σ K)) (f : (MvPowerSeries σ K)) :
    MvPowerSeries.constantCoeff (e f) = MvPowerSeries.constantCoeff f := by
  have hf : f - MvPowerSeries.C (MvPowerSeries.constantCoeff f) ∈ (maximalIdeal (MvPowerSeries σ K)) := by
    rw [FormalAdic.maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker]
    simp
  have he : e (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) ∈ (maximalIdeal (MvPowerSeries σ K)) := by
    have hh := equiv_comap_pow_maximal e 1
    simp only [pow_one] at hh
    rw [← hh] at hf
    exact hf
  rw [FormalAdic.maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker] at he
  have hc (c : K) : e (MvPowerSeries.C c) = MvPowerSeries.C c := e.commutes c
  simpa only [map_sub, hc, MvPowerSeries.constantCoeff_C, sub_eq_zero] using he
end
end MaximalSeshadri.FormalCoordinates
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open IsLocalRing MvPolynomial
open FormalCoordinates
variable {σ F S : Type*} [Fintype σ] [DecidableEq σ] [Field F]
  [CommRing S] [Algebra F S] [Algebra (MvPolynomial σ F) S]
  [IsScalarTower F (MvPolynomial σ F) S]
omit [IsScalarTower F (MvPolynomial σ F) S] in
lemma exists_standardized_formalTaylor (ρ : S →ₐ[F] F) (τ : S →ₐ[F] (MvPowerSeries σ F))
    (hconst : ∀ s, MvPowerSeries.constantCoeff (τ s) = ρ s)
    (b : σ → σ → F)
    (hb : ∀ i j, ∑ l, b i l * MvPowerSeries.coeff (Finsupp.single j 1)
      (τ (algebraMap (MvPolynomial σ F) S (X l))) = if i = j then 1 else 0) :
    ∃ e : (MvPowerSeries σ F) ≃ₐ[F] (MvPowerSeries σ F),
      (∀ s, MvPowerSeries.constantCoeff (e.symm (τ s)) = ρ s) ∧
      ∀ i, e.symm (τ (algebraMap (MvPolynomial σ F) S (X i))) =
        MvPowerSeries.C (ρ (algebraMap (MvPolynomial σ F) S (X i))) +
          MvPowerSeries.X i := by
  let a (i : σ) : (MvPowerSeries σ F) := τ (algebraMap (MvPolynomial σ F) S (X i)) -
    MvPowerSeries.C (ρ (algebraMap (MvPolynomial σ F) S (X i)))
  have ha (i : σ) : MvPowerSeries.constantCoeff (a i) = 0 := by
    simp [a, hconst]
  have hab (i j : σ) : ∑ l, b i l * MvPowerSeries.coeff (Finsupp.single j 1) (a l) =
      if i = j then 1 else 0 := by
    simpa [a, MvPowerSeries.coeff_C] using hb i j
  let φ : (MvPowerSeries σ F) →ₐ[F] (MvPowerSeries σ F) := MvPowerSeries.substAlgHom
    (MvPowerSeries.hasSubst_of_constantCoeff_zero ha)
  let e : (MvPowerSeries σ F) ≃ₐ[F] (MvPowerSeries σ F) := AlgEquiv.ofBijective φ
    (subst_bijective_of_inverse_linear a ha b hab)
  refine ⟨e, fun s => (constantCoeff_equiv e.symm (τ s)).trans (hconst s), ?_⟩
  intro i
  apply e.injective
  rw [AlgEquiv.apply_symm_apply, map_add]
  have heC (c : F) : e (MvPowerSeries.C c) = MvPowerSeries.C c := e.commutes c
  rw [heC]
  change τ _ = MvPowerSeries.C _ + φ (MvPowerSeries.X i)
  rw [MvPowerSeries.substAlgHom_X]
  dsimp [a]
  ring
variable [Algebra.FormallyEtale (MvPolynomial σ F) S]
  [Algebra.EssFiniteType (MvPolynomial σ F) S]
theorem fullRankTaylor_localJet_kernel (ρ : S →ₐ[F] F) (τ : S →ₐ[F] (MvPowerSeries σ F))
    (hconst : ∀ s, MvPowerSeries.constantCoeff (τ s) = ρ s)
    (b : σ → σ → F)
    (hb : ∀ i j, ∑ l, b i l * MvPowerSeries.coeff (Finsupp.single j 1)
      (τ (algebraMap (MvPolynomial σ F) S (X l))) = if i = j then 1 else 0)
    (n : ℕ) : RingHom.ker
      ((Ideal.Quotient.mk (maximalIdeal (MvPowerSeries σ F) ^ n)).comp τ.toRingHom) = (RingHom.ker ρ)^n := by
  obtain ⟨e, hec, hex⟩ := exists_standardized_formalTaylor ρ τ hconst b hb
  let τ₀ : S →ₐ[F] (MvPowerSeries σ F) := e.symm.toAlgHom.comp τ
  have hk := formalTaylor_localJet_kernel ρ τ₀ hec hex n
  rw [← RingHom.comap_ker, Ideal.mk_ker] at hk ⊢
  change (maximalIdeal (MvPowerSeries σ F) ^ n).comap τ.toRingHom = _
  rw [← hk]
  change _ = ((maximalIdeal (MvPowerSeries σ F) ^ n).comap e.symm.toRingHom).comap τ.toRingHom
  rw [equiv_comap_pow_maximal]
omit [Algebra.FormallyEtale (MvPolynomial σ F) S]
  [Algebra.EssFiniteType (MvPolynomial σ F) S] in
theorem fullRankTaylor_surjective_localJet (ρ : S →ₐ[F] F) (τ : S →ₐ[F] (MvPowerSeries σ F))
    (hconst : ∀ s, MvPowerSeries.constantCoeff (τ s) = ρ s)
    (b : σ → σ → F)
    (hb : ∀ i j, ∑ l, b i l * MvPowerSeries.coeff (Finsupp.single j 1)
      (τ (algebraMap (MvPolynomial σ F) S (X l))) = if i = j then 1 else 0)
    (n : ℕ) : Function.Surjective
      ((Ideal.Quotient.mk (maximalIdeal (MvPowerSeries σ F) ^ n)).comp τ.toRingHom) := by
  obtain ⟨e, hec, hex⟩ := exists_standardized_formalTaylor ρ τ hconst b hb
  let τ₀ : S →ₐ[F] (MvPowerSeries σ F) := e.symm.toAlgHom.comp τ
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨s, hs⟩ := formalTaylor_surjective_localJet ρ τ₀ hex n
    (Ideal.Quotient.mk _ (e.symm f))
  refine ⟨s, Ideal.Quotient.eq.mpr ?_⟩
  have hh : e.symm (τ s - f) ∈ maximalIdeal (MvPowerSeries σ F) ^ n := by
    rw [map_sub]
    exact Ideal.Quotient.eq.mp hs
  have hm := equiv_comap_pow_maximal e.symm n
  change τ s - f ∈ (maximalIdeal (MvPowerSeries σ F) ^ n).comap e.symm.toRingHom at hh
  rwa [hm] at hh
end
end MaximalSeshadri.AlgebraicJets
end
end
end
end
section -- MOD 129: OAI.AlgebraicGeometry.Seshadri.Nodal.NodalIntersection
section
noncomputable section
section
namespace MaximalSeshadri
namespace NodalLocal
open PowerSeries
noncomputable section
variable (K : Type*) [Field K]
public def multiples {A : Type*} [CommRing A] [Algebra K A] (f : A) : Submodule K A :=
  LinearMap.range (LinearMap.mulLeft K f)
@[simp] theorem mem_multiples {A : Type*} [CommRing A] [Algebra K A] (f g : A) :
    g ∈ multiples K f ↔ f ∣ g := by
  simp only [multiples, LinearMap.mem_range, LinearMap.mulLeft_apply, dvd_def]
  exact exists_congr (fun _ => eq_comm)
public def nodeAlgebra : Subalgebra K (PowerSeries K × PowerSeries K) where
  carrier := {p | constantCoeff p.1 = constantCoeff p.2}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {a b} (ha : constantCoeff a.1 = constantCoeff a.2)
      (hb : constantCoeff b.1 = constantCoeff b.2) := by
    change constantCoeff (a.1 + b.1) = constantCoeff (a.2 + b.2)
    simp only [map_add, ha, hb]
  mul_mem' {a b} (ha : constantCoeff a.1 = constantCoeff a.2)
      (hb : constantCoeff b.1 = constantCoeff b.2) := by
    change constantCoeff (a.1 * b.1) = constantCoeff (a.2 * b.2)
    simp only [map_mul, ha, hb]
  algebraMap_mem' := by intro a; rfl
public abbrev Node := nodeAlgebra K
public def branchX : Node K →ₐ[K] PowerSeries K where
  toFun := fun f => f.val.1
  map_zero' := rfl
  map_one' := rfl
  map_add' := by intros; rfl
  map_mul' := by intros; rfl
  commutes' := by intros; rfl
public def branchZ : Node K →ₐ[K] PowerSeries K where
  toFun := fun f => f.val.2
  map_zero' := rfl
  map_one' := rfl
  map_add' := by intros; rfl
  map_mul' := by intros; rfl
  commutes' := by intros; rfl
 theorem node_ext {f g : Node K}
    (hx : branchX K f = branchX K g) (hz : branchZ K f = branchZ K g) : f = g :=
  Subtype.ext (Prod.ext hx hz)
lemma branch_constant (f : Node K) :
    constantCoeff (branchX K f) = constantCoeff (branchZ K f) := f.property
public def includeX : PowerSeries K →ₗ[K] Node K where
  toFun := fun f => ⟨(X * f, 0), by change constantCoeff (X * f) = constantCoeff 0; simp⟩
  map_add' := by intro f g; apply Subtype.ext; ext <;> simp [mul_add]
  map_smul' := by intro a f; apply Subtype.ext; ext <;> simp
@[simp] theorem branchX_includeX (f : PowerSeries K) :
    branchX K (includeX K f) = X * f := rfl
@[simp] theorem branchZ_includeX (f : PowerSeries K) :
    branchZ K (includeX K f) = 0 := rfl
public def liftZ : PowerSeries K →ₗ[K] Node K where
  toFun := fun f => ⟨(C (constantCoeff f), f), by
    change constantCoeff (C (constantCoeff f)) = constantCoeff f
    simp⟩
  map_add' := by intro f g; apply Subtype.ext; ext <;> simp
  map_smul' := by
    intro a f
    apply Subtype.ext
    change (C (constantCoeff (a • f)), a • f) = (a • C (constantCoeff f), a • f)
    congr 1
    simp only [Algebra.smul_def, map_mul, PowerSeries.algebraMap_apply,
      constantCoeff_C]
@[simp] theorem branchX_liftZ (f : PowerSeries K) :
    branchX K (liftZ K f) = C (constantCoeff f) := rfl
@[simp] theorem branchZ_liftZ (f : PowerSeries K) :
    branchZ K (liftZ K f) = f := rfl
theorem range_includeX_eq_ker_branchZ :
    (includeX K).range = (branchZ K).toLinearMap.ker := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    simp
  · intro hf
    have hz : branchZ K f = 0 := hf
    have hx : constantCoeff (branchX K f) = 0 := by rw [branch_constant, hz, map_zero]
    obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr hx
    refine ⟨g, ?_⟩
    apply node_ext <;> simp [hg, hz]
lemma includeX_mul (f : Node K) (g : PowerSeries K) :
    includeX K (branchX K f * g) = f * includeX K g := by
  apply node_ext <;> simp [mul_left_comm]
public def coefficientJet (n : ℕ) : PowerSeries K →ₗ[K] (Fin n → K) :=
  LinearMap.pi (fun i => coeff i.val)
@[simp] lemma coefficientJet_apply (n : ℕ) (f : PowerSeries K) (i : Fin n) :
    coefficientJet K n f i = coeff i.val f := rfl
lemma coefficientJet_surjective (n : ℕ) : Function.Surjective (coefficientJet K n) := by
  intro v
  refine ⟨PowerSeries.mk (fun j => if h : j < n then v ⟨j, h⟩ else 0), ?_⟩
  ext i
  simp [i.isLt]
lemma ker_coefficientJet (n : ℕ) :
    (coefficientJet K n).ker = multiples K (X ^ n : PowerSeries K) := by
  ext f
  simp only [LinearMap.mem_ker, mem_multiples, PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    ext i
    exact h i.val i.isLt
lemma multiples_eq_order (f : PowerSeries K) (hf : f ≠ 0) :
    multiples K f = multiples K (X ^ f.order.toNat : PowerSeries K) := by
  ext g
  simp only [mem_multiples]
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_divided_by_X_pow_order hf
  have he : X ^ f.order.toNat * (u : PowerSeries K) = f := by
    rw [hu]
    exact PowerSeries.X_pow_order_mul_divXPowOrder
  conv_lhs => rw [← he]
  constructor
  · exact dvd_trans (dvd_mul_right _ _)
  · rintro ⟨a, rfl⟩
    refine ⟨(↑u⁻¹ : PowerSeries K) * a, ?_⟩
    simp [mul_assoc]
public noncomputable def branchQuotientEquiv (f : PowerSeries K) (hf : f ≠ 0) :
    (PowerSeries K ⧸ multiples K f) ≃ₗ[K] (Fin f.order.toNat → K) :=
  (Submodule.quotEquivOfEq (multiples K f) (coefficientJet K f.order.toNat).ker
    ((multiples_eq_order K f hf).trans (ker_coefficientJet K f.order.toNat).symm)).trans
      ((coefficientJet K f.order.toNat).quotKerEquivOfSurjective
        (coefficientJet_surjective K f.order.toNat))
lemma finite_branch_quotient (f : PowerSeries K) (hf : f ≠ 0) :
    FiniteDimensional K (PowerSeries K ⧸ multiples K f) :=
  FiniteDimensional.of_injective (branchQuotientEquiv K f hf).toLinearMap
    (branchQuotientEquiv K f hf).injective
lemma finrank_branch_quotient (f : PowerSeries K) (hf : f ≠ 0) :
    Module.finrank K (PowerSeries K ⧸ multiples K f) = f.order.toNat := by
  rw [(branchQuotientEquiv K f hf).finrank_eq, Module.finrank_pi]
  simp
public def quotientZ (f : Node K) :
    (Node K ⧸ multiples K f) →ₗ[K]
      (PowerSeries K ⧸ multiples K (branchZ K f)) :=
  (multiples K f).liftQ
    ((multiples K (branchZ K f)).mkQ.comp (branchZ K).toLinearMap) (by
      rintro y ⟨a, rfl⟩
      change (Submodule.Quotient.mk (branchZ K (f * a)) :
        PowerSeries K ⧸ multiples K (branchZ K f)) = 0
      simp only [map_mul, Submodule.Quotient.mk_eq_zero, mem_multiples]
      exact dvd_mul_right _ _)
@[simp] lemma quotientZ_mk (f g : Node K) :
    quotientZ K f (Submodule.Quotient.mk g) = Submodule.Quotient.mk (branchZ K g) := rfl
public def quotientX (f : Node K) :
    (PowerSeries K ⧸ multiples K (branchX K f)) →ₗ[K]
      (Node K ⧸ multiples K f) :=
  (multiples K (branchX K f)).liftQ
    ((multiples K f).mkQ.comp (includeX K)) (by
      rintro y ⟨a, rfl⟩
      change (Submodule.Quotient.mk (includeX K (branchX K f * a)) :
        Node K ⧸ multiples K f) = 0
      rw [includeX_mul, Submodule.Quotient.mk_eq_zero, mem_multiples]
      exact dvd_mul_right _ _)
@[simp] lemma quotientX_mk (f : Node K) (g : PowerSeries K) :
    quotientX K f (Submodule.Quotient.mk g) = Submodule.Quotient.mk (includeX K g) := rfl
lemma quotientZ_surjective (f : Node K) : Function.Surjective (quotientZ K f) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | H g =>
    exact ⟨Submodule.Quotient.mk (liftZ K g), by simp⟩
lemma quotientX_injective (f : Node K) (hfz : branchZ K f ≠ 0) :
    Function.Injective (quotientX K f) := by
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm ?_ bot_le
  intro q hq
  change q = 0
  induction q using Submodule.Quotient.induction_on with
  | H h =>
    have hh : includeX K h ∈ multiples K f := by
      exact (Submodule.Quotient.mk_eq_zero _).mp hq
    obtain ⟨g, hg⟩ := (mem_multiples K f (includeX K h)).mp hh
    have hgz : branchZ K g = 0 := by
      have hz : branchZ K f * branchZ K g = 0 := by
        simpa using (congrArg (branchZ K) hg).symm
      exact (mul_eq_zero.mp hz).resolve_left hfz
    have hgc : constantCoeff (branchX K g) = 0 := by
      rw [branch_constant, hgz, map_zero]
    obtain ⟨a, ha⟩ := PowerSeries.X_dvd_iff.mpr hgc
    have hh' : h = branchX K f * a := by
      apply mul_left_cancel₀ (PowerSeries.X_ne_zero : (X : PowerSeries K) ≠ 0)
      calc
        X * h = branchX K f * branchX K g := by
          simpa using congrArg (branchX K) hg
        _ = X * (branchX K f * a) := by rw [ha]; ring
    change (Submodule.Quotient.mk h : PowerSeries K ⧸ multiples K (branchX K f)) = 0
    rw [Submodule.Quotient.mk_eq_zero, mem_multiples]
    exact ⟨a, hh'⟩
lemma branch_quotient_exact (f : Node K) :
    Function.Exact (quotientX K f) (quotientZ K f) := by
  rw [LinearMap.exact_iff]
  ext q
  constructor
  · intro hq
    induction q using Submodule.Quotient.induction_on with
    | H g =>
      have hg : branchZ K g ∈ multiples K (branchZ K f) := by
        exact (Submodule.Quotient.mk_eq_zero _).mp hq
      obtain ⟨b, hb⟩ := (mem_multiples K _ _).mp hg
      let g' := g - f * liftZ K b
      have hz : branchZ K g' = 0 := by simp [g', hb]
      have hmem : g' ∈ (includeX K).range := by
        rw [range_includeX_eq_ker_branchZ]
        exact hz
      obtain ⟨a, ha⟩ := hmem
      refine ⟨Submodule.Quotient.mk a, ?_⟩
      rw [quotientX_mk, Submodule.Quotient.eq]
      rw [ha]
      change g - f * liftZ K b - g ∈ multiples K f
      rw [show g - f * liftZ K b - g = f * (-liftZ K b) by ring]
      rw [mem_multiples]
      exact dvd_mul_right _ _
  · rintro ⟨a, rfl⟩
    induction a using Submodule.Quotient.induction_on with
    | H a =>
      change quotientZ K f (quotientX K f (Submodule.Quotient.mk a)) = 0
      simp
lemma finite_node_quotient (f : Node K)
    (hfx : branchX K f ≠ 0) (hfz : branchZ K f ≠ 0) :
    FiniteDimensional K (Node K ⧸ multiples K f) := by
  have := finite_branch_quotient K (branchX K f) hfx
  have := finite_branch_quotient K (branchZ K f) hfz
  exact Module.Finite.of_exact (branch_quotient_exact K f) (quotientZ_surjective K f)
theorem finrank_node_quotient (f : Node K)
    (hfx : branchX K f ≠ 0) (hfz : branchZ K f ≠ 0) :
    Module.finrank K (Node K ⧸ multiples K f) =
      (branchX K f).order.toNat + (branchZ K f).order.toNat := by
  have := finite_node_quotient K f hfx hfz
  have hex := LinearMap.exact_iff.mp (branch_quotient_exact K f)
  have hs : (quotientZ K f).range = ⊤ :=
    LinearMap.range_eq_top.mpr (quotientZ_surjective K f)
  have h := (quotientZ K f).finrank_range_add_finrank_ker
  rw [hs, finrank_top, hex,
    LinearMap.finrank_range_of_inj (quotientX_injective K f hfz),
    finrank_branch_quotient K _ hfz, finrank_branch_quotient K _ hfx] at h
  omega
public abbrev Bivariate := PowerSeries (PowerSeries K)
public def constAlg : PowerSeries K →ₐ[K] K where
  toRingHom := constantCoeff
  commutes' := by intro a; simp
public def restrictX : Bivariate K →ₐ[K] PowerSeries K where
  toRingHom := constantCoeff
  commutes' := by intro a; simp [PowerSeries.algebraMap_apply]
public def restrictZ : Bivariate K →ₐ[K] PowerSeries K :=
  PowerSeries.mapAlgHom (constAlg K)
@[simp] lemma restrictX_apply (f : Bivariate K) : restrictX K f = constantCoeff f := rfl
@[simp] lemma restrictZ_apply (f : Bivariate K) :
    restrictZ K f = PowerSeries.map constantCoeff f := rfl
lemma restrict_constants (f : Bivariate K) :
    constantCoeff (restrictX K f) = constantCoeff (restrictZ K f) := by
  simp only [restrictX_apply, restrictZ_apply, ← coeff_zero_eq_constantCoeff_apply,
    coeff_map]
public def toNode : Bivariate K →ₐ[K] Node K where
  toFun f := ⟨(restrictX K f, restrictZ K f), restrict_constants K f⟩
  map_zero' := by
    apply Subtype.ext
    exact Prod.ext (map_zero (restrictX K)) (map_zero (restrictZ K))
  map_one' := by
    apply Subtype.ext
    exact Prod.ext (map_one (restrictX K)) (map_one (restrictZ K))
  map_add' := by intro f g; apply node_ext <;> simp
  map_mul' := by intro f g; apply node_ext <;> simp
  commutes' := by
    intro a
    apply Subtype.ext
    exact Prod.ext ((restrictX K).commutes a) ((restrictZ K).commutes a)
@[simp] lemma branchX_toNode (f : Bivariate K) :
    branchX K (toNode K f) = restrictX K f := rfl
@[simp] lemma branchZ_toNode (f : Bivariate K) :
    branchZ K (toNode K f) = restrictZ K f := rfl
lemma toNode_surjective : Function.Surjective (toNode K) := by
  intro f
  refine ⟨C (branchX K f) + PowerSeries.map C (branchZ K f) -
    C (C (constantCoeff (branchX K f))), ?_⟩
  apply node_ext
  · rw [branchX_toNode, restrictX_apply]
    simp only [map_sub, map_add, constantCoeff_C]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, ← branch_constant]
    abel
  · rw [branchZ_toNode, restrictZ_apply]
    simp only [map_sub, map_add, map_C, constantCoeff_C]
    have hm : PowerSeries.map constantCoeff (PowerSeries.map C (branchZ K f)) =
        branchZ K f := by ext n; simp
    rw [hm]
    abel
public def nodeEquation : Bivariate K := C (X : PowerSeries K) * X
@[simp] lemma toNode_nodeEquation : toNode K (nodeEquation K) = 0 := by
  apply node_ext <;> simp [nodeEquation]
theorem toNode_eq_zero_iff (f : Bivariate K) :
    toNode K f = 0 ↔ nodeEquation K ∣ f := by
  constructor
  · intro hf
    have hx : constantCoeff f = 0 := by
      simpa using congrArg (branchX K) hf
    obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr hx
    have hz : PowerSeries.map constantCoeff g = 0 := by
      have h : X * PowerSeries.map constantCoeff g = (0 : PowerSeries K) := by
        simpa [hg] using congrArg (branchZ K) hf
      exact (mul_eq_zero.mp h).resolve_left PowerSeries.X_ne_zero
    have hc : ∀ n, X ∣ coeff n g := by
      intro n
      apply PowerSeries.X_dvd_iff.mpr
      have h := congrArg (coeff n) hz
      simpa using h
    choose h hh using hc
    have hge : g = C (X : PowerSeries K) * PowerSeries.mk h := by
      apply PowerSeries.ext
      intro n
      simpa only [coeff_C_mul, coeff_mk] using hh n
    refine ⟨PowerSeries.mk h, ?_⟩
    rw [hg, hge, nodeEquation]
    ring
  · rintro ⟨g, rfl⟩
    simp
lemma ker_toNode : RingHom.ker (toNode K).toRingHom =
    Ideal.span ({nodeEquation K} : Set (Bivariate K)) := by
  ext f
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    toNode_eq_zero_iff, Ideal.mem_span_singleton]
public noncomputable def nodePresentation :
    (Bivariate K ⧸ Ideal.span ({nodeEquation K} : Set (Bivariate K))) ≃ₐ[K] Node K :=
  (Ideal.quotientEquivAlgOfEq K (ker_toNode K).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (toNode_surjective K))
public def intersectionIdeal (f : Bivariate K) : Ideal (Bivariate K) :=
  Ideal.span {f, nodeEquation K}
public def intersectionRestriction (f : Bivariate K) : Bivariate K →ₗ[K]
    (Node K ⧸ multiples K (toNode K f)) :=
  (multiples K (toNode K f)).mkQ.comp (toNode K).toLinearMap
lemma intersectionRestriction_surjective (f : Bivariate K) :
    Function.Surjective (intersectionRestriction K f) :=
  (Submodule.mkQ_surjective (multiples K (toNode K f))).comp (toNode_surjective K)
lemma ker_intersectionRestriction (f : Bivariate K) :
    (intersectionRestriction K f).ker = (intersectionIdeal K f).restrictScalars K := by
  ext g
  change (Submodule.Quotient.mk (toNode K g) : Node K ⧸ multiples K (toNode K f)) = 0 ↔
    g ∈ Ideal.span {f, nodeEquation K}
  rw [Submodule.Quotient.mk_eq_zero, mem_multiples, Ideal.mem_span_pair]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := toNode_surjective K a
    have hz : toNode K (g - f * b) = 0 := by simp [ha]
    obtain ⟨c, hc⟩ := (toNode_eq_zero_iff K _).mp hz
    refine ⟨b, c, ?_⟩
    calc
      b * f + c * nodeEquation K = f * b + nodeEquation K * c := by ring
      _ = f * b + (g - f * b) := by rw [hc]
      _ = g := by ring
  · rintro ⟨a, b, rfl⟩
    refine ⟨toNode K a, ?_⟩
    simp [mul_comm]
public noncomputable def intersectionQuotientEquiv (f : Bivariate K) :
    (Bivariate K ⧸ intersectionIdeal K f) ≃ₗ[K]
      (Node K ⧸ multiples K (toNode K f)) :=
  (Submodule.Quotient.restrictScalarsEquiv K (intersectionIdeal K f)).symm.trans
    ((Submodule.quotEquivOfEq ((intersectionIdeal K f).restrictScalars K)
      (intersectionRestriction K f).ker (ker_intersectionRestriction K f).symm).trans
        ((intersectionRestriction K f).quotKerEquivOfSurjective
          (intersectionRestriction_surjective K f)))
lemma finite_intersection_quotient (f : Bivariate K)
    (hx : restrictX K f ≠ 0) (hz : restrictZ K f ≠ 0) :
    FiniteDimensional K (Bivariate K ⧸ intersectionIdeal K f) := by
  have := finite_node_quotient K (toNode K f) hx hz
  exact FiniteDimensional.of_injective (intersectionQuotientEquiv K f).toLinearMap
    (intersectionQuotientEquiv K f).injective
theorem nodal_intersection_colength (f : Bivariate K)
    (hx : restrictX K f ≠ 0) (hz : restrictZ K f ≠ 0) :
    Module.finrank K (Bivariate K ⧸ intersectionIdeal K f) =
      (restrictX K f).order.toNat + (restrictZ K f).order.toNat := by
  rw [(intersectionQuotientEquiv K f).finrank_eq]
  exact finrank_node_quotient K (toNode K f) hx hz
end
end NodalLocal
end MaximalSeshadri
namespace MaximalSeshadri.LocalComparison
noncomputable section
open IsLocalRing
open MaximalSeshadri.NodalLocal
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  [IsLocalRing A] [IsNoetherianRing A]
omit [IsLocalRing A] [IsNoetherianRing A] in
lemma map_nodal_intersection_ideal (τ : A →ₐ[K] Bivariate K) (f g : A)
    {u : Bivariate K} (hu : IsUnit u) (hg : τ g = u * nodeEquation K) :
    (Ideal.span {f, g}).map τ.toRingHom = intersectionIdeal K (τ f) := by
  rw [Ideal.map_span, Set.image_pair]
  change Ideal.span {τ f, τ g} = _
  rw [hg, intersectionIdeal, Ideal.span_insert, Ideal.span_insert,
    Ideal.span_singleton_mul_left_unit hu]
theorem actual_nodal_intersection_colength (τ : A →ₐ[K] Bivariate K)
    (hs : ∀ n : ℕ, Function.Surjective
      ((Ideal.Quotient.mk (maximalIdeal (Bivariate K) ^ n)).comp τ.toRingHom))
    (hk : ∀ n : ℕ, RingHom.ker
      ((Ideal.Quotient.mk (maximalIdeal (Bivariate K) ^ n)).comp τ.toRingHom) =
        maximalIdeal A ^ n) (f g : A)
    {u : Bivariate K} (hu : IsUnit u) (hg : τ g = u * nodeEquation K)
    (hx : restrictX K (τ f) ≠ 0) (hz : restrictZ K (τ f) ≠ 0) :
    Module.finrank K (A ⧸ Ideal.span {f, g}) =
      (restrictX K (τ f)).order.toNat + (restrictZ K (τ f)).order.toNat := by
  have heq := map_nodal_intersection_ideal τ f g hu hg
  let : FiniteDimensional K (Bivariate K ⧸ (Ideal.span {f, g}).map τ.toRingHom) := by
    rw [heq]
    exact finite_intersection_quotient K (τ f) hx hz
  calc
    Module.finrank K (A ⧸ Ideal.span {f, g}) =
        Module.finrank K (Bivariate K ⧸ (Ideal.span {f, g}).map τ.toRingHom) :=
      (finiteQuotientEquiv τ hs hk (Ideal.span {f, g})).toLinearEquiv.finrank_eq
    _ = Module.finrank K (Bivariate K ⧸ intersectionIdeal K (τ f)) := by rw [heq]
    _ = _ := nodal_intersection_colength K (τ f) hx hz
theorem actual_nodal_intersection_finite (τ : A →ₐ[K] Bivariate K)
    (hs : ∀ n : ℕ, Function.Surjective
      ((Ideal.Quotient.mk (maximalIdeal (Bivariate K) ^ n)).comp τ.toRingHom))
    (hk : ∀ n : ℕ, RingHom.ker
      ((Ideal.Quotient.mk (maximalIdeal (Bivariate K) ^ n)).comp τ.toRingHom) =
        maximalIdeal A ^ n) (f g : A)
    {u : Bivariate K} (hu : IsUnit u) (hg : τ g = u * nodeEquation K)
    (hx : restrictX K (τ f) ≠ 0) (hz : restrictZ K (τ f) ≠ 0) :
    FiniteDimensional K (A ⧸ Ideal.span {f, g}) := by
  have heq := map_nodal_intersection_ideal τ f g hu hg
  let : FiniteDimensional K (Bivariate K ⧸ (Ideal.span {f, g}).map τ.toRingHom) := by
    rw [heq]
    exact finite_intersection_quotient K (τ f) hx hz
  exact FiniteDimensional.of_injective (finiteQuotientEquiv τ hs hk
    (Ideal.span {f, g})).toLinearMap (finiteQuotientEquiv τ hs hk (Ideal.span {f, g})).injective
end
end MaximalSeshadri.LocalComparison
end
end
end
end
section -- MOD 130: OAI.AlgebraicGeometry.Seshadri.Jets.NodalTaylor
section
noncomputable section
section
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open AlgebraicJets FormalCoordinates LocalComparison NodalLocal IsLocalRing
open scoped Topology
lemma localEquiv_comap_pow {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [IsLocalRing A] [IsLocalRing B]
    (e : A ≃ₐ[K] B) (n : ℕ) :
    (maximalIdeal B ^ n).comap e.toRingHom = maximalIdeal A ^ n := by
  have hm : (maximalIdeal A).map e.toRingHom = maximalIdeal B := by
    apply IsLocalRing.eq_maximalIdeal
    change (Ideal.map e.toRingEquiv (maximalIdeal A)).IsMaximal
    infer_instance
  rw [← hm, ← Ideal.map_pow, Ideal.comap_map_of_bijective e.toRingHom e.bijective]
variable {R : Type*} [CommRing R] [Algebra ℂ R]
public def bivariateTaylor (q : (ℂ × ℂ) → (R →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0) : R →ₐ[ℂ] Bivariate ℂ :=
  analyticFormal.comp (analyticPullback q hq)
lemma bivariateTaylor_eq (q : (ℂ × ℂ) → (R →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0) :
    bivariateTaylor q hq = (binaryEquiv ℂ).toAlgHom.comp (analyticTaylor q hq) := by
  apply AlgHom.ext
  intro s
  exact ((binaryEquiv ℂ).apply_symm_apply _).symm
lemma bivariateTaylor_exactJets (q : (ℂ × ℂ) → (R →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0) (n : ℕ)
    (hk : RingHom.ker ((Ideal.Quotient.mk (maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom) =
          (RingHom.ker (q 0))^n)
    (hs : Function.Surjective ((Ideal.Quotient.mk (maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom)) :
    RingHom.ker ((Ideal.Quotient.mk (maximalIdeal (Bivariate ℂ)^n)).comp
      (bivariateTaylor q hq).toRingHom) = (RingHom.ker (q 0))^n ∧
    Function.Surjective ((Ideal.Quotient.mk (maximalIdeal (Bivariate ℂ)^n)).comp
      (bivariateTaylor q hq).toRingHom) := by
  rw [bivariateTaylor_eq]
  constructor
  · rw [← RingHom.comap_ker, Ideal.mk_ker] at hk ⊢
    change ((maximalIdeal (Bivariate ℂ)^n).comap (binaryEquiv ℂ).toRingHom).comap
      (analyticTaylor q hq).toRingHom = _
    rwa [localEquiv_comap_pow]
  · intro y
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨s,hs⟩ := hs (Ideal.Quotient.mk _ ((binaryEquiv ℂ).symm f))
    refine ⟨s, Ideal.Quotient.eq.mpr ?_⟩
    have hm : analyticTaylor q hq s - (binaryEquiv ℂ).symm f ∈
        maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n := Ideal.Quotient.eq.mp hs
    rw [← localEquiv_comap_pow (binaryEquiv ℂ) n] at hm
    change (binaryEquiv ℂ) (analyticTaylor q hq s - (binaryEquiv ℂ).symm f) ∈
      maximalIdeal (Bivariate ℂ)^n at hm
    change (binaryEquiv ℂ) (analyticTaylor q hq s) - f ∈ maximalIdeal (Bivariate ℂ)^n
    simpa only [map_sub, AlgEquiv.apply_symm_apply] using hm
lemma bivariateTaylor_comap_maximal (q : (ℂ × ℂ) → (R →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0) :
    (maximalIdeal (Bivariate ℂ)).comap (bivariateTaylor q hq).toRingHom =
      RingHom.ker (q 0) := by
  rw [bivariateTaylor_eq]
  change ((maximalIdeal (Bivariate ℂ)).comap (binaryEquiv ℂ).toRingHom).comap
    (analyticTaylor q hq).toRingHom = _
  have hm := localEquiv_comap_pow (binaryEquiv ℂ) 1
  simp only [pow_one] at hm
  rw [hm]
  exact formalTaylor_comap_maximalIdeal (q 0) (analyticTaylor q hq)
    (analyticTaylor_constantCoeff q hq)
lemma bivariateTaylor_node (q : (ℂ × ℂ) → (R →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0) (g : R)
    (u : (ℂ × ℂ) → ℂ) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (hg : ∀ᶠ z in 𝓝 0, q z g = u z*z.1*z.2) :
    ∃ U : Bivariate ℂ, IsUnit U ∧
      bivariateTaylor q hq g = U * nodeEquation ℂ := by
  let a : analyticFunctionAlgebra := ⟨u,hu⟩
  refine ⟨analyticFormal a, ?_, ?_⟩
  · rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff,
      analyticFormal_constantCoeff]
    exact isUnit_iff_ne_zero.mpr hu0
  · have he := analyticFormal_congr (analyticPullback q hq g)
      (a*analyticFirst*analyticSecond) hg
    change analyticFormal (analyticPullback q hq g) = _
    rw [he, map_mul, map_mul, analyticFormal_first, analyticFormal_second, nodeEquation]
    exact mul_assoc _ _ _
theorem local_nodal_colength (q : (ℂ × ℂ) → (R →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0)
    (hjets : ∀ n : ℕ,
      RingHom.ker ((Ideal.Quotient.mk (maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
        (analyticTaylor q hq).toRingHom) = (RingHom.ker (q 0))^n ∧
      Function.Surjective ((Ideal.Quotient.mk (maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
        (analyticTaylor q hq).toRingHom))
    [hprime : (RingHom.ker (q 0)).IsPrime]
    (A : Type*) [CommRing A] [Algebra R A] [Algebra ℂ A] [IsScalarTower ℂ R A]
    [IsLocalization.AtPrime A (RingHom.ker (q 0))] [IsLocalRing A] [IsNoetherianRing A]
    (f g : R) (u : (ℂ × ℂ) → ℂ) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (hg : ∀ᶠ z in 𝓝 0, q z g = u z*z.1*z.2)
    (hx : restrictX ℂ (bivariateTaylor q hq f) ≠ 0)
    (hz : restrictZ ℂ (bivariateTaylor q hq f) ≠ 0) :
    FiniteDimensional ℂ (A ⧸ Ideal.span {algebraMap R A f, algebraMap R A g}) ∧
    Module.finrank ℂ (A ⧸ Ideal.span {algebraMap R A f, algebraMap R A g}) =
      (restrictX ℂ (bivariateTaylor q hq f)).order.toNat +
        (restrictZ ℂ (bivariateTaylor q hq f)).order.toNat := by
  let T := localTaylorLift (RingHom.ker (q 0)) A (bivariateTaylor q hq)
    (bivariateTaylor_comap_maximal q hq)
  have hT : T.toRingHom.comp (algebraMap R A) = (bivariateTaylor q hq).toRingHom :=
    localTaylorLift_comp _ _ _ _
  have hTs (n : ℕ) := localizedJet_surjective (bivariateTaylor q hq).toRingHom
    T.toRingHom hT (maximalIdeal (Bivariate ℂ)) n
      (bivariateTaylor_exactJets q hq n (hjets n).1 (hjets n).2).2
  have hTk (n : ℕ) := localizedJet_kernel (RingHom.ker (q 0)) (bivariateTaylor q hq).toRingHom
    T.toRingHom hT (maximalIdeal (Bivariate ℂ)) n
      (bivariateTaylor_exactJets q hq n (hjets n).1 (hjets n).2).1
  obtain ⟨U,hU,hgU⟩ := bivariateTaylor_node q hq g u hu hu0 hg
  have hTg : T (algebraMap R A g) = U * nodeEquation ℂ := by
    rw [← hgU]
    exact RingHom.congr_fun hT g
  have hTf : T (algebraMap R A f) = bivariateTaylor q hq f := RingHom.congr_fun hT f
  refine ⟨actual_nodal_intersection_finite T hTs hTk _ _ hU hTg
    (by rwa [hTf]) (by rwa [hTf]), ?_⟩
  have H := actual_nodal_intersection_colength T hTs hTk _ _ hU hTg
    (by rwa [hTf]) (by rwa [hTf])
  rw [hTf] at H
  exact H
end
end MaximalSeshadri.AnalyticCoordinates
end
end
end
end
section -- MOD 131: OAI.AlgebraicGeometry.Seshadri.Nodal.BranchFaithfulness
section
noncomputable section
section
namespace MaximalSeshadri.NodalLocal
noncomputable section
open IsLocalRing
open scoped nonZeroDivisors
lemma principal_curve_dimension_le_one {R : Type*} [CommRing R] [IsDomain R]
    (hd : ringKrullDim R ≤ 2) (g : R) (hg : g ≠ 0) :
    ringKrullDim (R ⧸ Ideal.span {g}) ≤ 1 := by
  apply ENat.WithBot.add_le_add_one_right_iff.mp
  have H := (ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_iff_ne_zero.mpr hg)).trans hd
  simpa only [one_add_one_eq_two] using H
theorem formal_branch_kernel {K R : Type*} [Field K] [CommRing R] [IsDomain R]
    (hd : ringKrullDim R ≤ 2) (g : R) (hg : g ≠ 0)
    [hgp : (Ideal.span {g}).IsPrime]
    (φ : R →+* PowerSeries K) (hφg : φ g = 0)
    (hbranch : ∃ a : R, PowerSeries.constantCoeff (φ a) = 0 ∧ φ a ≠ 0) :
    RingHom.ker φ = Ideal.span {g} := by
  have hI : Ideal.span {g} ≤ RingHom.ker φ := (Ideal.span_singleton_le_iff_mem _).mpr hφg
  let ψ := Ideal.Quotient.lift (Ideal.span {g}) φ hI
  have hcomp : ψ.comp (Ideal.Quotient.mk (Ideal.span {g})) = φ := by
    ext a
    rfl
  let : Ring.KrullDimLE 1 (R ⧸ Ideal.span {g}) :=
    Ring.krullDimLE_iff.mpr (principal_curve_dimension_le_one hd g hg)
  apply (Ideal.injective_lift_iff hI).mp
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  by_contra hne
  have hm : (RingHom.ker ψ).IsMaximal :=
    (RingHom.ker_isPrime ψ).isMaximal_of_ne_bot hne
  let := hm
  have hm' : (RingHom.ker φ).IsMaximal := by
    rw [← hcomp, ← RingHom.comap_ker]
    exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hle : RingHom.ker φ ≤ RingHom.ker (PowerSeries.constantCoeff.comp φ) := by
    intro a ha
    change PowerSeries.constantCoeff (φ a) = 0
    rw [ha, map_zero]
  have he := hm'.eq_of_le (RingHom.ker_isPrime (PowerSeries.constantCoeff.comp φ)).ne_top hle
  obtain ⟨a,ha,han⟩ := hbranch
  exact han (show a ∈ RingHom.ker φ from he ▸ ha)
end
end MaximalSeshadri.NodalLocal
end
end
end
end
section -- MOD 132: OAI.AlgebraicGeometry.Seshadri.Nodal.NodalBranch
section
noncomputable section
section
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open FormalCoordinates NodalLocal IsLocalRing
open scoped Topology
lemma binary_second_jet_witness {R : Type*} [CommRing R] [Algebra ℂ R]
    (τ : R →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ)
    (hs : Function.Surjective ((Ideal.Quotient.mk
      (maximalIdeal (MvPowerSeries (Fin 2) ℂ)^2)).comp τ.toRingHom)) (i : Fin 2) :
    ∃ a : R, MvPowerSeries.constantCoeff (τ a) = 0 ∧
      MvPowerSeries.coeff (Finsupp.single i 1) (τ a) = 1 := by
  obtain ⟨a,ha⟩ := hs (Ideal.Quotient.mk _ (MvPowerSeries.X i))
  have hm := (mem_maximal_sq_iff (τ a - MvPowerSeries.X i)).mp
    (Ideal.Quotient.eq.mp ha)
  refine ⟨a, ?_, ?_⟩
  · simpa using hm.1
  · simpa [sub_eq_zero] using hm.2 i
lemma bivariate_branch_witnesses {R : Type*} [CommRing R] [Algebra ℂ R]
    (τ : R →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ)
    (hs : Function.Surjective ((Ideal.Quotient.mk
      (maximalIdeal (MvPowerSeries (Fin 2) ℂ)^2)).comp τ.toRingHom)) :
    (∃ a : R, PowerSeries.constantCoeff (restrictX ℂ ((binaryEquiv ℂ) (τ a))) = 0 ∧
      restrictX ℂ ((binaryEquiv ℂ) (τ a)) ≠ 0) ∧
    (∃ a : R, PowerSeries.constantCoeff (restrictZ ℂ ((binaryEquiv ℂ) (τ a))) = 0 ∧
      restrictZ ℂ ((binaryEquiv ℂ) (τ a)) ≠ 0) := by
  constructor
  · obtain ⟨a,ha0,ha1⟩ := binary_second_jet_witness τ hs 1
    refine ⟨a, ?_, ?_⟩
    · exact (binaryEquiv_constantCoeff _).trans ha0
    · intro h
      have H := congrArg (PowerSeries.coeff 1) h
      have he : Finsupp.cons 0 (Finsupp.cons 1 (0 : Fin 0 →₀ ℕ)) =
          Finsupp.single (1 : Fin 2) 1 := by
        ext j
        fin_cases j
        · simp
        · change (Finsupp.cons _ (Finsupp.cons _ 0)) (Fin.succ (0 : Fin 1)) = _
          rw [Finsupp.cons_succ]
          simp
      simp only [map_zero, restrictX_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply] at H
      change PowerSeries.coeff 1 (PowerSeries.coeff 0 ((binaryEquiv ℂ) (τ a))) = 0 at H
      rw [binaryEquiv_coeff,he,ha1] at H
      exact one_ne_zero H
  · obtain ⟨a,ha0,ha1⟩ := binary_second_jet_witness τ hs 0
    refine ⟨a, ?_, ?_⟩
    · rw [← restrict_constants]
      exact (binaryEquiv_constantCoeff _).trans ha0
    · intro h
      have H := congrArg (PowerSeries.coeff 1) h
      have he : Finsupp.cons 1 (Finsupp.cons 0 (0 : Fin 0 →₀ ℕ)) =
          Finsupp.single (0 : Fin 2) 1 := by
        ext j
        fin_cases j
        · simp
        · change (Finsupp.cons _ (Finsupp.cons _ 0)) (Fin.succ (0 : Fin 1)) = _
          rw [Finsupp.cons_succ]
          simp
      change PowerSeries.coeff 1 (PowerSeries.map PowerSeries.constantCoeff
        ((binaryEquiv ℂ) (τ a))) = 0 at H
      rw [PowerSeries.coeff_map] at H
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at H
      change PowerSeries.coeff 0 (PowerSeries.coeff 1 ((binaryEquiv ℂ) (τ a))) = 0 at H
      rw [binaryEquiv_coeff,he,ha1] at H
      exact one_ne_zero H
theorem nodal_branch_kernels {R : Type*} [CommRing R] [Algebra ℂ R] [IsDomain R]
    (hd : ringKrullDim R ≤ 2)
    (q : (ℂ × ℂ) → (R →ₐ[ℂ] ℂ)) (hq : ∀ a, AnalyticAt ℂ (fun z => q z a) 0)
    (hs : Function.Surjective ((Ideal.Quotient.mk
      (maximalIdeal (MvPowerSeries (Fin 2) ℂ)^2)).comp (analyticTaylor q hq).toRingHom))
    (g : R) (hg0 : g ≠ 0) [hgp : (Ideal.span {g}).IsPrime]
    (u : (ℂ × ℂ) → ℂ) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (hg : ∀ᶠ z in 𝓝 0, q z g = u z*z.1*z.2) :
    RingHom.ker ((restrictX ℂ).comp (bivariateTaylor q hq)).toRingHom = Ideal.span {g} ∧
    RingHom.ker ((restrictZ ℂ).comp (bivariateTaylor q hq)).toRingHom = Ideal.span {g} := by
  obtain ⟨U,hU,hgU⟩ := bivariateTaylor_node q hq g u hu hu0 hg
  have hw := bivariate_branch_witnesses (analyticTaylor q hq) hs
  have he (a : R) : (binaryEquiv ℂ) (analyticTaylor q hq a) = bivariateTaylor q hq a := by
    rw [bivariateTaylor_eq]; rfl
  simp only [he] at hw
  constructor
  · apply formal_branch_kernel hd g hg0 _ _ hw.1
    change restrictX ℂ (bivariateTaylor q hq g) = 0
    simp [hgU, nodeEquation]
  · apply formal_branch_kernel hd g hg0 _ _ hw.2
    change restrictZ ℂ (bivariateTaylor q hq g) = 0
    simp [hgU, nodeEquation]
theorem integral_nodal_colength {R : Type*} [CommRing R] [Algebra ℂ R] [IsDomain R]
    (hd : ringKrullDim R ≤ 2)
    (q : (ℂ × ℂ) → (R →ₐ[ℂ] ℂ)) (hq : ∀ a, AnalyticAt ℂ (fun z => q z a) 0)
    (hjets : ∀ n : ℕ,
      RingHom.ker ((Ideal.Quotient.mk (maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
        (analyticTaylor q hq).toRingHom) = (RingHom.ker (q 0))^n ∧
      Function.Surjective ((Ideal.Quotient.mk (maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
        (analyticTaylor q hq).toRingHom))
    [hprime : (RingHom.ker (q 0)).IsPrime]
    (A : Type*) [CommRing A] [Algebra R A] [Algebra ℂ A] [IsScalarTower ℂ R A]
    [IsLocalization.AtPrime A (RingHom.ker (q 0))] [IsLocalRing A] [IsNoetherianRing A]
    (f g : R) (hg0 : g ≠ 0) [hgp : (Ideal.span {g}).IsPrime]
    (u : (ℂ × ℂ) → ℂ) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (hg : ∀ᶠ z in 𝓝 0, q z g = u z*z.1*z.2)
    (hf : f ∉ Ideal.span {g}) :
    FiniteDimensional ℂ (A ⧸ Ideal.span {algebraMap R A f, algebraMap R A g}) ∧
    Module.finrank ℂ (A ⧸ Ideal.span {algebraMap R A f, algebraMap R A g}) =
      (restrictX ℂ (bivariateTaylor q hq f)).order.toNat +
        (restrictZ ℂ (bivariateTaylor q hq f)).order.toNat := by
  have hk := nodal_branch_kernels hd q hq (hjets 2).2 g hg0 u hu hu0 hg
  apply local_nodal_colength q hq hjets A f g u hu hu0 hg
  · intro h
    apply hf
    rw [← hk.1]
    exact h
  · intro h
    apply hf
    rw [← hk.2]
    exact h
end
end MaximalSeshadri.AnalyticCoordinates
end
end
end
end
section -- MOD 133: OAI.AlgebraicGeometry.Seshadri.Nodal.NodalGlobalBound
section
noncomputable section
section
namespace MaximalSeshadri.LocalComparison
noncomputable section
open IsLocalRing MaximalSeshadri.NodalLocal
variable {K R S : Type*} [Field K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S]
theorem formal_quotient_finrank_le [IsNoetherianRing S] [IsLocalRing S]
    (τ : R →ₐ[K] S) (I : Ideal R) [FiniteDimensional K (R ⧸ I)]
    [FiniteDimensional K (S ⧸ I.map τ.toRingHom)]
    (hs : ∀ n : ℕ, Function.Surjective
      ((Ideal.Quotient.mk (maximalIdeal S ^ n)).comp τ.toRingHom)) :
    Module.finrank K (S ⧸ I.map τ.toRingHom) ≤ Module.finrank K (R ⧸ I) := by
  obtain ⟨N,hN⟩ := exists_pow_le_of_finite (K := K) (I.map τ.toRingHom)
  let q : (R ⧸ I) →ₐ[K] (S ⧸ I.map τ.toRingHom) :=
    Ideal.quotientMapₐ (I.map τ.toRingHom) τ Ideal.le_comap_map
  exact LinearMap.finrank_le_finrank_of_surjective (f := q.toLinearMap)
    (quotientMap_surjective_of_finiteJet τ.toRingHom (maximalIdeal S) I N (hs N) hN)
theorem nodal_branch_sum_le_affine (τ : R →ₐ[K] Bivariate K)
    (hs : ∀ n : ℕ, Function.Surjective
      ((Ideal.Quotient.mk (maximalIdeal (Bivariate K) ^ n)).comp τ.toRingHom))
    (f g : R) [FiniteDimensional K (R ⧸ Ideal.span {f,g})]
    {u : Bivariate K} (hu : IsUnit u) (hg : τ g = u * nodeEquation K)
    (hx : restrictX K (τ f) ≠ 0) (hz : restrictZ K (τ f) ≠ 0) :
    (restrictX K (τ f)).order.toNat + (restrictZ K (τ f)).order.toNat ≤
      Module.finrank K (R ⧸ Ideal.span {f,g}) := by
  have he := map_nodal_intersection_ideal τ f g hu hg
  let : FiniteDimensional K (Bivariate K ⧸ (Ideal.span {f,g}).map τ.toRingHom) := by
    rw [he]
    exact finite_intersection_quotient K (τ f) hx hz
  have hb := formal_quotient_finrank_le τ (Ideal.span {f,g}) hs
  rw [he,nodal_intersection_colength K (τ f) hx hz] at hb
  exact hb
end
end MaximalSeshadri.LocalComparison
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open AlgebraicJets FormalCoordinates LocalComparison NodalLocal IsLocalRing
open scoped Topology
theorem integral_nodal_branch_sum_le_affine {R : Type*} [CommRing R]
    [Algebra ℂ R] [IsDomain R] (hd : ringKrullDim R ≤ 2)
    (q : (ℂ × ℂ) → (R →ₐ[ℂ] ℂ)) (hq : ∀ a, AnalyticAt ℂ (fun z => q z a) 0)
    (hjets : ∀ n : ℕ,
      RingHom.ker ((Ideal.Quotient.mk (maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
        (analyticTaylor q hq).toRingHom) = (RingHom.ker (q 0))^n ∧
      Function.Surjective ((Ideal.Quotient.mk (maximalIdeal (MvPowerSeries (Fin 2) ℂ)^n)).comp
        (analyticTaylor q hq).toRingHom))
    (f g : R) (hg0 : g ≠ 0) [hgp : (Ideal.span {g}).IsPrime]
    [FiniteDimensional ℂ (R ⧸ Ideal.span {f,g})]
    (u : (ℂ × ℂ) → ℂ) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (hg : ∀ᶠ z in 𝓝 0, q z g = u z*z.1*z.2) (hf : f ∉ Ideal.span {g}) :
    (restrictX ℂ (bivariateTaylor q hq f)).order.toNat +
      (restrictZ ℂ (bivariateTaylor q hq f)).order.toNat ≤
        Module.finrank ℂ (R ⧸ Ideal.span {f,g}) := by
  have hk := nodal_branch_kernels hd q hq (hjets 2).2 g hg0 u hu hu0 hg
  obtain ⟨U,hU,hgU⟩ := bivariateTaylor_node q hq g u hu hu0 hg
  apply nodal_branch_sum_le_affine (bivariateTaylor q hq)
    (fun n => (bivariateTaylor_exactJets q hq n (hjets n).1 (hjets n).2).2) f g hU hgU
  · intro h
    apply hf
    rw [← hk.1]
    exact h
  · intro h
    apply hf
    rw [← hk.2]
    exact h
end
end MaximalSeshadri.AnalyticCoordinates
end
end
end
end
namespace SeshBridge
open AlgebraicGeometry CategoryTheory OAI.MaximalSeshadri.Geometry
public def b1 : Prop := ∀ {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
      [IsNoetherianRing S] [IsLocalRing S] (τ : R →ₐ[K] S) (I : Ideal R)
      [FiniteDimensional K (R ⧸ I)] [FiniteDimensional K (S ⧸ I.map τ.toRingHom)],
      (∀ n : ℕ, Function.Surjective ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal S ^ n)).comp τ.toRingHom)) →
      Module.finrank K (S ⧸ I.map τ.toRingHom) ≤ Module.finrank K (R ⧸ I)
end SeshBridge
end OAI
namespace OMA.R_wp_nagata_biran_conjecture_R2_H4_R1_H2_R1
open AlgebraicGeometry CategoryTheory OAI.MaximalSeshadri.Geometry
def H1 : Prop := OAI.SeshBridge.b1
def H2 : Prop := OAI.SeshBridge.b1 → OAI.SeshBridge.b0 → (∀ (S : Surface) (L : LineBundle S.scheme),
      LineBundle.IsAmple S.scheme L → EventualMaximalSeshadri S L) ∧
    (∀ (S : Surface) (L : LineBundle S.scheme), L.IsAmple →
      ∃ b c e z : ℤ, ∀ n : ℕ,
        selfIntersection S L*(n:ℤ)^2+b*n+c ≤ 2*(cohomologyDimension S.structureMap (L.pow n).sheaf 0 : ℤ) ∧
        2*(cohomologyDimension S.structureMap (L.pow n).sheaf 0 : ℤ) ≤ selfIntersection S L*(n:ℤ)^2+e*n+z) ∧
    (∀ (S : Surface) (C : IntegralCurve S) (A : LineBundle S.scheme), A.IsAmple →
      ∀ (L : LineBundle S.scheme) (n : ℕ),
        eulerCharacteristic (C.embedding ≫ S.structureMap) 1 ((L.pullback C.embedding).pow n).sheaf -
          eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (OAI.MaximalSeshadri.Frames.O C.scheme) =
          (n : ℤ) * curveDegree S L C) ∧
    (∀ (S : Surface) (C : IntegralCurve S) (L : LineBundle S.scheme), L.IsAmple →
      0 < curveDegree S L C) ∧
    (∀ (S : Surface) (C : IntegralCurve S) (A : LineBundle S.scheme), A.IsAmple →
      ∀ (M : LineBundle C.scheme),
        0 ≤ eulerCharacteristic (C.embedding ≫ S.structureMap) 1 M.sheaf -
          eulerCharacteristic (C.embedding ≫ S.structureMap) 1 (OAI.MaximalSeshadri.Frames.O C.scheme) →
        cohomologyDimension (C.embedding ≫ S.structureMap) M.sheaf 1 ≤
          cohomologyDimension (C.embedding ≫ S.structureMap) (OAI.MaximalSeshadri.Frames.O C.scheme) 1)
theorem main : H1 → H2 → OMA.R_wp_nagata_biran_conjecture_R2_H4_R1.H2 :=
  fun h1 h2 p0 => h2 h1 p0
end OMA.R_wp_nagata_biran_conjecture_R2_H4_R1_H2_R1
