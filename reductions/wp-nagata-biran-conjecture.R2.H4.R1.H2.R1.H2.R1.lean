import OMAReductions.R_wp_nagata_biran_conjecture_R2_H4_R1_H2_R1
/-!
Adapted under Apache License 2.0 from:
OpenAI, openai/math (https://github.com/openai/math,
commit 0364b3e0, license Apache-2.0),
paths lean/OAI/AlgebraicGeometry/Seshadri/*.lean.
-/

namespace OAI
section -- MOD 134: OAI.AlgebraicGeometry.Seshadri.Nodal.NodalCurveDegree
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
open MaximalSeshadri.AnalyticCoordinates MaximalSeshadri.AlgebraicJets
open MaximalSeshadri.LocalComparison MaximalSeshadri.NodalLocal
open scoped Topology
variable {X Y : Scheme.{0}}
theorem projective_nodal_degree_bound [IsIntegral X] [IsNoetherian X]
    {σ : Type} [Fintype σ]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {M : X.Modules}
    (a : σ → (O X ⟶ M)) (ha : (⨆ i, SectionOpens.isoOpen (a i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (baseScalars p) a ha)]
    (L : LineBundle X) (s : O X ⟶ L.sheaf) (hs : s ≠ 0)
    (i : Y ⟶ X) [IsOpenImmersion i] [IsAffine Y] [IsNoetherian Y] [Nonempty Y]
    (e : L.sheaf.restrict i ≅ O Y)
    {R : Type} [CommRing R] [Algebra ℂ R] [IsDomain R]
    (hR : ringKrullDim R ≤ 2)
    (q : (ℂ × ℂ) → (R →ₐ[ℂ] ℂ)) (hq : ∀ t, AnalyticAt ℂ (fun z => q z t) 0)
    (hjets : ∀ n : ℕ,
      RingHom.ker ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom) =
          (RingHom.ker (q 0))^n ∧
      Function.Surjective ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom))
    (f g : R) (hg0 : g ≠ 0) [hgp : (Ideal.span {g}).IsPrime]
    (u : (ℂ × ℂ) → ℂ) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (hg : ∀ᶠ z in 𝓝 0, q z g = u z*z.1*z.2) (hf : f ∉ Ideal.span {g})
    (π : letI : Algebra ℂ Γ(Y,⊤) := (baseScalars (i ≫ p)).toAlgebra
      R →ₐ[ℂ] Γ(Y,⊤)) (hπ : Function.Surjective π)
    (hker : letI : Algebra ℂ Γ(Y,⊤) := (baseScalars (i ≫ p)).toAlgebra
      RingHom.ker π.toRingHom = Ideal.span {g})
    (hcoeff : π f = coefficient e (restrictSection i s)) :
    (((restrictX ℂ (bivariateTaylor q hq f)).order.toNat +
      (restrictZ ℂ (bivariateTaylor q hq f)).order.toNat : ℕ) : ℤ) ≤
        eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (O X) := by
  let : Algebra ℂ Γ(Y,⊤) := (baseScalars (i ≫ p)).toAlgebra
  let E := principalIntersectionEquiv π hπ g hker f
  have hfin := projective_local_section_quotient_finite p hd a ha L s hs i e
  have hb := projective_local_section_length_le_degree p hd a ha L s hs i e
  rw [← hcoeff] at hfin hb
  let : FiniteDimensional ℂ (Γ(Y,⊤) ⧸ Ideal.span {π f}) := hfin
  let : FiniteDimensional ℂ (R ⧸ Ideal.span {f,g}) :=
    FiniteDimensional.of_injective E.toLinearMap E.injective
  have hn := integral_nodal_branch_sum_le_affine hR q hq hjets f g hg0 u hu hu0 hg hf
  rw [E.toLinearEquiv.finrank_eq] at hn
  exact (Int.ofNat_le.mpr hn).trans hb
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 136: OAI.AlgebraicGeometry.Seshadri.Nodal.NodalDegree
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
open MaximalSeshadri.AnalyticCoordinates MaximalSeshadri.AlgebraicJets
open MaximalSeshadri.LocalComparison MaximalSeshadri.NodalLocal
open scoped Topology
variable {X Z : Scheme.{0}}
public def structuralChartMap (p : Z ⟶ Spec (CommRingCat.of ℂ)) (j : X ⟶ Z) (U : Z.Opens) :
    letI : Algebra ℂ Γ(U.toScheme,⊤) := (baseScalars (U.ι ≫ p)).toAlgebra
    letI : Algebra ℂ Γ((j ⁻¹ᵁ U).toScheme,⊤) :=
      (baseScalars ((j ⁻¹ᵁ U).ι ≫ (j ≫ p))).toAlgebra
    Γ(U.toScheme,⊤) →ₐ[ℂ] Γ((j ⁻¹ᵁ U).toScheme,⊤) := by
  letI : Algebra ℂ Γ(U.toScheme,⊤) := (baseScalars (U.ι ≫ p)).toAlgebra
  letI : Algebra ℂ Γ((j ⁻¹ᵁ U).toScheme,⊤) :=
    (baseScalars ((j ⁻¹ᵁ U).ι ≫ (j ≫ p))).toAlgebra
  refine { (j ∣_ U).appTop.hom with commutes' := ?_ }
  intro c
  change (j ∣_ U).appTop (baseScalars (U.ι ≫ p) c) =
    baseScalars ((j ⁻¹ᵁ U).ι ≫ (j ≫ p)) c
  have hc : (j ∣_ U) ≫ (U.ι ≫ p) = (j ⁻¹ᵁ U).ι ≫ (j ≫ p) := by
    rw [← Category.assoc,morphismRestrict_ι j U,Category.assoc]
  rw [← hc,baseScalars_comp_actual]
  rfl
lemma structuralChartMap_surjective (p : Z ⟶ Spec (CommRingCat.of ℂ))
    (j : X ⟶ Z) [IsClosedImmersion j] (U : Z.affineOpens) :
    Function.Surjective (structuralChartMap p j U.1) := by
  exact (j ∣_ U.1).app_surjective ⊤ (isAffineOpen_top U.1.toScheme)
theorem actual_pullback_nodal_degree_bound [IsIntegral X] [IsNoetherian X]
    (p : Z ⟶ Spec (CommRingCat.of ℂ)) (j : X ⟶ Z) [IsClosedImmersion j]
    [IsProper (j ≫ p)] (hd : topologicalKrullDim X = 1)
    {σ : Type} [Fintype σ] {M : X.Modules}
    (a : σ → (O X ⟶ M)) (ha : (⨆ k, SectionOpens.isoOpen (a k)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (baseScalars (j ≫ p)) a ha)]
    (L : LineBundle Z) (s : O Z ⟶ L.sheaf)
    (U : Z.affineOpens) [Nonempty (j ⁻¹ᵁ U.1).toScheme]
    [IsDomain Γ(U.1.toScheme,⊤)]
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (hR : ringKrullDim Γ(U.1.toScheme,⊤) ≤ 2)
    (q : letI : Algebra ℂ Γ(U.1.toScheme,⊤) := (baseScalars (U.1.ι ≫ p)).toAlgebra
      (ℂ × ℂ) → (Γ(U.1.toScheme,⊤) →ₐ[ℂ] ℂ))
    (hq : ∀ t, AnalyticAt ℂ (fun z => q z t) 0)
    (hjets : letI : Algebra ℂ Γ(U.1.toScheme,⊤) := (baseScalars (U.1.ι ≫ p)).toAlgebra
      ∀ n : ℕ,
      RingHom.ker ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom) =
          (RingHom.ker (q 0))^n ∧
      Function.Surjective ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom))
    (g : Γ(U.1.toScheme,⊤)) (hg0 : g ≠ 0) [hgp : (Ideal.span {g}).IsPrime]
    (hker : RingHom.ker (j ∣_ U.1).appTop.hom = Ideal.span {g})
    (u : (ℂ × ℂ) → ℂ) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (hg : ∀ᶠ z in 𝓝 0, q z g = u z*z.1*z.2)
    (hf : coefficient e (restrictSection U.1.ι s) ∉ Ideal.span {g}) :
    letI : Algebra ℂ Γ(U.1.toScheme,⊤) := (baseScalars (U.1.ι ≫ p)).toAlgebra
    let f := coefficient e (restrictSection U.1.ι s)
    (((restrictX ℂ (bivariateTaylor q hq f)).order.toNat +
      (restrictZ ℂ (bivariateTaylor q hq f)).order.toNat : ℕ) : ℤ) ≤
      eulerCharacteristic (j ≫ p) 1 ((Scheme.Modules.pullback j).obj L.sheaf) -
         eulerCharacteristic (j ≫ p) 1 (O X) := by
  let : Algebra ℂ Γ(U.1.toScheme,⊤) := (baseScalars (U.1.ι ≫ p)).toAlgebra
  let : IsAffine (j ⁻¹ᵁ U.1).toScheme := U.2.preimage j
  let : IsNoetherian (j ⁻¹ᵁ U.1).toScheme := {}
  obtain ⟨eF,he⟩ := exists_restricted_pullback_frame j U.1 e s
  have hs : pullbackSection j s ≠ 0 := by
    intro hz
    have hzero : coefficient eF
        (restrictSection (j ⁻¹ᵁ U.1).ι (pullbackSection j s)) = 0 := by
      rw [hz,restrictSection_zero,coefficient_zero]
    rw [he] at hzero
    apply hf
    rw [← hker]
    exact hzero
  exact projective_nodal_degree_bound (j ≫ p) hd a ha (L.pullback j)
    (pullbackSection j s) hs (j ⁻¹ᵁ U.1).ι eF hR q hq hjets
    (coefficient e (restrictSection U.1.ι s)) g hg0 u hu hu0 hg hf
    (structuralChartMap p j U.1) (structuralChartMap_surjective p j U) hker he.symm
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 137: OAI.AlgebraicGeometry.Seshadri.Projective.FramedMaps
section
noncomputable section
noncomputable section
open CategoryTheory
open CategoryTheory.Category CategoryTheory.Functor
universe v u v₁ v₂ u₁ u₂
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames
variable {K σ ι : Type 0} [CommRing K] {X : Scheme.{0}} {M : X.Modules}
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable (k : K →+* Γ(X, ⊤)) (s : σ → (O X ⟶ M))
  (U : ι → X.Opens) (hc : (⨆ i, U i) = ⊤)
  (e : ∀ i, M.restrict (U i).ι ≅ O (U i).toScheme) (a : ι → σ)
  (hnorm : ∀ i, coefficient (e i) (restrictSection (U i).ι (s (a i))) = 1)
public def framedSectionsMorphism : X ⟶ Proj (homogeneousSubmodule σ K) :=
  (atlasOfFramedSections k s (X.openCoverOfIsOpenCover U hc) e a hnorm).morphism

lemma framedSectionsMorphism_local (i : ι) :
    (U i).ι ≫ framedSectionsMorphism k s U hc e a hnorm =
      coordinatesMap (U i).toScheme ((U i).ι.appTop.hom.comp k)
        (fun j => coefficient (e i) (restrictSection (U i).ι (s j))) (a i) (hnorm i) :=
  CoordinateAtlas.cover_morphism
    (atlasOfFramedSections k s (X.openCoverOfIsOpenCover U hc) e a hnorm) i
theorem framedSectionsMorphism_preimage (j : σ) :
    framedSectionsMorphism k s U hc e a hnorm ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule σ K) (MvPolynomial.X j) = SectionOpens.isoOpen (s j) := by
  ext x
  have hx : x ∈ ⨆ i, U i := by rw [hc]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  have H : (U i).ι ⁻¹ᵁ (framedSectionsMorphism k s U hc e a hnorm ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule σ K) (MvPolynomial.X j)) =
      (U i).ι ⁻¹ᵁ SectionOpens.isoOpen (s j) := by
    rw [← Scheme.Hom.comp_preimage, framedSectionsMorphism_local,
      coordinatesMap_preimage, preimage_isoOpen (s j) (U i).ι (e i)]
  exact Set.ext_iff.mp (congrArg SetLike.coe H) (⟨x, hi⟩ : (U i).toScheme)

theorem framedSectionsMorphism_over :
    framedSectionsMorphism k s U hc e a hnorm ≫ projectiveBase =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom k) := by
  apply (X.openCoverOfIsOpenCover U hc).hom_ext
  intro i
  change ι at i
  change (U i).ι ≫ _ = (U i).ι ≫ _
  rw [← Category.assoc, framedSectionsMorphism_local, coordinatesMap_over,
    ← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp]
  rfl
public instance framedSectionsMorphism_proper
    [IsProper (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom k))] :
    IsProper (framedSectionsMorphism k s U hc e a hnorm) := by
  have : IsProper (framedSectionsMorphism k s U hc e a hnorm ≫ projectiveBase) := by
    rw [framedSectionsMorphism_over]
    infer_instance
  exact IsProper.of_comp _ projectiveBase
theorem framedSectionsMorphism_closed
    [IsProper (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom k))]
    (hU : ∀ i, SectionOpens.isoOpen (s (a i)) = U i)
    (haff : ∀ i, IsAffine (U i).toScheme)
    (hgen : ∀ i, Function.Surjective
      (eval₂Hom ((U i).ι.appTop.hom.comp k)
        (fun j => coefficient (e i) (restrictSection (U i).ι (s j))))) :
    IsClosedImmersion (framedSectionsMorphism k s U hc e a hnorm) := by
  let V (i : ι) := Proj.basicOpen (homogeneousSubmodule σ K) (MvPolynomial.X (a i))
  let k' (i : ι) := (U i).ι.appTop.hom.comp k
  let b (i : ι) (j : σ) := coefficient (e i) (restrictSection (U i).ι (s j))
  let g (i : ι) := (U i).toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (evalAway (𝒜 := homogeneousSubmodule σ K) (eval₂Hom (k' i) (b i)) (MvPolynomial.X (a i))
      (by simpa only [eval₂Hom_X', b, hnorm] using (isUnit_one : IsUnit (1 : Γ((U i).toScheme, ⊤))))))
  let ep (i : ι) := Proj.basicOpenIsoSpec (homogeneousSubmodule σ K) (MvPolynomial.X (a i))
    (isHomogeneous_X K (a i)) (by decide : 0 < (1 : ℕ))
  apply MaximalSeshadri.Geometry.closedImmersion_of_source_charts
    (framedSectionsMorphism k s U hc e a hnorm) U V hc (fun i => g i ≫ (ep i).inv)
  · intro i
    let : IsAffine (U i).toScheme := haff i
    have : IsClosedImmersion (g i) := normalized_coordinates_closed (k' i) (b i) (a i) (hnorm i) (hgen i)
    infer_instance
  · intro i
    rw [framedSectionsMorphism_local]
    rfl
  · intro i
    exact (framedSectionsMorphism_preimage k s U hc e a hnorm (a i)).trans (hU i)
end
end MaximalSeshadri.Projective
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames
variable {K σ ι κ : Type 0} [CommRing K] {X : Scheme.{0}} {M : X.Modules}
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
theorem framedSectionsMorphism_eq (k : K →+* Γ(X, ⊤)) (s : σ → (O X ⟶ M))
    (U : ι → X.Opens) (hc : (⨆ i, U i) = ⊤)
    (e : ∀ i, M.restrict (U i).ι ≅ O (U i).toScheme) (a : ι → σ)
    (hnorm : ∀ i, coefficient (e i) (restrictSection (U i).ι (s (a i))) = 1)
    (V : κ → X.Opens) (hd : (⨆ i, V i) = ⊤)
    (d : ∀ i, M.restrict (V i).ι ≅ O (V i).toScheme) (b : κ → σ)
    (hnorm' : ∀ i, coefficient (d i) (restrictSection (V i).ι (s (b i))) = 1) :
    framedSectionsMorphism k s U hc e a hnorm =
      framedSectionsMorphism k s V hd d b hnorm' := by
  let W : ι ⊕ κ → X.Opens := Sum.elim U V
  have hw : (⨆ i, W i) = ⊤ := by
    apply top_unique
    rw [← hc]
    apply iSup_le
    intro i
    exact le_iSup W (Sum.inl i)
  let E : ∀ i, M.restrict (W i).ι ≅ O (W i).toScheme :=
    fun i => match i with | Sum.inl j => e j | Sum.inr j => d j
  let A : ι ⊕ κ → σ := Sum.elim a b
  have hN : ∀ i, coefficient (E i) (restrictSection (W i).ι (s (A i))) = 1 := by
    rintro (i | i)
    · exact hnorm i
    · exact hnorm' i
  let F := framedSectionsMorphism k s W hw E A hN
  have hleft : framedSectionsMorphism k s U hc e a hnorm = F := by
    apply (X.openCoverOfIsOpenCover U hc).hom_ext
    intro i
    change ι at i
    change (U i).ι ≫ _ = (U i).ι ≫ F
    rw [framedSectionsMorphism_local]
    exact (framedSectionsMorphism_local k s W hw E A hN (Sum.inl i)).symm
  have hright : framedSectionsMorphism k s V hd d b hnorm' = F := by
    apply (X.openCoverOfIsOpenCover V hd).hom_ext
    intro i
    change κ at i
    change (V i).ι ≫ _ = (V i).ι ≫ F
    rw [framedSectionsMorphism_local]
    exact (framedSectionsMorphism_local k s W hw E A hN (Sum.inr i)).symm
  exact hleft.trans hright.symm
lemma framedSectionsMorphism_eq_sectionsMorphism (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (U : ι → X.Opens) (hc : (⨆ i, U i) = ⊤)
    (e : ∀ i, M.restrict (U i).ι ≅ O (U i).toScheme) (a : ι → σ)
    (hnorm : ∀ i, coefficient (e i) (restrictSection (U i).ι (s (a i))) = 1) :
    framedSectionsMorphism k s U hc e a hnorm = sectionsMorphism k s hs :=
  framedSectionsMorphism_eq k s U hc e a hnorm
    (fun i => SectionOpens.isoOpen (s i)) hs (fun i => sectionFrame (s i)) id
    (fun i => sectionFrame_normalized (s i))
end
end MaximalSeshadri.Projective
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames MaximalSeshadri.Projective
variable {X : Scheme}
lemma isIso_restricted_section {M : X.Modules} (s : O X ⟶ M) (U : X.Opens)
    (hU : SectionOpens.isoOpen s = U) : IsIso (restrictSection U.ι s) := by
  subst U
  exact (sectionFrame s).isIso_inv
theorem LineBundle.power_extension_ratio [IsIntegral X] [CompactSpace X] (L : LineBundle X)
    (s : GlobalSections X L.sheaf) (hD : (sectionOpen X s : Set X).Nonempty)
    (f : Γ((sectionOpen X s).toScheme, ⊤)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : GlobalSections X (modulePow X L.sheaf n),
      restrictSection (sectionOpen X s).ι t = scalarEnd f ≫
        restrictSection (sectionOpen X s).ι (powerSection s n) := by
  obtain ⟨N, hN⟩ := L.power_extension s hD ((sectionOpen X s).topIso.hom f)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨t, ht⟩ := hN n hn
  refine ⟨t, ?_⟩
  apply (openSectionEquiv (modulePow X L.sheaf n) (sectionOpen X s)).injective
  erw [openSectionEquiv_restrict, openSectionEquiv_scalar, openSectionEquiv_restrict]
  exact ht
lemma coefficient_ratio {M : X.Modules} {U : X.Opens}
    (e : M.restrict U.ι ≅ O U.toScheme) (s t : O X ⟶ M)
    (f : Γ(U.toScheme, ⊤)) (hs : coefficient e (restrictSection U.ι s) = 1)
    (ht : restrictSection U.ι t = scalarEnd f ≫ restrictSection U.ι s) :
    coefficient e (restrictSection U.ι t) = f := by
  rw [ht]
  change endValue (scalarEnd f ≫ restrictSection U.ι s ≫ e.hom) = f
  rw [endValue_comp, endValue_scalarEnd]
  change f * coefficient e (restrictSection U.ι s) = f
  rw [hs, mul_one]
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames MaximalSeshadri.Projective
variable {X : Scheme} {K ι : Type} [CommRing K] [Fintype ι]
theorem LineBundle.power_section_embedding [IsIntegral X] [CompactSpace X]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p] (L : LineBundle X)
    (s : ι → GlobalSections X L.sheaf)
    (hc : (⨆ i, sectionOpen X (s i)) = ⊤)
    (haff : ∀ i, IsAffineOpen (sectionOpen X (s i)))
    (hne : ∀ i, (sectionOpen X (s i) : Set X).Nonempty) :
    ∃ n : ℕ, 0 < n ∧ ∃ σ : Type, ∃ _ : Fintype σ,
      ∃ t : σ → GlobalSections X (modulePow X L.sheaf n),
      ∃ ht : (⨆ i, SectionOpens.isoOpen (t i)) = ⊤,
        IsClosedImmersion (sectionsMorphism
          (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) t ht) := by
  classical
  let k := p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  let U (i : ι) := sectionOpen X (s i)
  have hfinite (i : ι) : ∃ m : ℕ, ∃ b : Fin m → Γ((U i).toScheme, ⊤),
      Function.Surjective (eval₂Hom ((U i).ι.appTop.hom.comp k) b) := by
    let : IsAffine (U i).toScheme := haff i
    obtain ⟨m, b, hb⟩ := affine_coordinate_generators ((U i).ι ≫ p)
    refine ⟨m, b, ?_⟩
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_assoc, k] using hb
  choose m b hb using hfinite
  choose N hN using fun i j => L.power_extension_ratio (s i) (hne i) (b i j)
  let n := max 1 (Finset.univ.sup (fun v : (i : ι) × Fin (m i) => N v.1 v.2))
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hn' (i : ι) (j : Fin (m i)) : N i j ≤ n :=
    (Finset.le_sup (f := fun v : (i : ι) × Fin (m i) => N v.1 v.2)
      (Finset.mem_univ ⟨i, j⟩)).trans (le_max_right _ _)
  choose t ht using fun i j => hN i j n (hn' i j)
  let σ := ι ⊕ ((i : ι) × Fin (m i))
  let S : σ → GlobalSections X (modulePow X L.sheaf n) :=
    Sum.elim (fun i => powerSection (s i) n) (fun v => t v.1 v.2)
  have hU (i : ι) : SectionOpens.isoOpen (S (Sum.inl i)) = U i :=
    L.sectionOpen_power (s i) hn
  have hSn (i : ι) : IsIso (restrictSection (U i).ι (S (Sum.inl i))) :=
    isIso_restricted_section _ _ (hU i)
  let e (i : ι) : (modulePow X L.sheaf n).restrict (U i).ι ≅ O (U i).toScheme :=
    (asIso (restrictSection (U i).ι (S (Sum.inl i)))).symm
  have hnorm (i : ι) : coefficient (e i) (restrictSection (U i).ι (S (Sum.inl i))) = 1 :=
    coefficient_frame (e i)
  have hS : (⨆ v, SectionOpens.isoOpen (S v)) = ⊤ := by
    apply top_unique
    rw [← hc]
    apply iSup_le
    intro i
    exact (le_of_eq (hU i).symm).trans (le_iSup (fun v : σ => SectionOpens.isoOpen (S v)) (Sum.inl i))
  have hproper : IsProper (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom k)) := by
    rw [toSpec_scalarMap]
    infer_instance
  have hgen (i : ι) : Function.Surjective
      (eval₂Hom ((U i).ι.appTop.hom.comp k)
        (fun v => coefficient (e i) (restrictSection (U i).ι (S v)))) := by
    have heq : (fun v => coefficient (e i) (restrictSection (U i).ι (S v))) ∘
        (fun j : Fin (m i) => Sum.inr (⟨i, j⟩ : (i : ι) × Fin (m i))) = b i := by
      funext j
      exact coefficient_ratio (e i) (S (Sum.inl i)) (S (Sum.inr ⟨i, j⟩)) (b i j)
        (hnorm i) (ht i j)
    intro r
    obtain ⟨q, hq⟩ := hb i r
    refine ⟨rename (fun j : Fin (m i) => Sum.inr (⟨i, j⟩ : (i : ι) × Fin (m i))) q, ?_⟩
    rw [eval₂Hom_rename, heq]
    exact hq
  have hclosed := framedSectionsMorphism_closed k S U hc e Sum.inl hnorm hU
    (fun i => haff i) hgen
  rw [framedSectionsMorphism_eq_sectionsMorphism k S hS U hc e Sum.inl hnorm] at hclosed
  exact ⟨n, hn, σ, inferInstance, S, hS, hclosed⟩
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames
variable {K σ : Type 0} [CommRing K] {X : Scheme.{0}} {M N : X.Modules}
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
lemma coefficient_postcomp (f : M ≅ N) (φ : X.Opens)
    (e : M.restrict φ.ι ≅ O φ.toScheme) (s : O X ⟶ M) :
    coefficient ((Scheme.Modules.restrictFunctor φ.ι).mapIso f.symm ≪≫ e)
      (restrictSection φ.ι (s ≫ f.hom)) = coefficient e (restrictSection φ.ι s) := by
  change endValue
    (((Scheme.Modules.restrictUnitIso φ.ι).inv ≫
      (Scheme.Modules.restrictFunctor φ.ι).map (s ≫ f.hom)) ≫
      (Scheme.Modules.restrictFunctor φ.ι).map f.inv ≫ e.hom) = _
  erw [Functor.map_comp]
  erw [Category.assoc, Category.assoc,
    ((Scheme.Modules.restrictFunctor φ.ι).mapIso f).hom_inv_id_assoc]
  exact congrArg endValue (Category.assoc _ _ _).symm
theorem sectionsMorphism_transport (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (f : M ≅ N) (ht : (⨆ i, SectionOpens.isoOpen (s i ≫ f.hom)) = ⊤) :
    sectionsMorphism k (fun i => s i ≫ f.hom) ht = sectionsMorphism k s hs := by
  let U (i : σ) := SectionOpens.isoOpen (s i)
  let e (i : σ) := (Scheme.Modules.restrictFunctor (U i).ι).mapIso f.symm ≪≫ sectionFrame (s i)
  have he (i j : σ) : coefficient (e i) (restrictSection (U i).ι (s j ≫ f.hom)) =
      coefficient (sectionFrame (s i)) (restrictSection (U i).ι (s j)) :=
    coefficient_postcomp f (U i) (sectionFrame (s i)) (s j)
  have hn (i : σ) : coefficient (e i) (restrictSection (U i).ι (s i ≫ f.hom)) = 1 := by
    rw [he]
    exact sectionFrame_normalized (s i)
  rw [← framedSectionsMorphism_eq_sectionsMorphism k (fun i => s i ≫ f.hom) ht U hs e id hn]
  apply (X.openCoverOfIsOpenCover U hs).hom_ext
  intro i
  change σ at i
  change (U i).ι ≫ _ = (U i).ι ≫ _
  rw [framedSectionsMorphism_local, sectionsMorphism_local]
  congr 1
  funext j
  exact he i j
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 138: OAI.AlgebraicGeometry.Seshadri.Projective.AmpleEmbedding
section
noncomputable section
noncomputable section
open CategoryTheory
open CategoryTheory.Category CategoryTheory.Functor
universe v u v₁ v₂ u₁ u₂
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames MaximalSeshadri.Projective
variable {X : Scheme} {K : Type} [CommRing K]
theorem LineBundle.ample_projective_sections [IsIntegral X] [CompactSpace X]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (L : LineBundle X) (hL : LineBundle.IsAmple X L) :
    ∃ n : ℕ, 0 < n ∧ ∃ σ : Type, ∃ _ : Fintype σ,
      ∃ t : σ → GlobalSections X (modulePow X L.sheaf n),
      ∃ ht : (⨆ i, SectionOpens.isoOpen (t i)) = ⊤,
        IsClosedImmersion (sectionsMorphism
          (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) t ht) := by
  obtain ⟨d, hd, l, s, hc, ha, hn⟩ := L.ample_common_degree_cover hL
  obtain ⟨n, hn', σ, hσ, t, ht, he⟩ := (L.pow d).power_section_embedding p s hc ha hn
  let e := linePowerMul L d n
  let T : σ → GlobalSections X (modulePow X L.sheaf (d*n)) := fun i => t i ≫ e.hom
  have hT : (⨆ i, SectionOpens.isoOpen (T i)) = ⊤ := by
    calc
      (⨆ i, SectionOpens.isoOpen (T i)) = ⨆ i, SectionOpens.isoOpen (t i) :=
        iSup_congr fun i => SectionOpens.isoOpen_postcomp (t i) e
      _ = ⊤ := ht
  refine ⟨d*n, Nat.mul_pos hd hn', σ, hσ, T, hT, ?_⟩
  dsimp only [T]
  erw [sectionsMorphism_transport _ t ht e hT]
  exact he
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
lemma constantsInDegreeZero_bijective (N : ℕ) :
    Function.Bijective (constantsInDegreeZero N) := by
  constructor
  · intro a b h
    have h' : MvPolynomial.C a = (MvPolynomial.C b : MvPolynomial (Fin (N + 1)) ℂ) :=
      congrArg Subtype.val h
    exact MvPolynomial.C_injective _ _ h'
  · intro p
    have h : p.val.totalDegree = 0 :=
      (MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr p.property
    refine ⟨p.val.coeff 0, ?_⟩
    apply Subtype.ext
    exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h).symm
public def constantsInDegreeZeroIso (N : ℕ) :
    CommRingCat.of ℂ ≅ CommRingCat.of (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ 0) :=
  (RingEquiv.ofBijective (constantsInDegreeZero N) (constantsInDegreeZero_bijective N)).toCommRingCatIso
public instance constantsInDegreeZero_isIso (N : ℕ) :
    IsIso (CommRingCat.ofHom (constantsInDegreeZero N)) :=
  (constantsInDegreeZeroIso N).isIso_hom
public instance projectiveSpaceToSpec_proper (N : ℕ) : IsProper (projectiveSpaceToSpec N) := by
  let A := MvPolynomial (Fin (N + 1)) ℂ
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
  let : Algebra ℂ (𝒜 0) := SetLike.GradeZero.instAlgebra 𝒜
  let : IsScalarTower ℂ (𝒜 0) A := ⟨fun a b c => by
    change (a • (b : A)) * c = a • ((b : A) * c)
    exact smul_mul_assoc a (b : A) c⟩
  let : Algebra.FiniteType (𝒜 0) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ (𝒜 0) A
  have hp : IsProper (Proj.toSpecZero 𝒜) :=
    Proj.instIsProperToSpecZeroOfFiniteTypeSubtypeMemOfNatNat 𝒜
  have : IsIso (Spec.map (CommRingCat.ofHom (constantsInDegreeZero N))) := by infer_instance
  unfold projectiveSpaceToSpec
  exact IsProper.stableUnderComposition.comp_mem _ _ hp inferInstance
public instance Surface.proper (S : Surface) : IsProper S.structureMap := by
  rw [← S.overComplex]
  infer_instance
public instance Surface.compact (S : Surface) : CompactSpace S.scheme :=
  QuasiCompact.compactSpace_of_compactSpace S.structureMap
public instance Surface.locallyNoetherian (S : Surface) : IsLocallyNoetherian S.scheme :=
  LocallyOfFiniteType.isLocallyNoetherian S.structureMap
public instance Surface.noetherian (S : Surface) : IsNoetherian S.scheme where
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
open MaximalSeshadri.Projective
theorem Surface.ample_embedding (S : Surface) (L : LineBundle S.scheme)
    (hL : LineBundle.IsAmple S.scheme L) :
    ∃ n : ℕ, 0 < n ∧ ∃ σ : Type, ∃ _ : Fintype σ,
      ∃ t : σ → GlobalSections S.scheme (modulePow S.scheme L.sheaf n),
      ∃ ht : (⨆ i, SectionOpens.isoOpen (t i)) = ⊤,
        IsClosedImmersion (sectionsMorphism
          (S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) t ht) :=
  L.ample_projective_sections S.structureMap hL
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
open HomogeneousLocalization MaximalSeshadri.Frames
open scoped AlgebraicGeometry
variable {K R σ : Type 0} [CommRing K] [CommRing R]
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
lemma normalized_eval₂_of_evalAway (k : K →+* R) (a : σ → R) (i : σ) (hi : a i = 1)
    (h : Function.Surjective (evalAway (𝒜 := homogeneousSubmodule σ K)
      (eval₂Hom k a) (MvPolynomial.X i)
        (by simpa only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : R))))) :
    Function.Surjective (eval₂Hom k a) := by
  intro r
  obtain ⟨x, hx⟩ := h r
  obtain ⟨n, q, hq, rfl⟩ := Away.mk_surjective (homogeneousSubmodule σ K)
    (isHomogeneous_X K i) x
  refine ⟨q, ?_⟩
  have he := evalAway_mk_clear (eval₂Hom k a) (isHomogeneous_X K i)
    (by simpa only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : R))) n q hq
  simpa only [hx, eval₂Hom_X', hi, one_pow, mul_one] using he.symm
lemma affine_evaluation_surjective {Y : Scheme.{0}} (f : R →+* Γ(Y, ⊤))
    [IsClosedImmersion (Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f))] :
    Function.Surjective f := by
  let g := Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f)
  have hg := (IsClosedImmersion.isAffine_surjective_of_isAffine g).2
  have hEq : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop = CommRingCat.ofHom f := by
    simp only [g, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
      ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  have hh := hg.comp (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv).surjective
  change Function.Surjective ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom at hh
  simpa only [hEq, CommRingCat.hom_ofHom] using hh
theorem sectionsMorphism_chart_generators {X : Scheme.{0}} {M : X.Modules}
    (k : K →+* Γ(X, ⊤)) (s : σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism k s hs)] (i : σ) :
    IsAffine (SectionOpens.isoOpen (s i)).toScheme ∧ Function.Surjective
      (eval₂Hom ((SectionOpens.isoOpen (s i)).ι.appTop.hom.comp k)
        (fun j => coefficient (sectionFrame (s i))
          (restrictSection (SectionOpens.isoOpen (s i)).ι (s j)))) := by
  let V := projectiveCoordinateCover (K := K) (σ := σ)
  let U := SectionOpens.isoOpen (s i)
  let k' := U.ι.appTop.hom.comp k
  let a : σ → Γ(U.toScheme, ⊤) := fun j => coefficient (sectionFrame (s i)) (restrictSection U.ι (s j))
  have hi : a i = 1 := sectionFrame_normalized (s i)
  let f := evalAway (𝒜 := homogeneousSubmodule σ K) (eval₂Hom k' a) (MvPolynomial.X i)
    (by simpa only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : Γ(U.toScheme, ⊤))))
  let g := U.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f)
  have H : IsPullback g U.ι (V.f i) (sectionsMorphism k s hs) := by
    refine @IsOpenImmersion.isPullback _ _ _ _ g U.ι (V.f i)
      (sectionsMorphism k s hs) inferInstance (V.map_prop i) ?_ ?_
    · exact (sectionsMorphism_local k s hs i).trans (Category.assoc _ _ _).symm
    · change _ ⁻¹ᵁ (Proj.awayι (homogeneousSubmodule σ K) (MvPolynomial.X i) _ _).opensRange = _
      erw [Proj.opensRange_awayι, sectionsMorphism_preimage, Scheme.Opens.opensRange_ι]
  have hg : IsClosedImmersion g := MorphismProperty.of_isPullback H.flip inferInstance
  refine ⟨(IsClosedImmersion.isAffine_surjective_of_isAffine g).1, ?_⟩
  exact normalized_eval₂_of_evalAway k' a i hi
    (@affine_evaluation_surjective _ _ U.toScheme f hg)
end
end MaximalSeshadri.Projective
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open MaximalSeshadri.Frames
open scoped AlgebraicGeometry
variable {K σ τ : Type 0} [CommRing K] {X : Scheme.{0}} {M : X.Modules}
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
lemma eval₂_surjective_reindex {R : Type 0} [CommRing R] (k : K →+* R)
    (a : σ → R) (e : τ ≃ σ) (h : Function.Surjective (eval₂Hom k a)) :
    Function.Surjective (eval₂Hom k (a ∘ e)) := by
  intro r
  obtain ⟨p, hp⟩ := h r
  refine ⟨rename e.symm p, ?_⟩
  change eval₂ k (a ∘ e) (rename e.symm p) = r
  rw [MvPolynomial.eval₂_rename]
  change eval₂ k a p = r at hp
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using hp
theorem sectionsMorphism_reindex_closed (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism k s hs)] (e : τ ≃ σ)
    (ht : (⨆ i, SectionOpens.isoOpen (s (e i))) = ⊤) :
    IsClosedImmersion (sectionsMorphism k (s ∘ e) ht) := by
  apply sectionsMorphism_isClosedImmersion
  · intro i
    exact (sectionsMorphism_chart_generators k s hs (e i)).1
  · intro i
    let U := SectionOpens.isoOpen (s (e i))
    let k' : K →+* Γ(U.toScheme, ⊤) := U.ι.appTop.hom.comp k
    let a : σ → Γ(U.toScheme, ⊤) := fun j =>
      coefficient (sectionFrame (s (e i))) (restrictSection U.ι (s j))
    have h : Function.Surjective (eval₂Hom k' a) :=
      (sectionsMorphism_chart_generators k s hs (e i)).2
    change Function.Surjective (eval₂Hom k' (a ∘ e))
    exact eval₂_surjective_reindex k' a e h
end
end MaximalSeshadri.Projective
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
open MaximalSeshadri.Frames MaximalSeshadri.Projective
theorem Surface.ample_embedding_fin (S : Surface) (L : LineBundle S.scheme)
    (hL : LineBundle.IsAmple S.scheme L) :
    ∃ n : ℕ, 0 < n ∧ ∃ N : ℕ,
      ∃ t : Fin (N+1) → GlobalSections S.scheme (modulePow S.scheme L.sheaf n),
      ∃ ht : (⨆ i, SectionOpens.isoOpen (t i)) = ⊤,
        IsClosedImmersion (sectionsMorphism
          (S.structureMap.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) t ht) := by
  classical
  obtain ⟨n, hn, σ, hσ, s, hs, hc⟩ := S.ample_embedding L hL
  have hne : Nonempty σ := by
    obtain ⟨x⟩ := (inferInstance : Nonempty S.scheme)
    have hx : x ∈ ⨆ i, SectionOpens.isoOpen (s i) := by rw [hs]; trivial
    obtain ⟨i, _⟩ := (Opens.mem_iSup).mp hx
    exact ⟨i⟩
  have hpos : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr hne
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hpos)
  let e : Fin (N+1) ≃ σ := ((Fintype.equivFin σ).trans (finCongr hN)).symm
  have ht : (⨆ i, SectionOpens.isoOpen (s (e i))) = ⊤ := by
    exact (e.iSup_comp (g := fun j => SectionOpens.isoOpen (s j))).trans hs
  refine ⟨n, hn, N, s ∘ e, ht, ?_⟩
  exact sectionsMorphism_reindex_closed _ s hs e ht
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 139: OAI.AlgebraicGeometry.Seshadri.Projective.PullbackProjective
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames
variable {X Y : Scheme.{0}}
lemma exists_frame_natIso_all (F G : X.Modules ⥤ Y.Modules) (v : F ≅ G)
    (uF : F.obj (O X) ≅ O Y) (uG : G.obj (O X) ≅ O Y)
    {M : X.Modules} (e : G.obj M ≅ O Y) :
    ∃ eF : F.obj M ≅ O Y, ∀ s : O X ⟶ M,
      coefficient eF (uF.inv ≫ F.map s) = coefficient e (uG.inv ≫ G.map s) := by
  let b : O Y ≅ O Y := uF.symm ≪≫ v.app (O X) ≪≫ uG
  refine ⟨v.app M ≪≫ e ≪≫ b.symm, ?_⟩
  intro s
  have h : (uF.inv ≫ F.map s) ≫ (v.app M).hom =
      b.hom ≫ (uG.inv ≫ G.map s) := by
    simp only [b, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    simp only [Iso.hom_inv_id_assoc]
    exact congrArg (fun q => uF.inv ≫ q) (v.hom.naturality s)
  change endValue (((uF.inv ≫ F.map s) ≫ (v.app M).hom) ≫ e.hom ≫ b.inv) = _
  rw [h]
  change endValue (b.hom ≫ (uG.inv ≫ G.map s ≫ e.hom) ≫ b.inv) = _
  exact endValue_conjugation b _
theorem exists_restricted_pullback_frame_all (f : Y ⟶ X) (U : X.Opens)
    {M : X.Modules} (e : M.restrict U.ι ≅ O U.toScheme) :
    ∃ eF : ((Scheme.Modules.pullback f).obj M).restrict (f ⁻¹ᵁ U).ι ≅
        O (f ⁻¹ᵁ U).toScheme, ∀ s : O X ⟶ M,
      coefficient eF (restrictSection (f ⁻¹ᵁ U).ι (pullbackSection f s)) =
        (f ∣_ U).appTop (coefficient e (restrictSection U.ι s)) := by
  let F := Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι
  let G := Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.pullback (f ∣_ U)
  let uF : F.obj (O X) ≅ O (f ⁻¹ᵁ U).toScheme :=
    (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).mapIso (pullbackUnitIso f) ≪≫
      Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ U).ι
  let uG : G.obj (O X) ≅ O (f ⁻¹ᵁ U).toScheme :=
    (Scheme.Modules.pullback (f ∣_ U)).mapIso (Scheme.Modules.restrictUnitIso U.ι) ≪≫
      pullbackUnitIso (f ∣_ U)
  obtain ⟨eF,he⟩ := exists_frame_natIso_all F G (pullbackRestrictNatIso f U) uF uG
    (pullbackFrame (f ∣_ U) e)
  refine ⟨eF, ?_⟩
  intro s
  have he' : coefficient eF (restrictSection (f ⁻¹ᵁ U).ι (pullbackSection f s)) =
      coefficient (pullbackFrame (f ∣_ U) e)
        (pullbackSection (f ∣_ U) (restrictSection U.ι s)) := by
    have restrict_pullback : restrictSection (f ⁻¹ᵁ U).ι (pullbackSection f s) =
        uF.inv ≫ F.map s := by
      exact (congrArg (fun sectionMap =>
        (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ U).ι).inv ≫ sectionMap)
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map_comp
          (pullbackUnitIso f).inv ((Scheme.Modules.pullback f).map s))).trans
        (Category.assoc _ _ _).symm
    have pullback_restrict : pullbackSection (f ∣_ U) (restrictSection U.ι s) =
        uG.inv ≫ G.map s := by
      exact (congrArg (fun sectionMap => (pullbackUnitIso (f ∣_ U)).inv ≫ sectionMap)
        ((Scheme.Modules.pullback (f ∣_ U)).map_comp
          (Scheme.Modules.restrictUnitIso U.ι).inv
          ((Scheme.Modules.restrictFunctor U.ι).map s))).trans
        (Category.assoc _ _ _).symm
    exact (congrArg (coefficient eF) restrict_pullback).trans
      ((he s).trans (congrArg (coefficient (pullbackFrame (f ∣_ U) e))
        pullback_restrict).symm)
  rw [he', coefficient_pullback]
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Geometry
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [CommRing K] {X Y : Scheme.{0}}
lemma pullback_isoOpen_le {M : X.Modules} (s : O X ⟶ M) (f : Y ⟶ X) :
    f ⁻¹ᵁ SectionOpens.isoOpen s ≤ SectionOpens.isoOpen (pullbackSection f s) := by
  let U := SectionOpens.isoOpen s
  obtain ⟨e,he⟩ := exists_restricted_pullback_frame_all f U (sectionFrame s)
  have hn : coefficient e (restrictSection (f ⁻¹ᵁ U).ι (pullbackSection f s)) = 1 := by
    rw [he,sectionFrame_normalized,map_one]
  have hp : (f ⁻¹ᵁ U).ι ⁻¹ᵁ SectionOpens.isoOpen (pullbackSection f s) = ⊤ := by
    rw [preimage_isoOpen (pullbackSection f s) (f ⁻¹ᵁ U).ι e, hn]
    exact (isUnit_iff_basicOpen_top _).mp isUnit_one
  intro x hx
  have h : (⟨x,hx⟩ : (f ⁻¹ᵁ U).toScheme) ∈
      (f ⁻¹ᵁ U).ι ⁻¹ᵁ SectionOpens.isoOpen (pullbackSection f s) := by rw [hp]; trivial
  exact h
lemma pullback_sections_cover {M : X.Modules} (s : σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (f : Y ⟶ X) :
    (⨆ i, SectionOpens.isoOpen (pullbackSection f (s i))) = ⊤ := by
  apply top_le_iff.mp
  rw [← Scheme.Hom.preimage_top f, ← hs, Scheme.Hom.preimage_iSup]
  exact iSup_mono fun i => pullback_isoOpen_le (s i) f
theorem sectionsMorphism_pullback {M : X.Modules} (k : K →+* Γ(X,⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (f : Y ⟶ X) :
    f ≫ sectionsMorphism k s hs =
      sectionsMorphism (f.appTop.hom.comp k) (fun i => pullbackSection f (s i))
        (pullback_sections_cover s hs f) := by
  let t (i : σ) := pullbackSection f (s i)
  let ht := pullback_sections_cover s hs f
  have hc : (⨆ i, f ⁻¹ᵁ SectionOpens.isoOpen (s i)) = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup,hs,Scheme.Hom.preimage_top]
  apply (Y.openCoverOfIsOpenCover (fun i => f ⁻¹ᵁ SectionOpens.isoOpen (s i)) hc).hom_ext
  intro i
  change σ at i
  let U := SectionOpens.isoOpen (s i)
  obtain ⟨e,he⟩ := exists_restricted_pullback_frame_all f U (sectionFrame (s i))
  have hi : coefficient e (restrictSection (f ⁻¹ᵁ U).ι (t i)) = 1 := by
    rw [he,sectionFrame_normalized,map_one]
  change (f ⁻¹ᵁ U).ι ≫ (f ≫ sectionsMorphism k s hs) =
    (f ⁻¹ᵁ U).ι ≫ sectionsMorphism (f.appTop.hom.comp k) t ht
  rw [← Category.assoc, ← morphismRestrict_ι f U, Category.assoc,
    sectionsMorphism_local, coordinatesMap_natural,
    sectionsMorphism_frame _ t ht (f ⁻¹ᵁ U).ι e i hi]
  congr 1
  · rw [← RingHom.comp_assoc, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
      morphismRestrict_ι f U, Scheme.Hom.comp_appTop]
    rfl
  · exact (funext fun j => he (s j)).symm
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 140: OAI.AlgebraicGeometry.Seshadri.Intersection.SurfaceCurveDegree
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
open MaximalSeshadri.AnalyticCoordinates MaximalSeshadri.AlgebraicJets
open MaximalSeshadri.LocalComparison MaximalSeshadri.NodalLocal
open scoped Topology
public instance IntegralCurve.proper (S : Surface) (C : IntegralCurve S) :
    IsProper (C.embedding ≫ S.structureMap) := by infer_instance
public instance IntegralCurve.noetherian (S : Surface) (C : IntegralCurve S) :
    IsNoetherian C.scheme := by
  let : IsLocallyNoetherian C.scheme :=
    LocallyOfFiniteType.isLocallyNoetherian C.embedding
  let : CompactSpace C.scheme :=
    QuasiCompact.compactSpace_of_compactSpace C.embedding
  exact {}
theorem IntegralCurve.exists_projective_sections (S : Surface) (C : IntegralCurve S)
    (A : LineBundle S.scheme) (hA : LineBundle.IsAmple S.scheme A) :
    ∃ σ : Type, ∃ _ : Fintype σ, ∃ M : C.scheme.Modules,
      ∃ a : σ → (O C.scheme ⟶ M),
      ∃ ha : (⨆ i, SectionOpens.isoOpen (a i)) = ⊤,
        IsClosedImmersion (sectionsMorphism (baseScalars (C.embedding ≫ S.structureMap)) a ha) := by
  obtain ⟨n,hn,σ,hσ,s,hs,hclosed⟩ := S.ample_embedding A hA
  let := hσ
  let : IsClosedImmersion (sectionsMorphism (baseScalars S.structureMap) s hs) := hclosed
  let a (i : σ) := pullbackSection C.embedding (s i)
  let ha := pullback_sections_cover s hs C.embedding
  refine ⟨σ,hσ,_,a,ha,?_⟩
  have h : C.embedding ≫ sectionsMorphism (baseScalars S.structureMap) s hs =
      sectionsMorphism (baseScalars (C.embedding ≫ S.structureMap)) a ha := by
    rw [baseScalars_comp_actual]
    exact sectionsMorphism_pullback _ s hs C.embedding
  rw [← h]
  infer_instance
theorem IntegralCurve.cohomology_finite (S : Surface) (C : IntegralCurve S)
    (A : LineBundle S.scheme) (hA : LineBundle.IsAmple S.scheme A)
    (L : LineBundle C.scheme) (n : ℕ) :
    letI := Module.compHom (cohomology L.sheaf n)
      (baseScalars (C.embedding ≫ S.structureMap))
    Module.Finite ℂ (cohomology L.sheaf n) := by
  obtain ⟨σ,hσ,M,a,ha,hc⟩ := C.exists_projective_sections S A hA
  let := hσ
  let := hc
  let : IsClosedImmersion (sectionsMorphism
    ((C.embedding ≫ S.structureMap).appTop.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) a ha) := hc
  exact projective_curve_cohomology_finite (C.embedding ≫ S.structureMap)
    C.dimension a ha L n
theorem IntegralCurve.nodal_branch_sum_le_degree (S : Surface) (C : IntegralCurve S)
    (A : LineBundle S.scheme) (hA : LineBundle.IsAmple S.scheme A)
    (L : LineBundle S.scheme) (s : O S.scheme ⟶ L.sheaf)
    (U : S.scheme.affineOpens) [Nonempty (C.embedding ⁻¹ᵁ U.1).toScheme]
    [IsDomain Γ(U.1.toScheme,⊤)]
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (hR : ringKrullDim Γ(U.1.toScheme,⊤) ≤ 2)
    (q : letI : Algebra ℂ Γ(U.1.toScheme,⊤) :=
        (baseScalars (U.1.ι ≫ S.structureMap)).toAlgebra
      (ℂ × ℂ) → (Γ(U.1.toScheme,⊤) →ₐ[ℂ] ℂ))
    (hq : ∀ t, AnalyticAt ℂ (fun z => q z t) 0)
    (hjets : letI : Algebra ℂ Γ(U.1.toScheme,⊤) :=
        (baseScalars (U.1.ι ≫ S.structureMap)).toAlgebra
      ∀ n : ℕ,
      RingHom.ker ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom) =
          (RingHom.ker (q 0))^n ∧
      Function.Surjective ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom))
    (g : Γ(U.1.toScheme,⊤)) (hg0 : g ≠ 0) [hgp : (Ideal.span {g}).IsPrime]
    (hker : RingHom.ker (C.embedding ∣_ U.1).appTop.hom = Ideal.span {g})
    (u : (ℂ × ℂ) → ℂ) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (hg : ∀ᶠ z in 𝓝 0, q z g = u z*z.1*z.2)
    (hf : coefficient e (restrictSection U.1.ι s) ∉ Ideal.span {g}) :
    letI : Algebra ℂ Γ(U.1.toScheme,⊤) :=
      (baseScalars (U.1.ι ≫ S.structureMap)).toAlgebra
    let f := coefficient e (restrictSection U.1.ι s)
    (((restrictX ℂ (bivariateTaylor q hq f)).order.toNat +
      (restrictZ ℂ (bivariateTaylor q hq f)).order.toNat : ℕ) : ℤ) ≤
      curveDegree S L C := by
  obtain ⟨σ,hσ,M,a,ha,hc⟩ := C.exists_projective_sections S A hA
  let := hσ
  let := hc
  exact actual_pullback_nodal_degree_bound S.structureMap C.embedding C.dimension
    a ha L s U e hR q hq hjets g hg0 hker u hu hu0 hg hf
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 141: OAI.AlgebraicGeometry.Seshadri.Intersection.OpenChartDegree
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.ProjectiveBertini MaximalSeshadri.Projective MaximalSeshadri.Frames
open MaximalSeshadri.AnalyticCoordinates MaximalSeshadri.AlgebraicJets
open MaximalSeshadri.LocalComparison MaximalSeshadri.NodalLocal
open scoped Topology
variable {X Y : Scheme.{0}}
lemma topIso_baseScalars (p : X ⟶ Spec (CommRingCat.of ℂ)) (U : X.Opens) :
    U.topIso.hom.hom.comp (baseScalars (U.ι ≫ p)) = openScalars p U := by
  ext c
  rw [baseScalars_comp_actual]
  change (U.ι.appTop ≫ U.topIso.hom) (baseScalars p c) = _
  simp only [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
  have H := openScalars_restrict p (show U ≤ ⊤ from le_top)
  have hb : openScalars p ⊤ = baseScalars p := by
    unfold openScalars baseScalars
    change ((p.appTop ≫ X.presheaf.map (𝟙 (Opposite.op (⊤ : X.Opens))))).hom.comp _ = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [hb] at H
  exact (congrArg (fun restriction : Γ(X,⊤) ⟶ Γ(X,U) => restriction (baseScalars p c))
    (X.presheaf.map_comp (homOfLE (show U.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op
      (eqToHom U.ι_image_top.symm).op)).symm.trans
    (congrArg (fun scalars : ℂ →+* Γ(X,U) => scalars c) H)
public def openTopAlgEquiv (p : X ⟶ Spec (CommRingCat.of ℂ)) (U : X.Opens) :
    letI : Algebra ℂ Γ(X,U) := (openScalars p U).toAlgebra
    letI : Algebra ℂ Γ(U.toScheme,⊤) := (baseScalars (U.ι ≫ p)).toAlgebra
    Γ(X,U) ≃ₐ[ℂ] Γ(U.toScheme,⊤) := by
  letI : Algebra ℂ Γ(X,U) := (openScalars p U).toAlgebra
  letI : Algebra ℂ Γ(U.toScheme,⊤) := (baseScalars (U.ι ≫ p)).toAlgebra
  refine { U.topIso.symm.commRingCatIsoToRingEquiv with commutes' := ?_ }
  intro c
  apply (ConcreteCategory.bijective_of_isIso U.topIso.hom).injective
  change U.topIso.hom (U.topIso.inv (openScalars p U c)) =
    U.topIso.hom (baseScalars (U.ι ≫ p) c)
  rw [← CommRingCat.comp_apply, U.topIso.inv_hom_id]
  exact (congrArg (fun z : ℂ →+* Γ(X,U) => z c) (topIso_baseScalars p U)).symm
lemma chart_topIso_naturality (j : Y ⟶ X) (U : X.Opens) :
    U.topIso.hom ≫ j.app U ≫ (j ⁻¹ᵁ U).topIso.inv = (j ∣_ U).appTop := by
  have H := (arrowResLEAppIso j U (j ⁻¹ᵁ U) le_rfl).hom.w
  change U.topIso.hom ≫ j.appLE U (j ⁻¹ᵁ U) le_rfl =
    (j.resLE U (j ⁻¹ᵁ U) le_rfl).appTop ≫ (j ⁻¹ᵁ U).topIso.hom at H
  rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] at H
  apply (cancel_mono (j ⁻¹ᵁ U).topIso.hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using H
public def structuralOpenChartMap (p : X ⟶ Spec (CommRingCat.of ℂ)) (j : Y ⟶ X) (U : X.Opens) :
    letI : Algebra ℂ Γ(X,U) := (openScalars p U).toAlgebra
    letI : Algebra ℂ Γ((j ⁻¹ᵁ U).toScheme,⊤) :=
      (baseScalars ((j ⁻¹ᵁ U).ι ≫ (j ≫ p))).toAlgebra
    Γ(X,U) →ₐ[ℂ] Γ((j ⁻¹ᵁ U).toScheme,⊤) := by
  letI : Algebra ℂ Γ(X,U) := (openScalars p U).toAlgebra
  letI : Algebra ℂ Γ((j ⁻¹ᵁ U).toScheme,⊤) :=
    (baseScalars ((j ⁻¹ᵁ U).ι ≫ (j ≫ p))).toAlgebra
  letI : Algebra ℂ Γ(U.toScheme,⊤) := (baseScalars (U.ι ≫ p)).toAlgebra
  exact (structuralChartMap p j U).comp (openTopAlgEquiv p U).toAlgHom
lemma structuralOpenChartMap_apply (p : X ⟶ Spec (CommRingCat.of ℂ))
    (j : Y ⟶ X) (U : X.Opens) (f : Γ(X,U)) :
    letI : Algebra ℂ Γ(X,U) := (openScalars p U).toAlgebra
    letI : Algebra ℂ Γ((j ⁻¹ᵁ U).toScheme,⊤) :=
      (baseScalars ((j ⁻¹ᵁ U).ι ≫ (j ≫ p))).toAlgebra
    structuralOpenChartMap p j U f = (j ⁻¹ᵁ U).topIso.inv (j.app U f) := by
  change (j ∣_ U).appTop (U.topIso.inv f) = _
  rw [← chart_topIso_naturality]
  simp only [CommRingCat.comp_apply]
  rw [U.topIso.inv_hom_id_apply]
lemma structuralOpenChartMap_ker (p : X ⟶ Spec (CommRingCat.of ℂ))
    (I : X.IdealSheafData) (U : X.affineOpens) :
    letI : Algebra ℂ Γ(X,U.1) := (openScalars p U.1).toAlgebra
    letI : Algebra ℂ Γ((I.subschemeι ⁻¹ᵁ U.1).toScheme,⊤) :=
      (baseScalars ((I.subschemeι ⁻¹ᵁ U.1).ι ≫ (I.subschemeι ≫ p))).toAlgebra
    RingHom.ker (structuralOpenChartMap p I.subschemeι U.1).toRingHom = I.ideal U := by
  ext t
  change structuralOpenChartMap p I.subschemeι U.1 t = 0 ↔ t ∈ I.ideal U
  rw [structuralOpenChartMap_apply, ← I.ker_subschemeι_app U]
  change (I.subschemeι ⁻¹ᵁ U.1).topIso.inv (I.subschemeι.app U.1 t) = 0 ↔
    I.subschemeι.app U.1 t = 0
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
    (I.subschemeι ⁻¹ᵁ U.1).topIso.inv).injective
lemma structuralOpenChartMap_surjective (p : X ⟶ Spec (CommRingCat.of ℂ))
    (j : Y ⟶ X) [IsClosedImmersion j] (U : X.affineOpens) :
    letI : Algebra ℂ Γ(X,U.1) := (openScalars p U.1).toAlgebra
    letI : Algebra ℂ Γ((j ⁻¹ᵁ U.1).toScheme,⊤) :=
      (baseScalars ((j ⁻¹ᵁ U.1).ι ≫ (j ≫ p))).toAlgebra
    Function.Surjective (structuralOpenChartMap p j U.1) := by
  let : Algebra ℂ Γ(X,U.1) := (openScalars p U.1).toAlgebra
  let : Algebra ℂ Γ((j ⁻¹ᵁ U.1).toScheme,⊤) :=
    (baseScalars ((j ⁻¹ᵁ U.1).ι ≫ (j ≫ p))).toAlgebra
  let : Algebra ℂ Γ(U.1.toScheme,⊤) := (baseScalars (U.1.ι ≫ p)).toAlgebra
  exact (structuralChartMap_surjective p j U).comp (openTopAlgEquiv p U.1).surjective
theorem IntegralCurve.nodal_branch_sum_le_degree_on_open (S : Surface)
    (C : IntegralCurve S) (A : LineBundle S.scheme)
    (hA : LineBundle.IsAmple S.scheme A)
    (L : LineBundle S.scheme) (s : O S.scheme ⟶ L.sheaf)
    (U : S.scheme.affineOpens) [Nonempty (C.embedding ⁻¹ᵁ U.1).toScheme]
    [IsDomain Γ(S.scheme,U.1)]
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (hR : ringKrullDim Γ(S.scheme,U.1) ≤ 2)
    (q : letI : Algebra ℂ Γ(S.scheme,U.1) := (openScalars S.structureMap U.1).toAlgebra
      (ℂ × ℂ) → (Γ(S.scheme,U.1) →ₐ[ℂ] ℂ))
    (hq : ∀ t, AnalyticAt ℂ (fun z => q z t) 0)
    (hjets : letI : Algebra ℂ Γ(S.scheme,U.1) := (openScalars S.structureMap U.1).toAlgebra
      ∀ n : ℕ,
      RingHom.ker ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom) =
          (RingHom.ker (q 0))^n ∧
      Function.Surjective ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin 2) ℂ)^n)).comp (analyticTaylor q hq).toRingHom))
    (g : Γ(S.scheme,U.1)) (hg0 : g ≠ 0) [hgp : (Ideal.span {g}).IsPrime]
    (hker : RingHom.ker (C.embedding.app U.1).hom = Ideal.span {g})
    (u : (ℂ × ℂ) → ℂ) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (hg : ∀ᶠ z in 𝓝 0, q z g = u z*z.1*z.2)
    (hf : U.1.topIso.hom (coefficient e (restrictSection U.1.ι s)) ∉ Ideal.span {g}) :
    letI : Algebra ℂ Γ(S.scheme,U.1) := (openScalars S.structureMap U.1).toAlgebra
    let f := U.1.topIso.hom (coefficient e (restrictSection U.1.ι s))
    (((restrictX ℂ (bivariateTaylor q hq f)).order.toNat +
      (restrictZ ℂ (bivariateTaylor q hq f)).order.toNat : ℕ) : ℤ) ≤
      curveDegree S L C := by
  let : Algebra ℂ Γ(S.scheme,U.1) := (openScalars S.structureMap U.1).toAlgebra
  let : Algebra ℂ Γ((C.embedding ⁻¹ᵁ U.1).toScheme,⊤) :=
    (baseScalars ((C.embedding ⁻¹ᵁ U.1).ι ≫ (C.embedding ≫ S.structureMap))).toAlgebra
  let : IsAffine (C.embedding ⁻¹ᵁ U.1).toScheme := U.2.preimage C.embedding
  let : IsNoetherian (C.embedding ⁻¹ᵁ U.1).toScheme := {}
  let f := U.1.topIso.hom (coefficient e (restrictSection U.1.ι s))
  let π := structuralOpenChartMap S.structureMap C.embedding U.1
  have hπker : RingHom.ker π.toRingHom = Ideal.span {g} := by
    ext t
    change π t = 0 ↔ t ∈ Ideal.span {g}
    rw [← hker]
    change structuralOpenChartMap S.structureMap C.embedding U.1 t = 0 ↔
      C.embedding.app U.1 t = 0
    rw [structuralOpenChartMap_apply]
    exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
      (C.embedding ⁻¹ᵁ U.1).topIso.inv).injective
  obtain ⟨eF,he⟩ := exists_restricted_pullback_frame C.embedding U.1 e s
  have hcoeff : π f = coefficient eF
      (restrictSection (C.embedding ⁻¹ᵁ U.1).ι (pullbackSection C.embedding s)) := by
    rw [he]
    change (C.embedding ∣_ U.1).appTop
      (U.1.topIso.inv (U.1.topIso.hom (coefficient e (restrictSection U.1.ι s)))) = _
    rw [U.1.topIso.hom_inv_id_apply]
  have hs : pullbackSection C.embedding s ≠ 0 := by
    intro hz
    apply hf
    rw [← hπker]
    change π f = 0
    rw [hcoeff, hz, restrictSection_zero, coefficient_zero]
  obtain ⟨σ,hσ,M,a,ha,hclosed⟩ := C.exists_projective_sections S A hA
  let := hσ
  let := hclosed
  exact projective_nodal_degree_bound (C.embedding ≫ S.structureMap) C.dimension
    a ha (L.pullback C.embedding) (pullbackSection C.embedding s) hs
    (C.embedding ⁻¹ᵁ U.1).ι eF hR q hq hjets f g hg0 u hu hu0 hg hf
    π (structuralOpenChartMap_surjective S.structureMap C.embedding U) hπker hcoeff
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 142: OAI.AlgebraicGeometry.Seshadri.Geometry.GeometricDivision
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini
variable {X : Scheme.{0}}
lemma section_value_naturality {M : X.Modules} (s : O X ⟶ M)
    {U V : X.Opens} (h : V ≤ U) :
    M.presheaf.map (homOfLE h).op (s.app U (1 : Γ(X,U))) =
      s.app V (1 : Γ(X,V)) := by
  have ht := CategoryTheory.congr_fun (s.mapPresheaf.naturality (homOfLE h).op)
    (1 : Γ(X,U))
  change s.app V (X.presheaf.map (homOfLE h).op (1 : Γ(X,U))) =
    M.presheaf.map (homOfLE h).op (s.app U (1 : Γ(X,U))) at ht
  simpa only [map_one] using ht.symm
lemma section_eq_zero_of_top_value {M : X.Modules} (s : O X ⟶ M)
    (hs : s.app ⊤ (1 : Γ(X,⊤)) = 0) : s = 0 := by
  ext U a
  change Γ(X,U) at a
  change s.app U a = 0
  have h := s.app_smul (r := a) (x := (1 : Γ(X,U)))
  change s.app U (a*1 : Γ(X,U)) = a • s.app U (1 : Γ(X,U)) at h
  rw [mul_one] at h
  rw [h, ← section_value_naturality s (show U ≤ ⊤ from le_top), hs,map_zero,smul_zero]
lemma section_eq_zero_of_local_restrictions {M : X.Modules} (s : O X ⟶ M)
    (hs : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ restrictSection U.ι s = 0) : s = 0 := by
  apply section_eq_zero_of_top_value
  let F : (X : TopCat).Sheaf AddCommGrpCat := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  apply TopCat.Presheaf.section_ext F ⊤ (s.app ⊤ (1 : Γ(X,⊤))) 0
  intro x hx
  obtain ⟨U,hxU,hU⟩ := hs x
  have hv : s.app U (1 : Γ(X,U)) = 0 := by
    have ht := congrArg (fun q : O U.toScheme ⟶ M.restrict U.ι =>
      q.app ⊤ (1 : Γ(U.toScheme,⊤))) hU
    change s.app (U.ι ''ᵁ ⊤) ((U.ι.appIso ⊤).inv (1 : Γ(U.toScheme,⊤))) = 0 at ht
    rw [map_one] at ht
    have htop : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by
      rw [Scheme.Hom.image_top_eq_opensRange,Scheme.Opens.opensRange_ι]
    suffices h : ∀ V : X.Opens, V = U → s.app V (1 : Γ(X,V)) = 0 →
        s.app U (1 : Γ(X,U)) = 0 from h _ htop ht
    intro V he ht
    subst V
    exact ht
  change M.presheaf.germ ⊤ x hx (s.app ⊤ (1 : Γ(X,⊤))) =
    M.presheaf.germ ⊤ x hx 0
  rw [← TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE (show U ≤ ⊤ from le_top)) x hxU]
  rw [section_value_naturality s, hv, map_zero, map_zero]
theorem global_division_of_local_lifts {M N : X.Modules} (f : M ⟶ N) [Mono f]
    (s : O X ⟶ N)
    (hs : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      ∃ t : O U.toScheme ⟶ M.restrict U.ι,
        t ≫ (Scheme.Modules.restrictFunctor U.ι).map f = restrictSection U.ι s) :
    ∃! t : O X ⟶ M, t ≫ f = s := by
  have hz : s ≫ cokernel.π f = 0 := by
    apply section_eq_zero_of_local_restrictions
    intro x
    obtain ⟨U,hx,t,ht⟩ := hs x
    refine ⟨U,hx,?_⟩
    have hc : restrictSection U.ι (s ≫ cokernel.π f) =
        restrictSection U.ι s ≫ (Scheme.Modules.restrictFunctor U.ι).map (cokernel.π f) := by
      exact (congrArg (fun morphism :
          (Scheme.Modules.restrictFunctor U.ι).obj (O X) ⟶
            (Scheme.Modules.restrictFunctor U.ι).obj (cokernel f) =>
          (Scheme.Modules.restrictUnitIso U.ι).inv ≫ morphism)
        ((Scheme.Modules.restrictFunctor U.ι).map_comp s (cokernel.π f))).trans
          (Category.assoc _ _ _).symm
    rw [hc, ← ht, Category.assoc, ← Functor.map_comp,cokernel.condition,Functor.map_zero,comp_zero]
  refine ⟨Abelian.monoLift _ s hz,Abelian.monoLift_comp _ s hz,?_⟩
  intro t ht
  apply (cancel_mono f).mp
  rw [ht,Abelian.monoLift_comp]
lemma pullback_zero_coefficient_mem (p : X ⟶ Spec (CommRingCat.of ℂ))
    (I : X.IdealSheafData) (L : LineBundle X) (s : O X ⟶ L.sheaf)
    (hs : pullbackSection I.subschemeι s = 0) (U : X.affineOpens)
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    U.1.topIso.hom (coefficient e (restrictSection U.1.ι s)) ∈ I.ideal U := by
  let : Algebra ℂ Γ(X,U.1) := (openScalars p U.1).toAlgebra
  let : Algebra ℂ Γ((I.subschemeι ⁻¹ᵁ U.1).toScheme,⊤) :=
    (baseScalars ((I.subschemeι ⁻¹ᵁ U.1).ι ≫ (I.subschemeι ≫ p))).toAlgebra
  rw [← structuralOpenChartMap_ker p I U]
  change structuralOpenChartMap p I.subschemeι U.1
    (U.1.topIso.hom (coefficient e (restrictSection U.1.ι s))) = 0
  obtain ⟨eF,he⟩ := exists_restricted_pullback_frame I.subschemeι U.1 e s
  have hzero : coefficient eF
      (restrictSection (I.subschemeι ⁻¹ᵁ U.1).ι (pullbackSection I.subschemeι s)) = 0 := by
    rw [hs,restrictSection_zero,coefficient_zero]
  rw [he] at hzero
  change (I.subschemeι ∣_ U.1).appTop
    (U.1.topIso.inv (U.1.topIso.hom (coefficient e (restrictSection U.1.ι s)))) = 0
  rw [U.1.topIso.hom_inv_id_apply]
  exact hzero
lemma framed_local_division {M N : X.Modules} (e : M ≅ O X) (d : N ≅ O X)
    (f : M ⟶ N) (s : O X ⟶ N)
    (hs : coefficient d s ∈ Ideal.span {endValue (e.inv ≫ f ≫ d.hom)}) :
    ∃ t : O X ⟶ M, t ≫ f = s := by
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hs
  refine ⟨scalarEnd r ≫ e.inv,?_⟩
  apply (cancel_mono d.hom).mp
  apply endValue_injective
  rw [Category.assoc,Category.assoc,endValue_comp,endValue_scalarEnd]
  change r * endValue (e.inv ≫ f ≫ d.hom) = coefficient d s
  rw [mul_comm,← hr]
theorem geometric_global_division (p : X ⟶ Spec (CommRingCat.of ℂ))
    (M N : LineBundle X) (f : M.sheaf ⟶ N.sheaf) [Mono f]
    (I : X.IdealSheafData)
    (heq : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ e : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ d : N.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        I.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map f ≫ d.hom))})
    (s : O X ⟶ N.sheaf) (hs : pullbackSection I.subschemeι s = 0) :
    ∃! t : O X ⟶ M.sheaf, t ≫ f = s := by
  apply global_division_of_local_lifts
  intro x
  obtain ⟨U,hx,e,d,hI⟩ := heq x
  refine ⟨U.1,hx,?_⟩
  apply framed_local_division e d
  have hb := pullback_zero_coefficient_mem p I N s hs U d
  rw [hI,Ideal.mem_span_singleton] at hb
  obtain ⟨r,hr⟩ := hb
  rw [Ideal.mem_span_singleton]
  refine ⟨U.1.topIso.inv r,?_⟩
  have h := congrArg U.1.topIso.inv hr
  simpa only [map_mul,U.1.topIso.hom_inv_id_apply] using h
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 143: OAI.AlgebraicGeometry.Seshadri.Sheaves.CartierTensor
section
noncomputable section
section
namespace MaximalSeshadri.Tensor
noncomputable section
open TensorProduct
variable {R S A B P : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup P] [Module S P] [Module R P] [IsScalarTower R S P]
  [NoZeroSMulDivisors S P]
theorem tmul_injective_of_local_coefficient (f : A →ₗ[R] S) (g : B →ₗ[R] P)
    {a : A} (ha : f a ≠ 0) (hg : Function.Injective g) :
    Function.Injective (fun b : B => a ⊗ₜ[R] b) := by
  let bil : A →ₗ[R] (B →ₗ[R] P) := {
    toFun a := f a • g
    map_add' a b := by simp only [map_add, add_smul]
    map_smul' r a := by
      ext b
      simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]
      exact smul_assoc r (f a) (g b) }
  intro b c h
  have hh := congrArg (TensorProduct.lift bil) h
  change f a • g b = f a • g c at hh
  apply hg
  apply sub_eq_zero.mp
  apply (eq_zero_or_eq_zero_of_smul_eq_zero (c := f a) ?_).resolve_left ha
  rw [smul_sub, hh, sub_self]
end
end MaximalSeshadri.Tensor
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry TensorProduct
variable {X : Scheme} (L : LineBundle X)
public def frameCoefficient (T : X.Opens)
    (e : L.sheaf.restrict T.ι ≅ structureSheaf T.toScheme) (V : T.toScheme.Opens) :
    Γ(L.sheaf, T.ι ''ᵁ V) →ₗ[Γ(X, T.ι ''ᵁ V)] Γ(X, T.ι ''ᵁ V) where
  toFun m := (T.ι.appIso V).inv
    (e.hom.app V ((L.sheaf.restrictAppIso T.ι V).inv m))
  map_add' a b := by
    simp only [map_add]
    exact (T.ι.appIso V).inv.hom.map_add _ _
  map_smul' r a := by
    rw [Scheme.Modules.smul_restrictAppIso_inv_apply, e.hom.app_smul]
    let b : Γ(T.toScheme, V) := e.hom.app V ((L.sheaf.restrictAppIso T.ι V).inv a)
    have h : (T.ι.appIso V).inv.hom ((T.ι.appIso V).hom r * b) =
        r * (T.ι.appIso V).inv.hom b := by
      rw [(T.ι.appIso V).inv.hom.map_mul]
      change (T.ι.appIso V).inv ((T.ι.appIso V).hom r) * _ = _
      rw [Iso.hom_inv_id_apply]
    exact h
lemma frameCoefficient_injective (T : X.Opens)
    (e : L.sheaf.restrict T.ι ≅ structureSheaf T.toScheme) (V : T.toScheme.Opens) :
    Function.Injective (frameCoefficient L T e V) := by
  apply Function.Injective.comp
    (ConcreteCategory.bijective_of_isIso (T.ι.appIso V).inv).injective
  apply Function.Injective.comp
    (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.toPresheaf T.toScheme).mapIso e).app (Opposite.op V)).hom).injective
  exact (ConcreteCategory.bijective_of_isIso (L.sheaf.restrictAppIso T.ι V).inv).injective
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
open scoped AlgebraicGeometry TensorProduct
variable {X : Scheme} [IsIntegral X]
theorem LineBundle.tmul_injective (L M : LineBundle X) (U : X.Opens) [Nonempty U]
    {a : Γ(L.sheaf, U)} (ha : a ≠ 0) :
    Function.Injective (fun b : Γ(M.sheaf, U) => a ⊗ₜ[Γ(X, U)] b) := by
  obtain ⟨x, hx⟩ := ‹Nonempty U›
  obtain ⟨T, hxT, ⟨e⟩⟩ := L.locallyRankOne x
  let V : T.toScheme.Opens := T.ι ⁻¹ᵁ U
  let W : X.Opens := T.ι ''ᵁ V
  have : Nonempty W := ⟨⟨x, ⟨x, hxT⟩, hx, rfl⟩⟩
  let i : W ⟶ U := homOfLE (T.ι.image_preimage_le U)
  let h : Γ(X, U) →+* Γ(X, W) := (X.presheaf.map i.op).hom
  let : Algebra Γ(X, U) Γ(X, W) := h.toAlgebra
  let : Module Γ(X, U) Γ(M.sheaf, W) := Module.compHom _ h
  let : IsScalarTower Γ(X, U) Γ(X, W) Γ(M.sheaf, W) :=
    IsScalarTower.of_compHom _ _ _
  let := M.noZeroSMulDivisors W
  let f : Γ(L.sheaf, U) →ₗ[Γ(X, U)] Γ(X, W) := {
    toFun a := frameCoefficient L T e V (L.sheaf.presheaf.map i.op a)
    map_add' a b := by simp only [map_add]
    map_smul' r a := by
      rw [L.sheaf.map_smul, LinearMap.map_smul]
      rfl }
  let g : Γ(M.sheaf, U) →ₗ[Γ(X, U)] Γ(M.sheaf, W) := {
    toFun a := M.sheaf.presheaf.map i.op a
    map_add' a b := map_add _ _ _
    map_smul' r a := M.sheaf.map_smul i r a }
  have hf : f a ≠ 0 := by
    intro hf
    apply ha
    apply L.restriction_injective i
    apply frameCoefficient_injective L T e V
    change frameCoefficient L T e V (L.sheaf.presheaf.map i.op a) = 0 at hf
    simpa only [map_zero] using hf
  exact Tensor.tmul_injective_of_local_coefficient f g hf (M.restriction_injective i)
public def sectionMultiplyPresheaf (L M : LineBundle X) (s : GlobalSections X L.sheaf) :
    M.sheaf.val ⟶ PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
      L.sheaf.val M.sheaf.val := by
  letI : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  exact (λ_ M.sheaf.val).inv ≫ (s.val ⊗ₘ 𝟙 M.sheaf.val)
omit [IsIntegral X] in
lemma sectionMultiplyPresheaf_apply (L M : LineBundle X)
    (s : GlobalSections X L.sheaf) (U : X.Opens) (m : Γ(M.sheaf, U)) :
    (sectionMultiplyPresheaf L M s).app (Opposite.op U) m =
      s.app U (1 : Γ(X, U)) ⊗ₜ[Γ(X, U)] m := rfl
public def sectionMultiply (L M : LineBundle X) (s : GlobalSections X L.sheaf) :
    M.sheaf ⟶ moduleTensor X L.sheaf M.sheaf :=
  ((asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app
    M.sheaf).inv ≫
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (sectionMultiplyPresheaf L M s)
lemma sectionMultiplyPresheaf_mono (L M : LineBundle X)
    (s : GlobalSections X L.sheaf) (hs : s ≠ 0) :
    Mono (sectionMultiplyPresheaf L M s) := by
  apply PresheafOfModules.mono_of_injective
  intro U a b hab
  by_cases hU : Nonempty U.unop
  · let := hU
    have hn : s.app U.unop (1 : Γ(X, U.unop)) ≠ 0 := by
      intro hn
      apply hs
      apply L.section_restriction_injective U.unop
      exact hn
    apply L.tmul_injective M U.unop hn
    exact hab
  · have he : U.unop = ⊥ := by
      apply Opens.ext
      ext x
      exact ⟨fun hx => (hU ⟨⟨x, hx⟩⟩).elim, fun hx => hx.elim⟩
    have : Subsingleton Γ(X, U.unop) := by rw [he]; infer_instance
    let := Module.subsingleton Γ(X, U.unop) Γ(M.sheaf, U.unop)
    change Γ(M.sheaf, U.unop) at a b
    exact Subsingleton.elim a b
theorem sectionMultiply_mono (L M : LineBundle X)
    (s : GlobalSections X L.sheaf) (hs : s ≠ 0) :
    Mono (sectionMultiply L M s) := by
  have : Mono (sectionMultiplyPresheaf L M s) := sectionMultiplyPresheaf_mono L M s hs
  have hm : Mono ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (sectionMultiplyPresheaf L M s)) := by
    exact CategoryTheory.preserves_mono_of_preservesLimit _ _
  let e := (asIso (PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.obj)).counit).app M.sheaf
  have he : Mono e.inv := ⟨fun a b h => by
    have q := congrArg (fun k => k ≫ e.hom) h
    simpa only [Category.assoc, e.inv_hom_id, Category.comp_id] using q⟩
  exact mono_comp' he hm
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry
variable {X : Scheme} [IsIntegral X]
public def cartierQuotient (L M : LineBundle X) (s : GlobalSections X L.sheaf) : X.Modules :=
  cokernel (sectionMultiply L M s)
theorem cartierSequence_exact (L M : LineBundle X)
    (s : GlobalSections X L.sheaf) (hs : s ≠ 0) :
    (ShortComplex.mk (sectionMultiply L M s) (cokernel.π _)
      (cokernel.condition _)).ShortExact := by
  have : Mono (sectionMultiply L M s) := sectionMultiply_mono L M s hs
  exact { exact := ShortComplex.exact_cokernel _ }
theorem globalCartierDivision (L M : LineBundle X)
    (s : GlobalSections X L.sheaf) (hs : s ≠ 0)
    (q : GlobalSections X (moduleTensor X L.sheaf M.sheaf)) :
    (∃! t : GlobalSections X M.sheaf, t ≫ sectionMultiply L M s = q) ↔
      q ≫ cokernel.π (sectionMultiply L M s) = 0 := by
  have : Mono (sectionMultiply L M s) := sectionMultiply_mono L M s hs
  constructor
  · rintro ⟨t, rfl, _⟩
    simp only [Category.assoc, cokernel.condition, Limits.comp_zero]
  · intro hq
    refine ⟨Abelian.monoLift _ q hq, Abelian.monoLift_comp _ q hq, ?_⟩
    intro t ht
    apply (cancel_mono (sectionMultiply L M s)).mp
    rw [ht, Abelian.monoLift_comp]
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 144: OAI.AlgebraicGeometry.Seshadri.Sheaves.TensorDivision
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MonoidalCategory
open MaximalSeshadri.Frames MaximalSeshadri.Projective
variable {X : Scheme.{0}}
public def frameOnSmaller {M : X.Modules} {U : X.Opens} (e : M.restrict U.ι ≅ O U.toScheme)
    (V : X.Opens) (h : V ≤ U) : M.restrict V.ι ≅ O V.toScheme :=
  (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι h).symm).app M ≪≫
    (Scheme.Modules.restrictFunctorComp (X.homOfLE h) U.ι).app M ≪≫
      restrictFrame (X.homOfLE h) e
lemma common_affine_frames (L M : LineBundle X) (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧
      Nonempty (L.sheaf.restrict U.1.ι ≅ O U.1.toScheme) ∧
      Nonempty (M.sheaf.restrict U.1.ι ≅ O U.1.toScheme) := by
  obtain ⟨A,hA,⟨e⟩⟩ := L.locallyRankOne x
  obtain ⟨B,hB,⟨f⟩⟩ := M.locallyRankOne x
  obtain ⟨_,⟨U,hUa,rfl⟩,hx,hU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ A ⊓ B from ⟨hA,hB⟩)
      (A ⊓ B).isOpen
  exact ⟨⟨U,hUa⟩,hx,⟨frameOnSmaller e U (fun _ hy => (hU hy).1)⟩,
    ⟨frameOnSmaller f U (fun _ hy => (hU hy).2)⟩⟩
public def LineBundle.tensor (L M : LineBundle X) : LineBundle X where
  sheaf := moduleTensor X L.sheaf M.sheaf
  locallyRankOne x := by
    obtain ⟨U,hx,⟨e⟩,⟨f⟩⟩ := common_affine_frames L M x
    exact ⟨U.1,hx,⟨moduleTensorRestrict U.1 L.sheaf M.sheaf ≪≫
      moduleTensorIso e f ≪≫ moduleTensorUnit (O U.1.toScheme)⟩⟩
lemma sectionMultiply_eq (L M : LineBundle X) (s : O X ⟶ L.sheaf) :
    sectionMultiply L M s = (moduleTensorUnit M.sheaf).inv ≫
      moduleTensorMap s (𝟙 M.sheaf) := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  let sheafification : PresheafOfModules X.ringCatSheaf.obj ⥤ X.Modules :=
    PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let counit : sheafification.obj M.sheaf.val ≅ M.sheaf :=
    (asIso (PresheafOfModules.sheafificationAdjunction
      (𝟙 X.ringCatSheaf.obj)).counit).app M.sheaf
  change counit.inv ≫ sheafification.map
      ((λ_ M.sheaf.val).inv ≫ (s.val ⊗ₘ 𝟙 M.sheaf.val)) =
    (counit.inv ≫ sheafification.map (λ_ M.sheaf.val).inv) ≫
      sheafification.map (s.val ⊗ₘ 𝟙 M.sheaf.val)
  rw [sheafification.map_comp, Category.assoc]
public def tensorFrame (L M : LineBundle X) (U : X.Opens)
    (e : L.sheaf.restrict U.ι ≅ O U.toScheme)
    (f : M.sheaf.restrict U.ι ≅ O U.toScheme) :
    (L.tensor M).sheaf.restrict U.ι ≅ O U.toScheme :=
  moduleTensorRestrict U L.sheaf M.sheaf ≪≫ moduleTensorIso e f ≪≫
    moduleTensorUnit (O U.toScheme)
public def tensorUnitTwist (M : LineBundle X) (U : X.Opens)
    (f : M.sheaf.restrict U.ι ≅ O U.toScheme) : O U.toScheme ≅ O U.toScheme :=
  f.symm ≪≫ (Scheme.Modules.restrictFunctor U.ι).mapIso (moduleTensorUnit M.sheaf).symm ≪≫
    moduleTensorRestrict U (O X) M.sheaf ≪≫
      moduleTensorIso (Scheme.Modules.restrictUnitIso U.ι) f ≪≫ moduleTensorUnit (O U.toScheme)
lemma tensor_multiply_framed (L M : LineBundle X) (s : O X ⟶ L.sheaf) (U : X.Opens)
    (e : L.sheaf.restrict U.ι ≅ O U.toScheme)
    (f : M.sheaf.restrict U.ι ≅ O U.toScheme) :
    f.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map (sectionMultiply L M s) ≫
      (tensorFrame L M U e f).hom = (tensorUnitTwist M U f).hom ≫
        (restrictSection U.ι s ≫ e.hom) := by
  let F : X.Modules ⥤ U.toScheme.Modules := Scheme.Modules.restrictFunctor U.ι
  let c : O U.toScheme ⟶ O U.toScheme := restrictSection U.ι s ≫ e.hom
  let unitRestriction : F.obj (O X) ≅ O U.toScheme :=
    Scheme.Modules.restrictUnitIso U.ι
  let sourceUnit : moduleTensor X (O X) M.sheaf ≅ M.sheaf :=
    moduleTensorUnit M.sheaf
  let targetUnit : moduleTensor U.toScheme (O U.toScheme) (O U.toScheme) ≅
      O U.toScheme := moduleTensorUnit (O U.toScheme)
  let sourceRestriction : F.obj (moduleTensor X (O X) M.sheaf) ≅
      moduleTensor U.toScheme (F.obj (O X)) (F.obj M.sheaf) :=
    moduleTensorRestrict U (O X) M.sheaf
  let targetRestriction : F.obj (moduleTensor X L.sheaf M.sheaf) ≅
      moduleTensor U.toScheme (F.obj L.sheaf) (F.obj M.sheaf) :=
    moduleTensorRestrict U L.sheaf M.sheaf
  let tensorMap : moduleTensor X (O X) M.sheaf ⟶ moduleTensor X L.sheaf M.sheaf :=
    moduleTensorMap s (𝟙 M.sheaf)
  let multiplication : M.sheaf ⟶ moduleTensor X L.sheaf M.sheaf :=
    sectionMultiply L M s
  have multiplication_eq : multiplication = sourceUnit.inv ≫ tensorMap :=
    sectionMultiply_eq L M s
  have he : F.map s ≫ e.hom = unitRestriction.hom ≫ c := by
    change F.map s ≫ e.hom = unitRestriction.hom ≫
      (unitRestriction.inv ≫ F.map s) ≫ e.hom
    exact ((Category.assoc _ _ _).trans
      (unitRestriction.hom_inv_id_assoc (F.map s ≫ e.hom))).symm
  have ht : moduleTensorMap (F.map s ≫ e.hom) f.hom =
      moduleTensorMap unitRestriction.hom f.hom ≫
        moduleTensorMap c (𝟙 (O U.toScheme)) := by
    rw [← moduleTensorMap_comp (X := U.toScheme),Category.comp_id,← he]
  have naturality : F.map tensorMap ≫ targetRestriction.hom =
      sourceRestriction.hom ≫ moduleTensorMap (F.map s) (𝟙 (F.obj M.sheaf)) := by
    have naturality' : F.map tensorMap ≫ targetRestriction.hom =
        sourceRestriction.hom ≫ moduleTensorMap (F.map s) (F.map (𝟙 M.sheaf)) :=
      moduleTensorRestrict_natural U s (𝟙 M.sheaf)
    simpa only [F.map_id] using naturality'
  change f.inv ≫ F.map multiplication ≫ targetRestriction.hom ≫
      moduleTensorMap (X := U.toScheme) e.hom f.hom ≫ targetUnit.hom =
    (f.inv ≫ F.map sourceUnit.inv ≫ sourceRestriction.hom ≫
      moduleTensorMap unitRestriction.hom f.hom ≫ targetUnit.hom) ≫ c
  rw [multiplication_eq, F.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (F.map tensorMap), naturality]
  simp only [Category.assoc]
  rw [← Category.assoc (moduleTensorMap (X := U.toScheme) (F.map s) (𝟙 _)),
    ← moduleTensorMap_comp (X := U.toScheme),
    Category.id_comp]
  rw [ht,Category.assoc]
  have hscalar : moduleTensorMap c (𝟙 (O U.toScheme)) ≫ targetUnit.hom =
      targetUnit.hom ≫ c := by
    exact (moduleTensorUnit_scalar (X := U.toScheme) c (𝟙 (O U.toScheme))).trans
      (congrArg (fun morphism : O U.toScheme ⟶ O U.toScheme =>
        targetUnit.hom ≫ morphism) (Category.comp_id c))
  rw [hscalar]
lemma tensor_multiply_ideal (L M : LineBundle X) (s : O X ⟶ L.sheaf)
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (f : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    Ideal.span {U.1.topIso.hom (endValue (f.inv ≫
      (Scheme.Modules.restrictFunctor U.1.ι).map (sectionMultiply L M s) ≫
        (tensorFrame L M U.1 e f).hom))} =
    Ideal.span {U.1.topIso.hom (coefficient e (restrictSection U.1.ι s))} := by
  rw [tensor_multiply_framed,endValue_comp,map_mul,← Ideal.span_singleton_mul_span_singleton]
  have hu : IsUnit (endValue (tensorUnitTwist M U.1 f).hom) :=
    (end_isIso_iff _).mp inferInstance
  rw [Ideal.span_singleton_eq_top.mpr (hu.map U.1.topIso.hom.hom),Ideal.top_mul]
  rfl
theorem divide_by_generated_section [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L M : LineBundle X)
    {σ : Type} [Fintype σ] (k : ℂ →+* Γ(X,⊤))
    (s : σ → (O X ⟶ L.sheaf)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : σ → ℂ) (hne : sectionCombination k s v ≠ 0)
    (t : O X ⟶ (L.tensor M).sheaf)
    (ht : pullbackSection (sectionIdeal k s hs v).subschemeι t = 0) :
    ∃! q : O X ⟶ M.sheaf, q ≫ sectionMultiply L M (sectionCombination k s v) = t := by
  apply @geometric_global_division X p M (L.tensor M)
    (sectionMultiply L M (sectionCombination k s v))
    (sectionMultiply_mono L M _ hne) (sectionIdeal k s hs v) ?_ t ht
  intro x
  obtain ⟨U,hx,⟨e⟩,⟨f⟩⟩ := common_affine_frames L M x
  refine ⟨U,hx,f,tensorFrame L M U.1 e f,?_⟩
  exact (sectionIdeal_on_any_frame k s hs v U e).trans
    (tensor_multiply_ideal L M (sectionCombination k s v) U e f).symm
theorem divide_by_power_section [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X) (d n : ℕ)
    {σ : Type} [Fintype σ] (k : ℂ →+* Γ(X,⊤))
    (a : σ → (O X ⟶ (L.pow d).sheaf))
    (ha : (⨆ i, SectionOpens.isoOpen (a i)) = ⊤)
    (v : σ → ℂ) (hne : sectionCombination k a v ≠ 0)
    (t : O X ⟶ (L.pow (d+n)).sheaf)
    (ht : pullbackSection (sectionIdeal k a ha v).subschemeι t = 0) :
    ∃! q : O X ⟶ (L.pow n).sheaf,
      q ≫ sectionMultiply (L.pow d) (L.pow n) (sectionCombination k a v) ≫
        (linePowerAdd L d n).inv = t := by
  let e : (L.pow (d+n)).sheaf ≅ ((L.pow d).tensor (L.pow n)).sheaf :=
    linePowerAdd L d n
  have hv : pullbackSection (sectionIdeal k a ha v).subschemeι (t ≫ e.hom) = 0 := by
    unfold pullbackSection at ht ⊢
    rw [Functor.map_comp,← Category.assoc,ht,zero_comp]
  obtain ⟨q,hq,huniq⟩ := divide_by_generated_section (X := X) p (L.pow d) (L.pow n)
    k a ha v hne (t ≫ e.hom) hv
  let multiplication : (L.pow n).sheaf ⟶ ((L.pow d).tensor (L.pow n)).sheaf :=
    sectionMultiply (L.pow d) (L.pow n) (sectionCombination k a v)
  change q ≫ multiplication = t ≫ e.hom at hq
  refine ⟨q,?_,?_⟩
  · change q ≫ multiplication ≫ e.inv = t
    rw [← Category.assoc,hq,Category.assoc,e.hom_inv_id,Category.comp_id]
  · intro r hr
    apply huniq
    apply (cancel_mono e.inv).mp
    change r ≫ multiplication ≫ e.inv = t at hr
    change (r ≫ multiplication) ≫ e.inv = (t ≫ e.hom) ≫ e.inv
    simpa only [Category.assoc,e.hom_inv_id,Category.comp_id] using hr
lemma global_quotient_ne_zero {M N : X.Modules} (f : M ⟶ N)
    (s : O X ⟶ N) (hs : s ≠ 0) (t : O X ⟶ M) (ht : t ≫ f = s) : t ≠ 0 := by
  intro h
  rw [h,zero_comp] at ht
  exact hs ht.symm
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 145: OAI.AlgebraicGeometry.Seshadri.Sheaves.EtaleLineFrame
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini MaximalSeshadri.AlgebraicJets
lemma Surface.etale_line_frame_inside (S : Surface) (J : LineBundle S.scheme)
    (W : S.scheme.Opens) (x : S.scheme) (hx : x ∈ W) :
    ∃ U : S.scheme.affineOpens, x ∈ U.1 ∧ U.1 ≤ W ∧
      ∃ _ : J.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        ∃ t : Fin 2 → Γ(S.scheme,U.1),
          (MvPolynomial.eval₂Hom (openScalars S.structureMap U.1) t).Etale := by
  classical
  obtain ⟨V,hV,⟨e⟩⟩ := J.locallyRankOne x
  obtain ⟨C,hxC,hC⟩ := @exists_etale_projective_neighborhood ℂ _ S.scheme
    (Fin (S.embeddingDimension + 1)) S.integral S.structureMap S.smooth
    S.embedding S.closedImmersion S.overComplex (V ⊓ W) x ⟨hV,hx⟩
  let := C.finite
  let := Fintype.ofFinite C.κ
  let eκ : Fin 2 ≃ C.κ := (Fintype.equivFinOfCardEq (by simpa only [← Nat.card_eq_fintype_card] using C.card)).symm
  let := (openScalars S.structureMap C.U.1).toAlgebra
  let a : C.κ → Γ(S.scheme,C.U.1) := fun k => -C.φ (MaximalSeshadri.Projective.chartCoordinate C.coord (C.a k).1)
  refine ⟨C.U,hxC,hC.trans inf_le_right,frameOnSmaller e C.U.1 (hC.trans inf_le_left),a ∘ eκ,?_⟩
  exact etale_aeval_reindex a C.etale eκ
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 146: OAI.AlgebraicGeometry.Seshadri.Blowup.BlowupHartogsCharts
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini
lemma affineComplexPoint_not_mem_basicOpen (S : Surface) (U : S.scheme.affineOpens)
    (ρ : letI := (openScalars S.structureMap U.1).toAlgebra;
      Γ(S.scheme,U.1) →ₐ[ℂ] ℂ) (t : Γ(S.scheme,U.1)) (ht : ρ t = 0) :
    (affineComplexPoint S.structureMap U ρ).left (fieldPoint ℂ) ∉ S.scheme.basicOpen t := by
  let z : PrimeSpectrum Γ(S.scheme,U.1) := ⟨RingHom.ker ρ,RingHom.ker_isPrime _⟩
  change ¬ U.2.fromSpec z ∈ S.scheme.basicOpen t
  change ¬ z ∈ U.2.fromSpec ⁻¹ᵁ S.scheme.basicOpen t
  rw [U.2.fromSpec_preimage_basicOpen]
  exact fun h => h ht
lemma Surface.hartogs_chart (S : Surface) {r : ℕ} (p : Configuration S r)
    (W : S.scheme.Opens) (x : S.scheme) (hx : x ∈ W) :
    ∃ U : S.scheme.affineOpens, x ∈ U.1 ∧ U.1 ≤ W ∧
      ∃ t : Fin 2 → Γ(S.scheme,U.1),
        (MvPolynomial.eval₂Hom (openScalars S.structureMap U.1) t).Etale ∧
        ∀ i, S.scheme.basicOpen (t i) ≤ centreComplement (centreIdeal S r p) := by
  classical
  let q : Fin r → (Spec (.of ℂ) ⟶ S.scheme) := fun i => (p.val i).left
  have hq : ∀ i, q i ≫ S.structureMap = 𝟙 _ := fun i => (p.val i).w
  have hd : Function.Injective (fun i => q i (fieldPoint ℂ)) := p.property
  by_cases hc : x ∈ (centreIdeal S r p).support
  · obtain ⟨j,hj⟩ := (FinitePointBlowup.mem_centre_support q x).mp hc
    have hxj : x = q j (fieldPoint ℂ) := by
      change x ∈ ((q j).ker.support : Set S.scheme) at hj
      rwa [FinitePointBlowup.point_support q S.structureMap hq j] at hj
    obtain ⟨U,hxU,hUW,e,t,het⟩ := S.etale_line_frame_inside (⟨O S.scheme, fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso _⟩⟩⟩)
      (W ⊓ FinitePointBlowup.pointOpen q j) x
      ⟨hx,hxj ▸ FinitePointBlowup.point_mem_own_open q S.structureMap hq hd j _⟩
    have hp : (p.val j).left (fieldPoint ℂ) ∈ U.1 := hxj ▸ hxU
    obtain ⟨ρ,hρ⟩ := affineComplexPoint_factor S.structureMap U (p.val j) hp
    let := (openScalars S.structureMap U.1).toAlgebra
    let a : Fin 2 → Γ(S.scheme,U.1) := fun i => t i - algebraMap ℂ _ (ρ (t i))
    refine ⟨U,hxU,hUW.trans inf_le_left,a,
      MaximalSeshadri.AlgebraicJets.etale_aeval_center t het ρ,?_⟩
    intro i y hy hyc
    obtain ⟨k,hk⟩ := (FinitePointBlowup.mem_centre_support q y).mp hyc
    have hyU := S.scheme.basicOpen_le (a i) hy
    have hyOpen := (hUW hyU).2
    have hkj : k = j := by
      by_contra hne
      exact (FinitePointBlowup.mem_pointOpen q j y).mp hyOpen k hne hk
    subst k
    have hyj : y = q j (fieldPoint ℂ) := by
      change y ∈ ((q j).ker.support : Set S.scheme) at hk
      rwa [FinitePointBlowup.point_support q S.structureMap hq j] at hk
    have hn := affineComplexPoint_not_mem_basicOpen S U ρ (a i) (by simp [a])
    rw [hρ] at hn
    exact hn (hyj ▸ hy)
  · obtain ⟨U,hxU,hUW,e,t,het⟩ := S.etale_line_frame_inside (⟨O S.scheme, fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso _⟩⟩⟩)
      (W ⊓ centreComplement (centreIdeal S r p)) x ⟨hx,hc⟩
    exact ⟨U,hxU,hUW.trans inf_le_left,t,het,fun i =>
      (S.scheme.basicOpen_le (t i)).trans (hUW.trans inf_le_right)⟩
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 147: OAI.AlgebraicGeometry.Seshadri.Blowup.BlowupProper
section
namespace MaximalSeshadri
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
public instance AffineBlowup.projection_proper {X : Scheme.{0}} [IsAffine X]
    [IsLocallyNoetherian X] (I : X.IdealSheafData) : IsProper (AffineBlowup.projection I) := by
  let : IsNoetherianRing Γ(X,⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤,isAffineOpen_top X⟩
  unfold AffineBlowup.projection
  infer_instance
public instance BlowupGluing.projection_proper {X : Scheme.{0}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) : IsProper (BlowupGluing.projection I) := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsProper) (BlowupGluing.baseCover I)
  intro U
  let he := (BlowupGluing.local_pullback I U).flip.isoPullback
  have hh : he.hom ≫ pullback.snd (BlowupGluing.projection I) U.toOpens.ι =
      BlowupGluing.localProjection I U := by
    exact (BlowupGluing.local_pullback I U).flip.isoPullback_hom_snd
  have h : IsProper (BlowupGluing.localProjection I U) := by infer_instance
  rw [← hh] at h
  exact (MorphismProperty.cancel_left_of_respectsIso (@IsProper) he.hom _).mp h
end
end MaximalSeshadri
end
end
section -- MOD 148: OAI.AlgebraicGeometry.Seshadri.Blowup.ReesSections
section
namespace MaximalSeshadri.InvertibleLocal
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open MaximalSeshadri.Geometry MaximalSeshadri.Frames
variable {X Y Z : Scheme.{0}}
lemma frame_ideal [IsAffine X] {I : X.IdealSheafData} {f : Y ⟶ X}
    (J : LineBundle Y) (ι : J.sheaf ⟶ O Y) (h : PresentsPullbackIdeal I f J ι)
    (j : Z ⟶ Y) [IsOpenImmersion j] [IsAffine Z]
    (e : J.sheaf.restrict j ≅ O Z) :
    ((I.comap f).comap j).ideal ⟨⊤,isAffineOpen_top Z⟩ =
      Ideal.span {endValue (e.inv ≫ restrictedInclusion J ι j)} := by
  change _ = Ideal.span {UnitEndomorphism.equation (e.inv ≫ restrictedInclusion J ι j) ⊤}
  rw [← UnitEndomorphism.image_principal _ ⊤, ← restricted_image J ι h j ⟨⊤, isAffineOpen_top Z⟩]
  ext r
  change (∃ s, (restrictedInclusion J ι j).val.app (op ⊤) s = r) ↔
    ∃ s, (restrictedInclusion J ι j).val.app (op ⊤) (e.inv.val.app (op ⊤) s) = r
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨e.hom.val.app (op ⊤) s, ?_⟩
    have ht : e.inv.val.app (op ⊤) (e.hom.val.app (op ⊤) s) = s :=
      congrArg (fun k : J.sheaf.restrict j ⟶ J.sheaf.restrict j => k.val.app (op ⊤) s) e.hom_inv_id
    rw [ht]; exact hs
  · rintro ⟨s, hs⟩
    exact ⟨e.inv.val.app (op ⊤) s, hs⟩
end
end MaximalSeshadri.InvertibleLocal
namespace MaximalSeshadri.ReesGrading
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Geometry MaximalSeshadri.Frames MaximalSeshadri.SpecMaps
variable {R : Type} [CommRing R] (I : Ideal R)
theorem generator_section (a : I) :
    ∃ s : O (affineBlowup I) ⟶ (exceptionalLineBundle I).sheaf,
      s ≫ exceptionalInclusion I = scalarEnd ((coordinate (projection I)) a.val) := by
  let J := exceptionalLineBundle I
  let ι := exceptionalInclusion I
  have hJ := exceptional_presents I
  have : Mono ι := hJ.1
  obtain ⟨s,hs,-⟩ := global_division_of_local_lifts ι
      (scalarEnd ((coordinate (projection I)) a.val)) (by
    intro x
    obtain ⟨U,hx,⟨e⟩,-⟩ := common_affine_frames J J x
    let r := endValue (e.inv ≫ InvertibleLocal.restrictedInclusion J ι U.1.ι)
    have hI : I.map (coordinate (U.1.ι ≫ projection I)).hom = Ideal.span {r} := by
      rw [← IdealPullback.specIdeal_coordinate,Scheme.IdealSheafData.comap_comp]
      exact InvertibleLocal.frame_ideal J ι hJ U.1.ι e
    have hmem : coefficient (Scheme.Modules.restrictUnitIso U.1.ι)
        (restrictSection U.1.ι (scalarEnd ((coordinate (projection I)) a.val))) ∈ Ideal.span {r} := by
      rw [← hI]
      have he : coefficient (Scheme.Modules.restrictUnitIso U.1.ι)
          (restrictSection U.1.ι (scalarEnd ((coordinate (projection I)) a.val))) =
          coordinate (U.1.ι ≫ projection I) a.val := by
        change endValue (restrictSection U.1.ι
          (scalarEnd ((coordinate (projection I)) a.val)) ≫
          (Scheme.Modules.restrictUnitIso U.1.ι).hom) = _
        rw [endValue_restrict, endValue_scalarEnd,coordinate_comp]
        rfl
      rw [he]
      exact Ideal.mem_map_of_mem _ a.property
    obtain ⟨t,ht⟩ := framed_local_division e (Scheme.Modules.restrictUnitIso U.1.ι)
      ((Scheme.Modules.restrictFunctor U.1.ι).map ι)
      (restrictSection U.1.ι (scalarEnd ((coordinate (projection I)) a.val))) hmem
    exact ⟨U.1,hx,t,ht⟩)
  exact ⟨s,hs⟩
theorem generator_section_open (a : I)
    (s : O (affineBlowup I) ⟶ (exceptionalLineBundle I).sheaf)
    (hs : s ≫ exceptionalInclusion I = scalarEnd ((coordinate (projection I)) a.val)) :
    SectionOpens.isoOpen s = Proj.basicOpen (piece I) (generator I a) := by
  let J := exceptionalLineBundle I
  let ι : J.sheaf ⟶ structureSheaf (affineBlowup I) := exceptionalInclusion I
  have hJ := exceptional_presents I
  have : Mono ι := hJ.1
  ext x
  obtain ⟨U,hx,⟨e⟩,-⟩ := common_affine_frames J J x
  let g : UnitEndomorphism.unit U.1.toScheme ⟶ UnitEndomorphism.unit U.1.toScheme :=
    e.inv ≫ InvertibleLocal.restrictedInclusion J ι U.1.ι
  have : Mono g := mono_comp (C := U.1.toScheme.Modules) e.inv
    (InvertibleLocal.restrictedInclusion J ι U.1.ι)
  let r := endValue g
  have hr : IsRegular r := UnitEndomorphism.equation_regular g ⊤
  have hI : I.map (coordinate (U.1.ι ≫ projection I)).hom = Ideal.span {r} := by
    rw [← IdealPullback.specIdeal_coordinate,Scheme.IdealSheafData.comap_comp]
    exact InvertibleLocal.frame_ideal J ι hJ U.1.ι e
  let h := principalScheme I U.1.toScheme (coordinate (U.1.ι ≫ projection I)).hom r hI hr
  have hh : h = U.1.ι := by
    apply invertible_unique I h U.1.ι (U.1.ι ≫ projection I)
    · exact (principalScheme_projection I U.1.toScheme _ r hI hr).trans (factor _)
    · rfl
    · exact InvertibleLocal.invertible_restrict _ _ (exceptional_invertible I) U.1.ι
  have hscalar : coefficient e (restrictSection U.1.ι s) * r =
      coordinate (U.1.ι ≫ projection I) a.val := by
    have hcomp : (restrictSection U.1.ι s ≫ e.hom) ≫ g =
        restrictSection U.1.ι (scalarEnd ((coordinate (projection I)) a.val)) ≫
          (Scheme.Modules.restrictUnitIso U.1.ι).hom := by
      change (restrictSection U.1.ι s ≫ e.hom) ≫
        (e.inv ≫ InvertibleLocal.restrictedInclusion J ι U.1.ι) = _
      rw [Category.assoc, e.hom_inv_id_assoc]
      rw [← hs]
      change ((Scheme.Modules.restrictUnitIso U.1.ι).inv ≫
        (Scheme.Modules.restrictFunctor U.1.ι).map s) ≫
        ((Scheme.Modules.restrictFunctor U.1.ι).map ι ≫
          (Scheme.Modules.restrictUnitIso U.1.ι).hom) =
        ((Scheme.Modules.restrictUnitIso U.1.ι).inv ≫
          (Scheme.Modules.restrictFunctor U.1.ι).map (s ≫ ι)) ≫
          (Scheme.Modules.restrictUnitIso U.1.ι).hom
      calc
        _ = ((Scheme.Modules.restrictUnitIso U.1.ι).inv ≫
            ((Scheme.Modules.restrictFunctor U.1.ι).map s ≫
              (Scheme.Modules.restrictFunctor U.1.ι).map ι)) ≫
            (Scheme.Modules.restrictUnitIso U.1.ι).hom :=
          (Category.assoc (obj := U.1.toScheme.Modules)
            ((Scheme.Modules.restrictUnitIso U.1.ι).inv ≫
              (Scheme.Modules.restrictFunctor U.1.ι).map s)
            ((Scheme.Modules.restrictFunctor U.1.ι).map ι)
            (Scheme.Modules.restrictUnitIso U.1.ι).hom).symm.trans
          (congrArg (fun sectionMap => sectionMap ≫
            (Scheme.Modules.restrictUnitIso U.1.ι).hom)
            (Category.assoc (obj := U.1.toScheme.Modules)
              (Scheme.Modules.restrictUnitIso U.1.ι).inv
              ((Scheme.Modules.restrictFunctor U.1.ι).map s)
              ((Scheme.Modules.restrictFunctor U.1.ι).map ι)))
        _ = _ := congrArg (fun sectionMap =>
          ((Scheme.Modules.restrictUnitIso U.1.ι).inv ≫ sectionMap) ≫
            (Scheme.Modules.restrictUnitIso U.1.ι).hom)
          ((Scheme.Modules.restrictFunctor U.1.ι).map_comp s ι).symm
    calc
      coefficient e (restrictSection U.1.ι s) * r =
          endValue ((restrictSection U.1.ι s ≫ e.hom) ≫ g) :=
        (endValue_comp (restrictSection U.1.ι s ≫ e.hom) g).symm
      _ = endValue (restrictSection U.1.ι
          (scalarEnd ((coordinate (projection I)) a.val)) ≫
          (Scheme.Modules.restrictUnitIso U.1.ι).hom) := congrArg endValue hcomp
      _ = _ := by
        rw [endValue_restrict, endValue_scalarEnd, coordinate_comp]
        rfl
  have hc : coefficient e (restrictSection U.1.ι s) =
      BlowupLift.coefficient I (coordinate (U.1.ι ≫ projection I)).hom r hI a := by
    apply hr.left
    exact (mul_comm _ _).trans (hscalar.trans
      (BlowupLift.mul_coefficient I _ r hI a).symm)
  have hloc : U.1.ι ⁻¹ᵁ SectionOpens.isoOpen s =
      U.1.ι ⁻¹ᵁ Proj.basicOpen (piece I) (generator I a) := by
    rw [preimage_isoOpen s U.1.ι e,hc]
    have H := principalScheme_preimage I U.1.toScheme _ r hI hr a
    change h ⁻¹ᵁ _ = _ at H
    rw [hh] at H
    exact H.symm
  exact SetLike.ext_iff.mp hloc ⟨x,hx⟩
theorem exceptional_affine_section_cover :
    ∃ s : I → (O (affineBlowup I) ⟶ (exceptionalLineBundle I).sheaf),
      (⨆ a, SectionOpens.isoOpen (s a)) = ⊤ ∧
      ∀ a, IsAffineOpen (SectionOpens.isoOpen (s a)) := by
  classical
  choose s hs using generator_section I
  have ho a := generator_section_open I a (s a) (hs a)
  refine ⟨s,?_,fun a => ?_⟩
  · simp only [ho]
    exact iSup_generator_basicOpen I
  · rw [ho]
    exact Proj.isAffineOpen_basicOpen (piece I) (generator I a) (generator_mem I a)
      (by decide : 0 < (1:ℕ))
end
end MaximalSeshadri.ReesGrading
end
end
section -- MOD 149: OAI.AlgebraicGeometry.Seshadri.Blowup.RelativeReesSections
section
namespace MaximalSeshadri.ReesGrading
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Geometry MaximalSeshadri.Frames MaximalSeshadri.SpecMaps
variable {R : Type} [CommRing R] (I : Ideal R)
variable {B : Scheme.{0}} (f : B ⟶ Spec (.of R))
  (J : LineBundle B) (ι : J.sheaf ⟶ O B)
  (hJ : PresentsPullbackIdeal (IdealPullback.specIdeal I) f J ι)
include hJ
theorem relative_generator_section (a : I) :
    ∃ s : O B ⟶ J.sheaf,
      s ≫ ι = scalarEnd ((coordinate f) a.val) := by
  let : Mono ι := hJ.1
  obtain ⟨s,hs,-⟩ := global_division_of_local_lifts ι
      (scalarEnd ((coordinate f) a.val)) (by
    intro x
    obtain ⟨U,hx,⟨e⟩,-⟩ := common_affine_frames J J x
    let r := endValue (e.inv ≫ InvertibleLocal.restrictedInclusion J ι U.1.ι)
    have hI : I.map (coordinate (U.1.ι ≫ f)).hom = Ideal.span {r} := by
      rw [← IdealPullback.specIdeal_coordinate,Scheme.IdealSheafData.comap_comp]
      exact InvertibleLocal.frame_ideal J ι hJ U.1.ι e
    have hmem : coefficient (Scheme.Modules.restrictUnitIso U.1.ι)
        (restrictSection U.1.ι (scalarEnd ((coordinate f) a.val))) ∈ Ideal.span {r} := by
      rw [← hI]
      have he : coefficient (Scheme.Modules.restrictUnitIso U.1.ι)
          (restrictSection U.1.ι (scalarEnd ((coordinate f) a.val))) =
          coordinate (U.1.ι ≫ f) a.val := by
        change endValue (restrictSection U.1.ι
          (scalarEnd ((coordinate f) a.val)) ≫
          (Scheme.Modules.restrictUnitIso U.1.ι).hom) = _
        rw [endValue_restrict, endValue_scalarEnd,coordinate_comp]
        rfl
      rw [he]
      exact Ideal.mem_map_of_mem _ a.property
    obtain ⟨t,ht⟩ := framed_local_division e (Scheme.Modules.restrictUnitIso U.1.ι)
      ((Scheme.Modules.restrictFunctor U.1.ι).map ι)
      (restrictSection U.1.ι (scalarEnd ((coordinate f) a.val))) hmem
    exact ⟨U.1,hx,t,ht⟩)
  exact ⟨s,hs⟩
theorem relative_generator_section_open (β : B ⟶ affineBlowup I) (hβ : β ≫ projection I = f) (a : I)
    (s : O B ⟶ J.sheaf)
    (hs : s ≫ ι = scalarEnd ((coordinate f) a.val)) :
    SectionOpens.isoOpen s = β ⁻¹ᵁ Proj.basicOpen (piece I) (generator I a) := by
  have : Mono (C := B.Modules) (X := J.sheaf) (Y := structureSheaf B) ι := hJ.1
  ext x
  obtain ⟨U,hx,⟨e⟩,-⟩ := common_affine_frames J J x
  let g : UnitEndomorphism.unit U.1.toScheme ⟶
      UnitEndomorphism.unit U.1.toScheme :=
    e.inv ≫ InvertibleLocal.restrictedInclusion J ι U.1.ι
  have : Mono (InvertibleLocal.restrictedInclusion J ι U.1.ι) :=
    InvertibleLocal.restrictedInclusion_mono J ι U.1.ι
  have : Mono g := mono_comp (C := U.1.toScheme.Modules) e.inv
    (InvertibleLocal.restrictedInclusion J ι U.1.ι)
  let r := endValue g
  have hr : IsRegular r := UnitEndomorphism.equation_regular g ⊤
  have hI : I.map (coordinate (U.1.ι ≫ f)).hom = Ideal.span {r} := by
    rw [← IdealPullback.specIdeal_coordinate,Scheme.IdealSheafData.comap_comp]
    exact InvertibleLocal.frame_ideal J ι hJ U.1.ι e
  let h := principalScheme I U.1.toScheme (coordinate (U.1.ι ≫ f)).hom r hI hr
  have hh : h = U.1.ι ≫ β := by
    apply invertible_unique I h (U.1.ι ≫ β) (U.1.ι ≫ f)
    · exact (principalScheme_projection I U.1.toScheme _ r hI hr).trans (factor _)
    · rw [Category.assoc,hβ]
    · exact InvertibleLocal.invertible_restrict _ _ ⟨J,ι,hJ⟩ U.1.ι
  have hscalar : coefficient e (restrictSection U.1.ι s) * r =
      coordinate (U.1.ι ≫ f) a.val := by
    have hcomp : (restrictSection U.1.ι s ≫ e.hom) ≫ g =
        restrictSection U.1.ι (scalarEnd ((coordinate f) a.val)) ≫
          (Scheme.Modules.restrictUnitIso U.1.ι).hom := by
      change (restrictSection U.1.ι s ≫ e.hom) ≫
        (e.inv ≫ InvertibleLocal.restrictedInclusion J ι U.1.ι) = _
      rw [Category.assoc, e.hom_inv_id_assoc]
      rw [← hs]
      change ((Scheme.Modules.restrictUnitIso U.1.ι).inv ≫
        (Scheme.Modules.restrictFunctor U.1.ι).map s) ≫
        ((Scheme.Modules.restrictFunctor U.1.ι).map ι ≫
          (Scheme.Modules.restrictUnitIso U.1.ι).hom) =
        ((Scheme.Modules.restrictUnitIso U.1.ι).inv ≫
          (Scheme.Modules.restrictFunctor U.1.ι).map (s ≫ ι)) ≫
          (Scheme.Modules.restrictUnitIso U.1.ι).hom
      calc
        _ = ((Scheme.Modules.restrictUnitIso U.1.ι).inv ≫
            ((Scheme.Modules.restrictFunctor U.1.ι).map s ≫
              (Scheme.Modules.restrictFunctor U.1.ι).map ι)) ≫
            (Scheme.Modules.restrictUnitIso U.1.ι).hom :=
          (Category.assoc (obj := U.1.toScheme.Modules)
            ((Scheme.Modules.restrictUnitIso U.1.ι).inv ≫
              (Scheme.Modules.restrictFunctor U.1.ι).map s)
            ((Scheme.Modules.restrictFunctor U.1.ι).map ι)
            (Scheme.Modules.restrictUnitIso U.1.ι).hom).symm.trans
          (congrArg (fun sectionMap => sectionMap ≫
            (Scheme.Modules.restrictUnitIso U.1.ι).hom)
            (Category.assoc (obj := U.1.toScheme.Modules)
              (Scheme.Modules.restrictUnitIso U.1.ι).inv
              ((Scheme.Modules.restrictFunctor U.1.ι).map s)
              ((Scheme.Modules.restrictFunctor U.1.ι).map ι)))
        _ = _ := congrArg (fun sectionMap =>
          ((Scheme.Modules.restrictUnitIso U.1.ι).inv ≫ sectionMap) ≫
            (Scheme.Modules.restrictUnitIso U.1.ι).hom)
          ((Scheme.Modules.restrictFunctor U.1.ι).map_comp s ι).symm
    calc
      coefficient e (restrictSection U.1.ι s) * r =
          endValue ((restrictSection U.1.ι s ≫ e.hom) ≫ g) :=
        (endValue_comp (restrictSection U.1.ι s ≫ e.hom) g).symm
      _ = endValue (restrictSection U.1.ι
          (scalarEnd ((coordinate f) a.val)) ≫
          (Scheme.Modules.restrictUnitIso U.1.ι).hom) := congrArg endValue hcomp
      _ = _ := by
        rw [endValue_restrict, endValue_scalarEnd, coordinate_comp]
        rfl
  have hc : coefficient e (restrictSection U.1.ι s) =
      BlowupLift.coefficient I (coordinate (U.1.ι ≫ f)).hom r hI a := by
    apply hr.left
    exact (mul_comm _ _).trans (hscalar.trans
      (BlowupLift.mul_coefficient I _ r hI a).symm)
  have hloc : U.1.ι ⁻¹ᵁ SectionOpens.isoOpen s =
      U.1.ι ⁻¹ᵁ β ⁻¹ᵁ Proj.basicOpen (piece I) (generator I a) := by
    rw [preimage_isoOpen s U.1.ι e,hc]
    have H := principalScheme_preimage I U.1.toScheme _ r hI hr a
    change h ⁻¹ᵁ _ = _ at H
    rw [hh] at H
    exact H.symm
  exact SetLike.ext_iff.mp hloc ⟨x,hx⟩
end
end MaximalSeshadri.ReesGrading
namespace MaximalSeshadri.ReesGrading
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Geometry MaximalSeshadri.Frames MaximalSeshadri.SpecMaps
variable {R : Type} [CommRing R] (I : Ideal R)
variable {B : Scheme.{0}} (f : B ⟶ Spec (.of R))
  (J : LineBundle B) (ι : J.sheaf ⟶ O B)
  (hJ : PresentsPullbackIdeal (IdealPullback.specIdeal I) f J ι)
include hJ
theorem relative_affine_section_cover (hf : IsBlowup (IdealPullback.specIdeal I) f) :
    ∃ s : I → (O B ⟶ J.sheaf),
      (⨆ a, SectionOpens.isoOpen (s a)) = ⊤ ∧
      ∀ a, IsAffineOpen (SectionOpens.isoOpen (s a)) := by
  classical
  let e : B ≅ Proj (piece I) := hf.iso (rees_isBlowup I)
  choose s hs using relative_generator_section I f J ι hJ
  have ho a := relative_generator_section_open I f J ι hJ e.hom
    (hf.iso_hom_comp (rees_isBlowup I)) a (s a) (hs a)
  refine ⟨s,?_,fun a => ?_⟩
  · simp only [ho]
    exact e.hom.iSup_preimage_eq_top (iSup_generator_basicOpen I)
  · rw [ho]
    exact (Proj.isAffineOpen_basicOpen (piece I) (generator I a) (generator_mem I a)
      (by decide : 0 < (1:ℕ))).preimage_of_isIso e.hom
end
end MaximalSeshadri.ReesGrading
end
end
section -- MOD 150: OAI.AlgebraicGeometry.Seshadri.Blowup.BlowupAffineSections
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Frames
variable {X B B' : Scheme.{0}} {I : X.IdealSheafData} {π : B ⟶ X}
lemma IsBlowup.preIso (hπ : IsBlowup I π) (e : B' ≅ B) :
    IsBlowup I (e.hom ≫ π) := by
  refine ⟨InvertibleLocal.invertible_restrict_general I π hπ.1 e.hom,?_⟩
  intro Y f hf
  obtain ⟨g,hg,huniq⟩ := hπ.2 Y f hf
  refine ⟨g ≫ e.inv,by simp only [Category.assoc,Iso.inv_hom_id_assoc,hg],?_⟩
  intro g' hg'
  rw [← cancel_mono e.hom]
  simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using huniq (g' ≫ e.hom) hg'
lemma IsBlowup.morphismRestrict (hπ : IsBlowup I π) (U : X.Opens) :
    IsBlowup (I.comap U.ι) (π ∣_ U) := by
  have H := (hπ.open_baseChange U.ι).preIso (isPullback_morphismRestrict π U).isoPullback
  rwa [(isPullback_morphismRestrict π U).isoPullback_hom_fst] at H
lemma presents_post_toSpec [IsAffine X] (J : LineBundle B)
    (ι : J.sheaf ⟶ O B) (hJ : PresentsPullbackIdeal I π J ι) :
    PresentsPullbackIdeal (IdealPullback.specIdeal (I.ideal ⟨⊤,isAffineOpen_top X⟩))
      (π ≫ X.isoSpec.hom) J ι := by
  refine ⟨hJ.1,?_⟩
  intro U V e
  rw [InvertibleLocal.image_eq_comap I π J ι hJ U,
    ← IdealPullback.comap_ideal _ (π ≫ X.isoSpec.hom) U V e,
      Scheme.IdealSheafData.comap_comp]
  rw [show (IdealPullback.specIdeal (I.ideal ⟨⊤,isAffineOpen_top X⟩)).comap
    X.isoSpec.hom = I from IdealPullback.specIdeal_comap_toSpec I]
theorem IsBlowup.affine_section_cover [IsAffine X] (hπ : IsBlowup I π)
    (J : LineBundle B) (ι : J.sheaf ⟶ O B) (hJ : PresentsPullbackIdeal I π J ι) :
    ∃ (α : Type) (s : α → (O B ⟶ J.sheaf)),
      (⨆ a, SectionOpens.isoOpen (s a)) = ⊤ ∧
      ∀ a, IsAffineOpen (SectionOpens.isoOpen (s a)) := by
  let A := I.ideal ⟨⊤,isAffineOpen_top X⟩
  have hp := hπ.postIso X.isoSpec (IdealPullback.specIdeal A)
    (IdealPullback.specIdeal_comap_toSpec I)
  obtain ⟨s,hs,ha⟩ := ReesGrading.relative_affine_section_cover A
    (π ≫ X.isoSpec.hom) J ι (presents_post_toSpec J ι hJ) hp
  exact ⟨A,s,hs,ha⟩
lemma presents_morphismRestrict (J : LineBundle B) (ι : J.sheaf ⟶ O B)
    (hJ : PresentsPullbackIdeal I π J ι) (U : X.affineOpens) :
    PresentsPullbackIdeal (I.comap U.1.ι) (π ∣_ U.1)
      (J.restrict (π ⁻¹ᵁ U.1).ι) (InvertibleLocal.restrictedInclusion J ι (π ⁻¹ᵁ U.1).ι) := by
  have : Mono (C := B.Modules) (X := J.sheaf) (Y := structureSheaf B) ι := hJ.1
  refine ⟨InvertibleLocal.restrictedInclusion_mono J ι (π ⁻¹ᵁ U.1).ι, ?_⟩
  intro V W hVW
  change ((InvertibleLocal.restrictedInclusion J ι (π ⁻¹ᵁ U.1).ι).val.app
    (Opposite.op V.1)).hom.range = _
  rw [InvertibleLocal.restricted_image_on_chart J ι hJ (π ⁻¹ᵁ U.1).ι V U (by
    rintro _ ⟨x,hx,rfl⟩; exact x.property),
    ← Scheme.IdealSheafData.comap_comp,← morphismRestrict_ι π U.1,
      Scheme.IdealSheafData.comap_comp]
  exact IdealPullback.comap_ideal _ (π ∣_ U.1) V W hVW
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 152: OAI.AlgebraicGeometry.Seshadri.Sheaves.TensorRestrictPure
section
namespace MaximalSeshadri.TensorPure
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Geometry
variable {X Y : Scheme.{0}}
lemma sheafify_restrict_unit (f : X ⟶ Y) [IsOpenImmersion f]
    (P : PresheafOfModules Y.ringCatSheaf.obj) :
    (modulePresheafRestrict f).map ((adj Y).unit.app P) ≫
      ((moduleSheafificationRestrict f).hom.app P).val =
    (adj X).unit.app ((modulePresheafRestrict f).obj P) := by
  let a := adj Y
  let b := Scheme.Modules.restrictAdjunction f
  let c := modulePresheafRestrictAdjunction f
  let d := adj X
  apply (c.homEquiv _ _).injective
  erw [Adjunction.homEquiv_unit, Functor.map_comp]
  have hn := c.unit_naturality (a.unit.app P)
  erw [← Category.assoc, hn]
  have he := Adjunction.unit_leftAdjointUniq_hom_app (a.comp b) (c.comp d) P
  erw [Adjunction.comp_unit_app a b P, Adjunction.comp_unit_app c d P] at he
  exact he
local instance restrictedSectionModule (U : X.Opens) (M : X.Modules)
    (V : U.toScheme.Opens) :
    Module Γ(U.toScheme, V) (((modulePresheafRestrict U.ι).obj M.val).obj (op V)) :=
  (((modulePresheafRestrict U.ι).obj M.val).obj (op V)).isModule
lemma presheaf_restrict_pure (U : X.Opens) (M N : X.Modules)
    (V : U.toScheme.Opens)
    (m : M.val.obj (op (U.ι ''ᵁ V))) (n : N.val.obj (op (U.ι ''ᵁ V))) :
    ((modulePresheafTensorRestrict U M.val N.val).hom.app (op V)).hom
      (m ⊗ₜ[Γ(X,U.ι ''ᵁ V)] n) = (show ((modulePresheafRestrict U.ι).obj M.val).obj (op V) from m) ⊗ₜ[Γ(U.toScheme,V)]
      (show ((modulePresheafRestrict U.ι).obj N.val).obj (op V) from n) := by
  rfl
lemma restrict_pure (U : X.Opens) (M N : X.Modules) (V : U.toScheme.Opens)
    (m : M.val.obj (op (U.ι ''ᵁ V))) (n : N.val.obj (op (U.ι ''ᵁ V))) :
    (moduleTensorRestrict U M N).hom.app V
      (pure M N (U.ι ''ᵁ V) m n) =
      pure (M.restrict U.ι) (N.restrict U.ι) V m n := by
  have h := sheafify_restrict_unit U.ι (presheaf M N)
  have h' := congrArg (fun q => q.app (op V) (m ⊗ₜ[Γ(X,U.ι ''ᵁ V)] n)) h
  have hn := (adj U.toScheme).unit.naturality
    (modulePresheafTensorRestrict U M.val N.val).hom
  have hn' := congrArg (fun q => q.app (op V) (m ⊗ₜ[Γ(X,U.ι ''ᵁ V)] n)) hn
  change (((PresheafOfModules.sheafification (𝟙 U.toScheme.ringCatSheaf.obj)).map
    (modulePresheafTensorRestrict U M.val N.val).hom).val.app (op V))
    (((moduleSheafificationRestrict U.ι).hom.app (presheaf M N)).val.app (op V)
      (pure M N (U.ι ''ᵁ V) m n)) = _
  simp only [PresheafOfModules.comp_app] at h' hn'
  change (((moduleSheafificationRestrict U.ι).hom.app (presheaf M N)).val.app (op V))
    (pure M N (U.ι ''ᵁ V) m n) = _ at h'
  rw [h']
  refine hn'.symm.trans ?_
  change (((adj U.toScheme).unit.app (presheaf (M.restrict U.ι) (N.restrict U.ι))).app (op V))
    (((modulePresheafTensorRestrict U M.val N.val).hom.app (op V))
      (m ⊗ₜ[Γ(X,U.ι ''ᵁ V)] n)) = _
  exact congrArg (fun t => (((adj U.toScheme).unit.app
    (presheaf (M.restrict U.ι) (N.restrict U.ι))).app (op V)) t)
      (presheaf_restrict_pure U M N V m n)
end
end MaximalSeshadri.TensorPure
end
end
section -- MOD 153: OAI.AlgebraicGeometry.Seshadri.Sheaves.PushforwardTensor
section
namespace MaximalSeshadri.PushforwardTensor
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Geometry MaximalSeshadri.TensorPure
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
public def presheafHom (M N : X.Modules) :
    presheaf ((Scheme.Modules.pushforward f).obj M) ((Scheme.Modules.pushforward f).obj N) ⟶
      ((Scheme.Modules.pushforward f).obj (moduleTensor X M N)).val where
  app U := ModuleCat.MonoidalCategory.tensorLift
    (fun m n => pure M N (f ⁻¹ᵁ U.unop) m n)
    (fun m m' n => pure_add_left M N _ m m' n)
    (fun a m n => pure_smul_left M N _ ((f.app U.unop).hom a) m n)
    (fun m n n' => pure_add_right M N _ m n n')
    (fun a m n => pure_smul_right M N _ ((f.app U.unop).hom a) m n)
  naturality {U V} i := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    exact (pure_restrict M N ((Opens.map f.base).map i.unop) m n).symm
public def hom (M N : X.Modules) :
    moduleTensor Y ((Scheme.Modules.pushforward f).obj M) ((Scheme.Modules.pushforward f).obj N) ⟶
      (Scheme.Modules.pushforward f).obj (moduleTensor X M N) :=
  ((adj Y).homEquiv _ _).symm (presheafHom f M N)
lemma hom_pure (M N : X.Modules) (U : Y.Opens)
    (m : M.val.obj (op (f ⁻¹ᵁ U))) (n : N.val.obj (op (f ⁻¹ᵁ U))) :
    (hom f M N).app U
      (pure ((Scheme.Modules.pushforward f).obj M) ((Scheme.Modules.pushforward f).obj N) U m n) =
      pure M N (f ⁻¹ᵁ U) m n := by
  have h := ((adj Y).homEquiv
    (presheaf ((Scheme.Modules.pushforward f).obj M) ((Scheme.Modules.pushforward f).obj N))
    ((Scheme.Modules.pushforward f).obj (moduleTensor X M N))).apply_symm_apply (presheafHom f M N)
  exact congrArg (fun q => q.app (op U) (m ⊗ₜ[Γ(Y,U)] n)) h
lemma naturality {M N P Q : X.Modules} (a : M ⟶ P) (b : N ⟶ Q) :
    moduleTensorMap ((Scheme.Modules.pushforward f).map a) ((Scheme.Modules.pushforward f).map b) ≫
      hom f P Q = hom f M N ≫ (Scheme.Modules.pushforward f).map (moduleTensorMap a b) := by
  apply TensorPure.hom_ext
  intro U m n
  change (hom f P Q).app U ((moduleTensorMap _ _).app U (pure _ _ U m n)) =
    (moduleTensorMap a b).app (f ⁻¹ᵁ U) ((hom f M N).app U (pure _ _ U m n))
  refine (congrArg ((hom f P Q).app U)
    (map_pure ((Scheme.Modules.pushforward f).map a)
      ((Scheme.Modules.pushforward f).map b) U m n)).trans ?_
  refine (hom_pure f P Q U _ _).trans ?_
  refine (map_pure a b (f ⁻¹ᵁ U) m n).symm.trans ?_
  exact congrArg ((moduleTensorMap a b).app (f ⁻¹ᵁ U)) (hom_pure f M N U m n).symm
end
end MaximalSeshadri.PushforwardTensor
namespace MaximalSeshadri.PullbackTensor
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Geometry MaximalSeshadri.TensorPure
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
public def hom (M N : Y.Modules) : (Scheme.Modules.pullback f).obj (moduleTensor Y M N) ⟶
    moduleTensor X ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (moduleTensorMap ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N) ≫
      PushforwardTensor.hom f _ _)
lemma unit_hom (M N : Y.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (moduleTensor Y M N) ≫
      (Scheme.Modules.pushforward f).map (hom f M N) =
    moduleTensorMap ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N) ≫
      PushforwardTensor.hom f _ _ :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).apply_symm_apply _
lemma naturality {M N P Q : Y.Modules} (a : M ⟶ P) (b : N ⟶ Q) :
    (Scheme.Modules.pullback f).map (moduleTensorMap a b) ≫ hom f P Q =
      hom f M N ≫ moduleTensorMap ((Scheme.Modules.pullback f).map a)
        ((Scheme.Modules.pullback f).map b) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_naturality_right]
  simp only [hom,Equiv.apply_symm_apply]
  rw [← Category.assoc,← moduleTensorMap_comp]
  rw [Category.assoc,← PushforwardTensor.naturality,← Category.assoc,← moduleTensorMap_comp]
  rw [← (Scheme.Modules.pullbackPushforwardAdjunction f).unit_naturality,
    ← (Scheme.Modules.pullbackPushforwardAdjunction f).unit_naturality]
end
end MaximalSeshadri.PullbackTensor
end
end
section -- MOD 154: OAI.AlgebraicGeometry.Seshadri.Sheaves.TensorUnitPure
section
namespace MaximalSeshadri.TensorPure
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MonoidalCategory
open MaximalSeshadri.Frames MaximalSeshadri.Geometry
variable {X Y : Scheme.{0}}
open AlgebraicGeometry CategoryTheory Opposite in open scoped AlgebraicGeometry in local instance {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) : Module Γ(X, U) (M.val.obj (op U)) := (M.val.obj (op U)).isModule
lemma unit_pure (M : X.Modules) (U : X.Opens) (a : Γ(X,U)) (m : M.val.obj (op U)) :
    (moduleTensorUnit M).hom.app U (pure (O X) M U a m) = a • m := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  have h := ((adj X).homEquiv _ _).apply_symm_apply (λ_ M.val).hom
  change (adj X).homEquiv _ M (moduleTensorUnit M).hom = (λ_ M.val).hom at h
  exact congrArg (fun q => q.app (op U) (a ⊗ₜ[Γ(X,U)] m)) h
end
end MaximalSeshadri.TensorPure
namespace MaximalSeshadri.PullbackTensor
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MonoidalCategory
open MaximalSeshadri.Frames MaximalSeshadri.Geometry MaximalSeshadri.TensorPure
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
lemma unit_compatibility :
    hom f (O Y) (O Y) ≫
      (moduleTensorIso (pullbackUnitIso f) (pullbackUnitIso f)).hom ≫
      (moduleTensorUnit (O X)).hom =
    (Scheme.Modules.pullback f).map (moduleTensorUnit (O Y)).hom ≫
      (pullbackUnitIso f).hom := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  erw [(Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_left
    (moduleTensorUnit (O Y)).hom (pullbackUnitIso f).hom]
  rw [pullbackUnit_adjunction]
  simp only [hom, Equiv.apply_symm_apply]
  apply TensorPure.hom_ext
  intro U a b
  change (moduleTensorUnit (O X)).hom.app (f ⁻¹ᵁ U)
    ((moduleTensorMap (pullbackUnitIso f).hom (pullbackUnitIso f).hom).app (f ⁻¹ᵁ U)
      ((PushforwardTensor.hom f _ _).app U ((moduleTensorMap _ _).app U
        (pure (O Y) (O Y) U a b)))) =
    (f.app U) ((moduleTensorUnit (O Y)).hom.app U (pure (O Y) (O Y) U a b))
  rw [map_pure]
  refine (congrArg (fun sectionValue =>
    (moduleTensorUnit (O X)).hom.app (f ⁻¹ᵁ U)
      ((moduleTensorMap (pullbackUnitIso f).hom (pullbackUnitIso f).hom).app (f ⁻¹ᵁ U)
        sectionValue))
    (PushforwardTensor.hom_pure f _ _ U _ _)).trans ?_
  refine (congrArg ((moduleTensorUnit (O X)).hom.app (f ⁻¹ᵁ U))
    (map_pure (pullbackUnitIso f).hom (pullbackUnitIso f).hom (f ⁻¹ᵁ U) _ _)).trans ?_
  refine (unit_pure (O X) (f ⁻¹ᵁ U) _ _).trans ?_
  refine Eq.trans ?_ (congrArg (fun sectionValue => (f.app U) sectionValue)
    (unit_pure (O Y) U a b)).symm
  have hu := congrArg (fun q => q.app U) (pullbackUnit_adjunction f)
  have ha := congrArg (fun q => q a) hu
  have hb := congrArg (fun q => q b) hu
  change (pullbackUnitIso f).hom.app (f ⁻¹ᵁ U)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (O Y)).app U a) =
    (f.app U) a at ha
  change (pullbackUnitIso f).hom.app (f ⁻¹ᵁ U)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (O Y)).app U b) =
    (f.app U) b at hb
  exact (congrArg₂ (fun a b : Γ(X,f ⁻¹ᵁ U) => a * b) ha hb).trans
    (map_mul (f.app U).hom (show Γ(Y,U) from a) (show Γ(Y,U) from b)).symm
public instance unit_isIso : IsIso (hom f (O Y) (O Y)) := by
  have h := unit_compatibility f
  have hi : IsIso (hom f (O Y) (O Y) ≫
      (moduleTensorIso (pullbackUnitIso f) (pullbackUnitIso f)).hom ≫
      (moduleTensorUnit (O X)).hom) := by
    rw [h]
    exact ((Scheme.Modules.pullback f).mapIso (moduleTensorUnit (O Y)) ≪≫
      pullbackUnitIso f).isIso_hom
  let : IsIso (C := X.Modules)
      ((moduleTensorIso (pullbackUnitIso f) (pullbackUnitIso f)).hom ≫
        (moduleTensorUnit (O X)).hom) :=
    (moduleTensorIso (pullbackUnitIso f) (pullbackUnitIso f) ≪≫
      moduleTensorUnit (O X)).isIso_hom
  exact (isIso_comp_right_iff (C := X.Modules) _ _).mp hi
end
end MaximalSeshadri.PullbackTensor
end
end
section -- MOD 155: OAI.AlgebraicGeometry.Seshadri.Cohomology.MixedLocalExtension
section
open AlgebraicGeometry CategoryTheory Opposite in open scoped AlgebraicGeometry in local instance {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) : Module Γ(X, U) (M.val.obj (op U)) := (M.val.obj (op U)).isModule
namespace MaximalSeshadri.TensorPure
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Geometry MaximalSeshadri.Frames
variable {X : Scheme.{0}}
public def tensorSection {M N : X.Modules} (s : O X ⟶ M) (t : O X ⟶ N) :
    O X ⟶ moduleTensor X M N :=
  (moduleTensorUnit (O X)).inv ≫ moduleTensorMap s t
lemma section_apply {M N : X.Modules} (s : O X ⟶ M) (t : O X ⟶ N) (U : X.Opens) :
    (tensorSection s t).app U (1 : Γ(X,U)) = pure M N U (s.app U (1 : Γ(X,U))) (t.app U (1 : Γ(X,U))) := by
  have h : (moduleTensorUnit (O X)).inv.app U (1 : Γ(X,U)) =
      pure (O X) (O X) U (1 : Γ(X,U)) (1 : Γ(X,U)) := by
    have he := unit_pure (O X) U (1 : Γ(X,U)) (1 : Γ(X,U))
    have he : (moduleTensorUnit (O X)).hom.app U (pure (O X) (O X) U (1 : Γ(X,U)) (1 : Γ(X,U))) = (1 : Γ(X,U)) := by
      exact he.trans (show (1 : Γ(X,U)) * 1 = 1 from one_mul _)
    have hi := congrArg ((moduleTensorUnit (O X)).inv.app U) he
    change ((moduleTensorUnit (O X)).hom ≫ (moduleTensorUnit (O X)).inv).app U
      (pure (O X) (O X) U (1 : Γ(X,U)) (1 : Γ(X,U))) = _ at hi
    rw [Iso.hom_inv_id] at hi
    exact hi.symm
  change (moduleTensorMap s t).app U ((moduleTensorUnit (O X)).inv.app U (1 : Γ(X,U))) = _
  rw [h]
  exact map_pure s t U (1 : Γ(X,U)) (1 : Γ(X,U))
end
end MaximalSeshadri.TensorPure
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Frames MaximalSeshadri.TensorPure
variable {X : Scheme.{0}}
theorem local_affine_mixed_extension (L M : LineBundle X) (U : X.Opens) [IsAffine U.toScheme]
    (e : L.sheaf.restrict U.ι ≅ O U.toScheme) (d : M.sheaf.restrict U.ι ≅ O U.toScheme)
    (s : O X ⟶ L.sheaf)
    (w : Γ(M.sheaf, U.ι ''ᵁ (U.toScheme.basicOpen (coefficient e (restrictSection U.ι s))))) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : O U.toScheme ⟶ (((L.pow n).tensor M).sheaf.restrict U.ι),
      let V := U.toScheme.basicOpen (coefficient e (restrictSection U.ι s))
      (((L.pow n).tensor M).sheaf).presheaf.map (homOfLE (U.ι_image_le V)).op
        (openSectionEquiv _ U t) =
      pure (L.pow n).sheaf M.sheaf (U.ι ''ᵁ V) ((powerSection s n).app (U.ι ''ᵁ V) (1 : Γ(X,U.ι ''ᵁ V))) w := by
  let V := U.toScheme.basicOpen (coefficient e (restrictSection U.ι s))
  let b : Γ(U.toScheme,V) := d.hom.app V w
  let f : Γ(V.toScheme,⊤) := V.topIso.inv b
  obtain ⟨N,hN⟩ := local_affine_power_extension U e s f
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨t,ht⟩ := hN n hn
  let q := TensorPure.tensorSection t d.inv ≫ (moduleTensorRestrict U (L.pow n).sheaf M.sheaf).inv
  refine ⟨q,?_⟩
  change (((L.pow n).tensor M).sheaf).presheaf.map (homOfLE (U.ι_image_le V)).op
    (openSectionEquiv _ U q) = _
  rw [openSectionEquiv_restrict_value (((L.pow n).tensor M).sheaf) U q V]
  have he : t.app V (1 : Γ(U.toScheme,V)) =
      V.topIso.hom f • (restrictSection U.ι (powerSection s n)).app V
        (1 : Γ(U.toScheme,V)) := by
    exact (openSectionEquiv_restrict t V).symm.trans
      ((congrArg (openSectionEquiv ((L.pow n).sheaf.restrict U.ι) V) ht).trans
        ((openSectionEquiv_scalar ((L.pow n).sheaf.restrict U.ι) V f
          (restrictSection V.ι (restrictSection U.ι (powerSection s n)))).trans
            (congrArg (fun sectionValue : Γ((L.pow n).sheaf.restrict U.ι,V) =>
              V.topIso.hom f • sectionValue)
                (openSectionEquiv_restrict (restrictSection U.ι (powerSection s n)) V))))
  have hf : V.topIso.hom f = b := Iso.inv_hom_id_apply _ _
  rw [hf] at he
  have hp : (restrictSection U.ι (powerSection s n)).app V (1 : Γ(U.toScheme,V)) =
      (powerSection s n).app (U.ι ''ᵁ V) (1 : Γ(X,U.ι ''ᵁ V)) := by
    change (powerSection s n).app (U.ι ''ᵁ V) ((U.ι.appIso V).inv (1 : Γ(U.toScheme,V))) = _
    rw [map_one]
  have he := he.trans (congrArg (fun z : Γ((L.pow n).sheaf.restrict U.ι, V) => (b : Γ(U.toScheme,V)) • z) hp)
  apply (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.toPresheaf U.toScheme).mapIso
      (moduleTensorRestrict U (L.pow n).sheaf M.sheaf)).app (op V)).hom).injective
  change (moduleTensorRestrict U (L.pow n).sheaf M.sheaf).hom.app V
      ((moduleTensorRestrict U (L.pow n).sheaf M.sheaf).inv.app V
        ((TensorPure.tensorSection t d.inv).app V (1 : Γ(U.toScheme,V)))) = _
  have hc : (moduleTensorRestrict U (L.pow n).sheaf M.sheaf).hom.app V
      ((moduleTensorRestrict U (L.pow n).sheaf M.sheaf).inv.app V
        ((TensorPure.tensorSection t d.inv).app V (1 : Γ(U.toScheme,V)))) = (TensorPure.tensorSection t d.inv).app V (1 : Γ(U.toScheme,V)) := by
    change ((moduleTensorRestrict U (L.pow n).sheaf M.sheaf).inv ≫
      (moduleTensorRestrict U (L.pow n).sheaf M.sheaf).hom).app V _ = _
    rw [Iso.inv_hom_id]
    rfl
  rw [hc,TensorPure.section_apply t d.inv V]
  refine (congrArg (fun z => pure ((L.pow n).sheaf.restrict U.ι) (M.sheaf.restrict U.ι) V
    z (d.inv.app V (1 : Γ(U.toScheme,V)))) he).trans ?_
  refine (pure_smul_left ((L.pow n).sheaf.restrict U.ι) (M.sheaf.restrict U.ι)
    V b _ _).trans ?_
  refine (pure_smul_right ((L.pow n).sheaf.restrict U.ι) (M.sheaf.restrict U.ι)
    V b _ _).symm.trans ?_
  have hd : b • d.inv.app V (1 : Γ(U.toScheme,V)) = w := by
    refine (d.inv.app_smul (U := V) (r := b) (x := (1 : Γ(U.toScheme,V)))).symm.trans ?_
    change d.inv.app V (b * 1 : Γ(U.toScheme,V)) = w
    rw [mul_one]
    change d.inv.app V (d.hom.app V w) = w
    change (d.hom ≫ d.inv).app V w = w
    rw [Iso.hom_inv_id]
    rfl
  refine (congrArg (fun sectionValue : Γ(M.sheaf.restrict U.ι,V) =>
    pure ((L.pow n).sheaf.restrict U.ι) (M.sheaf.restrict U.ι) V
      ((powerSection s n).app (U.ι ''ᵁ V) (1 : Γ(X,U.ι ''ᵁ V))) sectionValue) hd).trans ?_
  exact (restrict_pure U (L.pow n).sheaf M.sheaf V _ w).symm
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 156: OAI.AlgebraicGeometry.Seshadri.Cohomology.MixedGlobalExtension
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Frames MaximalSeshadri.TensorPure
variable {X : Scheme.{0}}
theorem LineBundle.finite_cover_mixed_extension [IsIntegral X] (L M : LineBundle X)
    {ι : Type*} [Fintype ι] [Nonempty ι] (U : ι → X.Opens)
    (hcover : (⊤ : X.Opens) ≤ iSup U)
    (haff : ∀ i, IsAffine (U i).toScheme) (hU : ∀ i, (U i : Set X).Nonempty)
    (e : ∀ i, L.sheaf.restrict (U i).ι ≅ O (U i).toScheme)
    (d : ∀ i, M.sheaf.restrict (U i).ι ≅ O (U i).toScheme)
    (s : O X ⟶ L.sheaf) (hD : (sectionOpen X s : Set X).Nonempty)
    (w : Γ(M.sheaf, sectionOpen X s)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : O X ⟶ ((L.pow n).tensor M).sheaf,
      t.app (sectionOpen X s) (1 : Γ(X,sectionOpen X s)) =
        pure (L.pow n).sheaf M.sheaf (sectionOpen X s)
          ((powerSection s n).app (sectionOpen X s) (1 : Γ(X,sectionOpen X s))) w := by
  classical
  let D := sectionOpen X s
  let V (i : ι) := (U i).toScheme.basicOpen (coefficient (e i) (restrictSection (U i).ι s))
  let W (i : ι) := (U i).ι ''ᵁ V i
  have hV (i : ι) : V i = (U i).ι ⁻¹ᵁ D := (preimage_isoOpen s (U i).ι (e i)).symm
  have hW_eq (i : ι) : W i = U i ⊓ D := by
    simp only [W,hV,Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι]
  have hWU (i : ι) : W i ≤ U i := (U i).ι_image_le (V i)
  have hWD (i : ι) : W i ≤ D := (hW_eq i).le.trans inf_le_right
  have hW (i : ι) : (W i : Set X).Nonempty := by
    rw [hW_eq]
    exact nonempty_preirreducible_inter (U i).isOpen D.isOpen (hU i) hD
  let wi (i : ι) : Γ(M.sheaf,W i) := M.sheaf.presheaf.map (homOfLE (hWD i)).op w
  have hh (i : ι) := @local_affine_mixed_extension X L M (U i) (haff i) (e i) (d i) s (wi i)
  choose N hN using hh
  refine ⟨Finset.univ.sup N, fun n hn => ?_⟩
  have hn' (i : ι) : N i ≤ n := (Finset.le_sup (f := N) (Finset.mem_univ i)).trans hn
  choose t ht using fun i => hN i n (hn' i)
  let P := ((L.pow n).tensor M)
  let target : Γ(P.sheaf,D) := pure (L.pow n).sheaf M.sheaf D
    ((powerSection s n).app D (1 : Γ(X,D))) w
  have heq (i : ι) : P.sheaf.presheaf.map (homOfLE (hWU i)).op
      (openSectionEquiv P.sheaf (U i) (t i)) =
      P.sheaf.presheaf.map (homOfLE (hWD i)).op target := by
    refine (ht i).trans ?_
    have hr := pure_restrict (L.pow n).sheaf M.sheaf (homOfLE (hWD i))
      ((powerSection s n).app D (1 : Γ(X,D))) w
    have hp := section_value_natural (powerSection s n) (homOfLE (hWD i))
    exact (congrArg (fun z => pure (L.pow n).sheaf M.sheaf (W i) z (wi i)) hp).symm.trans hr.symm
  obtain ⟨g,hg,-⟩ := P.glue_dense_subopens D U W hcover hWU hWD hW
    (fun i => openSectionEquiv P.sheaf (U i) (t i)) target heq
  refine ⟨(moduleSectionEquiv P.sheaf).symm g,?_⟩
  have H := section_value_natural ((moduleSectionEquiv P.sheaf).symm g)
    (homOfLE (show D ≤ ⊤ from le_top))
  have Htop : ((moduleSectionEquiv P.sheaf).symm g).app ⊤ (1 : Γ(X,⊤)) = g :=
    (moduleSectionEquiv P.sheaf).apply_symm_apply g
  rw [Htop] at H
  exact H.symm.trans hg.2
theorem LineBundle.mixed_extension [IsIntegral X] [CompactSpace X] (L M : LineBundle X)
    (s : O X ⟶ L.sheaf) (hD : (sectionOpen X s : Set X).Nonempty)
    (w : Γ(M.sheaf,sectionOpen X s)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : O X ⟶ ((L.pow n).tensor M).sheaf,
      t.app (sectionOpen X s) (1 : Γ(X,sectionOpen X s)) =
        pure (L.pow n).sheaf M.sheaf (sectionOpen X s)
          ((powerSection s n).app (sectionOpen X s) (1 : Γ(X,sectionOpen X s))) w := by
  classical
  choose U hUx he hd using common_affine_frames L M
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (U x).1 : X → Set X) (fun x => (U x).1.isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x,hUx x⟩)
  have hic (x : X) : ∃ i ∈ I, x ∈ (U i).1 := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hI (show x ∈ Set.univ from trivial))
    obtain ⟨hi,hx⟩ := Set.mem_iUnion.mp hi
    exact ⟨i,hi,hx⟩
  have : Nonempty I := by
    obtain ⟨x,-⟩ := hD
    obtain ⟨i,hi,-⟩ := hic x
    exact ⟨⟨i,hi⟩⟩
  exact L.finite_cover_mixed_extension M (fun i : I => (U i.val).1)
    (by intro x _; obtain ⟨i,hi,hx⟩ := hic x; exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩,hx⟩)
    (fun i => (U i.val).2) (fun i => ⟨i.val,hUx i.val⟩)
    (fun i => Classical.choice (he i.val)) (fun i => Classical.choice (hd i.val)) s hD w
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 157: OAI.AlgebraicGeometry.Seshadri.Sheaves.TensorAssocPure
section
namespace MaximalSeshadri.TensorPure
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MonoidalCategory
open MaximalSeshadri.Geometry MaximalSeshadri.Frames
variable {X : Scheme.{0}}
open AlgebraicGeometry CategoryTheory Opposite in open scoped AlgebraicGeometry in local instance {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) : Module Γ(X, U) (M.val.obj (op U)) := (M.val.obj (op U)).isModule
lemma assoc_pure (L M N : LineBundle X) (U : X.Opens)
    (l : Γ(L.sheaf,U)) (m : Γ(M.sheaf,U)) (n : Γ(N.sheaf,U)) :
    (lineTensorAssoc L M N).hom.val.app (op U)
      (pure (moduleTensor X L.sheaf M.sheaf) N.sheaf U (pure L.sheaf M.sheaf U l m) n) =
      pure L.sheaf (moduleTensor X M.sheaf N.sheaf) U l (pure M.sheaf N.sheaf U m n) := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  let P := L.sheaf.val ⊗ M.sheaf.val
  let Q := M.sheaf.val ⊗ N.sheaf.val
  let F := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let a := (lineTensorAssoc L M N)
  let v := ((adj X).unit.app (P ⊗ N.sheaf.val)).app (op U)
    ((l ⊗ₜ[Γ(X,U)] m) ⊗ₜ[Γ(X,U)] n)
  have hr : (sheafificationTensorRight P N).hom.val.app (op U) v =
      pure (moduleTensor X L.sheaf M.sheaf) N.sheaf U (pure L.sheaf M.sheaf U l m) n := by
    have h := (adj X).unit.naturality
      (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf)
        ((adj X).unit.app P) (𝟙 N.sheaf.val))
    exact (congrArg (fun q => q.app (op U) ((l ⊗ₜ[Γ(X,U)] m) ⊗ₜ[Γ(X,U)] n)) h).symm
  have ha : (F.map (α_ L.sheaf.val M.sheaf.val N.sheaf.val).hom).val.app (op U) v =
      ((adj X).unit.app (L.sheaf.val ⊗ Q)).app (op U)
        (l ⊗ₜ[Γ(X,U)] (m ⊗ₜ[Γ(X,U)] n)) := by
    have h := (adj X).unit.naturality (α_ L.sheaf.val M.sheaf.val N.sheaf.val).hom
    exact (congrArg (fun q => q.app (op U) ((l ⊗ₜ[Γ(X,U)] m) ⊗ₜ[Γ(X,U)] n)) h).symm
  have hl : (sheafificationTensorLeft Q L).hom.val.app (op U)
      (((adj X).unit.app (L.sheaf.val ⊗ Q)).app (op U)
        (l ⊗ₜ[Γ(X,U)] (m ⊗ₜ[Γ(X,U)] n))) =
      pure L.sheaf (moduleTensor X M.sheaf N.sheaf) U l (pure M.sheaf N.sheaf U m n) := by
    have h := (adj X).unit.naturality
      (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf)
        (𝟙 L.sheaf.val) ((adj X).unit.app Q))
    exact (congrArg (fun q => q.app (op U) (l ⊗ₜ[Γ(X,U)] (m ⊗ₜ[Γ(X,U)] n))) h).symm
  change a.hom.val.app (op U) _ = _
  have hc : a.hom.val.app (op U) ((sheafificationTensorRight P N).hom.val.app (op U) v) =
      (sheafificationTensorLeft Q L).hom.val.app (op U)
        ((F.map (α_ L.sheaf.val M.sheaf.val N.sheaf.val).hom).val.app (op U) v) := by
    have cancel := (sheafificationTensorRight P N).hom_inv_id_assoc
      (F.map (α_ L.sheaf.val M.sheaf.val N.sheaf.val).hom ≫
        (sheafificationTensorLeft Q L).hom)
    exact congrArg (fun morphism : F.obj (P ⊗ N.sheaf.val) ⟶
        moduleTensor X L.sheaf (moduleTensor X M.sheaf N.sheaf) =>
      morphism.val.app (op U) v) cancel
  exact (congrArg (a.hom.val.app (op U)) hr).symm.trans (hc.trans ((congrArg
    ((sheafificationTensorLeft Q L).hom.val.app (op U)) ha).trans hl))
lemma assoc_inv_pure (L M N : LineBundle X) (U : X.Opens)
    (l : Γ(L.sheaf,U)) (m : Γ(M.sheaf,U)) (n : Γ(N.sheaf,U)) :
    (lineTensorAssoc L M N).inv.app U
      (pure L.sheaf (moduleTensor X M.sheaf N.sheaf) U l (pure M.sheaf N.sheaf U m n)) =
      pure (moduleTensor X L.sheaf M.sheaf) N.sheaf U (pure L.sheaf M.sheaf U l m) n := by
  have h := congrArg ((lineTensorAssoc L M N).inv.app U) (assoc_pure L M N U l m n)
  have hc : (lineTensorAssoc L M N).inv.app U
      ((lineTensorAssoc L M N).hom.val.app (op U)
        (pure (moduleTensor X L.sheaf M.sheaf) N.sheaf U (pure L.sheaf M.sheaf U l m) n)) =
      pure (moduleTensor X L.sheaf M.sheaf) N.sheaf U (pure L.sheaf M.sheaf U l m) n := by
    change ((lineTensorAssoc L M N).hom ≫ (lineTensorAssoc L M N).inv).app U _ = _
    rw [Iso.hom_inv_id]
    rfl
  exact h.symm.trans hc
end
end MaximalSeshadri.TensorPure
end
end
section -- MOD 158: OAI.AlgebraicGeometry.Seshadri.Sheaves.RestrictTensorMap
section
namespace MaximalSeshadri.TensorPure
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Geometry
variable {X : Scheme.{0}}
lemma restrict_pure_inv (U : X.Opens) (M N : X.Modules) (V : U.toScheme.Opens)
    (m : M.val.obj (op (U.ι ''ᵁ V))) (n : N.val.obj (op (U.ι ''ᵁ V))) :
    (moduleTensorRestrict U M N).inv.app V (pure (M.restrict U.ι) (N.restrict U.ι) V m n) =
      pure M N (U.ι ''ᵁ V) m n := by
  have h := congrArg (fun t => (moduleTensorRestrict U M N).inv.app V t)
    (restrict_pure U M N V m n).symm
  refine h.trans ?_
  exact congrArg (fun q => q.app V (pure M N (U.ι ''ᵁ V) m n))
    (moduleTensorRestrict U M N).hom_inv_id
lemma restrict_hom_ext (U : X.Opens) {M N : X.Modules} {P : U.toScheme.Modules}
    {f g : (moduleTensor X M N).restrict U.ι ⟶ P}
    (h : ∀ (V : U.toScheme.Opens) (m : M.val.obj (op (U.ι ''ᵁ V)))
      (n : N.val.obj (op (U.ι ''ᵁ V))), f.app V (pure M N (U.ι ''ᵁ V) m n) =
      g.app V (pure M N (U.ι ''ᵁ V) m n)) : f = g := by
  apply (cancel_epi (moduleTensorRestrict U M N).inv).mp
  apply hom_ext (M := M.restrict U.ι) (N := N.restrict U.ι)
  intro V m n
  change f.app V ((moduleTensorRestrict U M N).inv.app V (pure _ _ V m n)) =
    g.app V ((moduleTensorRestrict U M N).inv.app V (pure _ _ V m n))
  exact (congrArg (fun x => f.app V x) (restrict_pure_inv U M N V m n)).trans
    ((h V m n).trans (congrArg (fun x => g.app V x) (restrict_pure_inv U M N V m n)).symm)
lemma restrict_map (U : X.Opens) {M N P Q : X.Modules}
    (a : M ⟶ P) (b : N ⟶ Q) :
    (Scheme.Modules.restrictFunctor U.ι).map (moduleTensorMap a b) ≫
      (moduleTensorRestrict U P Q).hom =
    (moduleTensorRestrict U M N).hom ≫
      moduleTensorMap ((Scheme.Modules.restrictFunctor U.ι).map a)
        ((Scheme.Modules.restrictFunctor U.ι).map b) := by
  apply restrict_hom_ext U
  intro V m n
  change (moduleTensorRestrict U P Q).hom.app V
    ((moduleTensorMap a b).app (U.ι ''ᵁ V) (pure M N (U.ι ''ᵁ V) m n)) =
    (moduleTensorMap _ _).app V ((moduleTensorRestrict U M N).hom.app V
      (pure M N (U.ι ''ᵁ V) m n))
  exact (congrArg (fun x => (moduleTensorRestrict U P Q).hom.app V x)
    (map_pure a b (U.ι ''ᵁ V) m n)).trans
    ((restrict_pure U P Q V (a.app (U.ι ''ᵁ V) m) (b.app (U.ι ''ᵁ V) n)).trans
      ((map_pure ((Scheme.Modules.restrictFunctor U.ι).map a)
        ((Scheme.Modules.restrictFunctor U.ι).map b) V m n).symm.trans
        (congrArg (fun x => (moduleTensorMap ((Scheme.Modules.restrictFunctor U.ι).map a)
          ((Scheme.Modules.restrictFunctor U.ι).map b)).app V x)
          (restrict_pure U M N V m n)).symm))
end
end MaximalSeshadri.TensorPure
end
end
section -- MOD 159: OAI.AlgebraicGeometry.Seshadri.Sheaves.TensorOpenSection
section
namespace MaximalSeshadri.TensorPure
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Geometry MaximalSeshadri.Frames
variable {X : Scheme.{0}}
lemma openSection_tensor (M N : X.Modules) (U : X.Opens)
    (s : O U.toScheme ⟶ M.restrict U.ι) (t : O U.toScheme ⟶ N.restrict U.ι) :
    openSectionEquiv (moduleTensor X M N) U
      (tensorSection s t ≫ (moduleTensorRestrict U M N).inv) =
    pure M N U (openSectionEquiv M U s) (openSectionEquiv N U t) := by
  change (moduleTensor X M N).presheaf.map (eqToHom U.ι_image_top.symm).op
    ((moduleTensorRestrict U M N).inv.app ⊤ ((tensorSection s t).app ⊤ (1 : Γ(U.toScheme,⊤)))) = _
  have h := (congrArg ((moduleTensorRestrict U M N).inv.app ⊤)
    (section_apply s t ⊤)).trans (restrict_pure_inv U M N ⊤ _ _)
  exact (congrArg ((moduleTensor X M N).presheaf.map (eqToHom U.ι_image_top.symm).op) h).trans
    (pure_restrict M N (eqToHom U.ι_image_top.symm) _ _)
public instance tensorSection_isIso {M N : X.Modules} (s : O X ⟶ M) (t : O X ⟶ N)
    [IsIso s] [IsIso t] : IsIso (tensorSection s t) := by
  let unitIso : moduleTensor X (O X) (O X) ≅ O X := moduleTensorUnit (O X)
  let tensorMap : moduleTensor X (O X) (O X) ⟶ moduleTensor X M N :=
    moduleTensorMap s t
  have : IsIso tensorMap := moduleTensorMap_isIso (X := X) s t
  change IsIso (unitIso.inv ≫ tensorMap)
  infer_instance
lemma mixed_value_restrict {M N : X.Modules} (U : X.Opens) (a : O X ⟶ M)
    (b : O U.toScheme ⟶ N.restrict U.ι) (t : O X ⟶ moduleTensor X M N)
    (ht : t.app U (1 : Γ(X,U)) = pure M N U (a.app U (1 : Γ(X,U))) (openSectionEquiv N U b)) :
    restrictSection U.ι t = tensorSection (restrictSection U.ι a) b ≫ (moduleTensorRestrict U M N).inv := by
  apply (openSectionEquiv (moduleTensor X M N) U).injective
  rw [openSectionEquiv_restrict,openSection_tensor,openSectionEquiv_restrict]
  exact ht
lemma mixed_value_open {M N : X.Modules} (U : X.Opens) (a : O X ⟶ M)
    (b : O U.toScheme ⟶ N.restrict U.ι) [IsIso (restrictSection U.ι a)] [IsIso b]
    (t : O X ⟶ moduleTensor X M N)
    (ht : t.app U (1 : Γ(X,U)) = pure M N U (a.app U (1 : Γ(X,U))) (openSectionEquiv N U b)) :
    U ≤ SectionOpens.isoOpen t := by
  have hi : IsIso (restrictSection U.ι t) := by
    rw [mixed_value_restrict U a b t ht]
    infer_instance
  intro x hx
  apply (SectionOpens.mem_isoOpen_iff t x).mpr
  refine ⟨U,hx,?_⟩
  let unitIso : (Scheme.Modules.restrictFunctor U.ι).obj (O X) ≅ O U.toScheme :=
    Scheme.Modules.restrictUnitIso U.ι
  exact (isIso_comp_left_iff unitIso.inv
    ((Scheme.Modules.restrictFunctor U.ι).map t)).mp hi
end
end MaximalSeshadri.TensorPure
end
end
section -- MOD 160: OAI.AlgebraicGeometry.Seshadri.Sheaves.TensorPowerPure
section
namespace MaximalSeshadri.TensorPure
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Geometry MaximalSeshadri.Frames
variable {X : Scheme.{0}}
lemma unit_inv_apply (M : X.Modules) (U : X.Opens) (m : Γ(M,U)) :
    (moduleTensorUnit M).inv.app U m = pure (O X) M U (1 : Γ(X,U)) m := by
  have h := congrArg ((moduleTensorUnit M).inv.app U) (unit_pure M U (1 : Γ(X,U)) m)
  have hc : (moduleTensorUnit M).inv.app U
      ((moduleTensorUnit M).hom.app U (pure (O X) M U (1 : Γ(X,U)) m)) =
      pure (O X) M U (1 : Γ(X,U)) m := by
    change ((moduleTensorUnit M).hom ≫ (moduleTensorUnit M).inv).app U _ = _
    rw [Iso.hom_inv_id]
    rfl
  exact (congrArg ((moduleTensorUnit M).inv.app U) (one_smul Γ(X,U) m)).symm.trans (h.symm.trans hc)
lemma power_succ_apply {M : X.Modules} (s : O X ⟶ M) (n : ℕ) (U : X.Opens) :
    (powerSection s (n+1)).app U (1 : Γ(X,U)) =
      pure M (modulePow X M n) U (s.app U (1 : Γ(X,U)))
        ((powerSection s n).app U (1 : Γ(X,U))) := by
  change (moduleTensorMap s (modulePowMap s n)).app U
    ((moduleTensorUnit (modulePow X (O X) n)).inv.app U
      ((unitPowerIso n).inv.app U (1 : Γ(X,U)))) = _
  exact (congrArg ((moduleTensorMap s (modulePowMap s n)).app U)
    (unit_inv_apply _ U _)).trans (map_pure _ _ U _ _)
end
end MaximalSeshadri.TensorPure
end
end
section -- MOD 161: OAI.AlgebraicGeometry.Seshadri.Sheaves.TensorFramePure
section
namespace MaximalSeshadri.TensorPure
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Geometry MaximalSeshadri.Frames
variable {X : Scheme.{0}}
lemma framed_pure {M N : X.Modules} (e : M ≅ O X) (d : N ≅ O X) (U : X.Opens)
    (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    (moduleTensorIso e d ≪≫ moduleTensorUnit (O X)).hom.app U (pure M N U m n) =
      (show Γ(X,U) from e.hom.app U m) * (show Γ(X,U) from d.hom.app U n) := by
  change (moduleTensorUnit (O X)).hom.app U ((moduleTensorMap e.hom d.hom).app U
    (pure M N U m n)) = _
  exact (congrArg (fun tensorSection => (moduleTensorUnit (O X)).hom.app U tensorSection)
    (map_pure e.hom d.hom U m n)).trans
      (unit_pure (O X) U (e.hom.app U m) (d.hom.app U n))
lemma local_framed_pure (L M : LineBundle X) (U : X.Opens)
    (e : L.sheaf.restrict U.ι ≅ O U.toScheme) (d : M.sheaf.restrict U.ι ≅ O U.toScheme)
    (V : U.toScheme.Opens) (m : L.sheaf.val.obj (op (U.ι ''ᵁ V)))
    (n : M.sheaf.val.obj (op (U.ι ''ᵁ V))) :
    (tensorFrame L M U e d).hom.app V (pure L.sheaf M.sheaf (U.ι ''ᵁ V) m n) =
      (show Γ(U.toScheme,V) from e.hom.app V m) * (show Γ(U.toScheme,V) from d.hom.app V n) := by
  change (moduleTensorIso e d ≪≫ moduleTensorUnit (O U.toScheme)).hom.app V
    ((moduleTensorRestrict U L.sheaf M.sheaf).hom.app V
      (pure L.sheaf M.sheaf (U.ι ''ᵁ V) m n)) = _
  exact (congrArg (fun tensorSection =>
    (moduleTensorIso e d ≪≫ moduleTensorUnit (O U.toScheme)).hom.app V tensorSection)
    (restrict_pure U L.sheaf M.sheaf V m n)).trans (framed_pure e d V m n)
end
end MaximalSeshadri.TensorPure
end
end
section -- MOD 162: OAI.AlgebraicGeometry.Seshadri.Sheaves.TensorSectionOpen
section
namespace MaximalSeshadri.TensorPure
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Geometry MaximalSeshadri.Frames MaximalSeshadri.SectionOpens
variable {X : Scheme.{0}}
lemma local_section_coefficient (L M : LineBundle X) (U : X.Opens)
    (e : L.sheaf.restrict U.ι ≅ O U.toScheme) (d : M.sheaf.restrict U.ι ≅ O U.toScheme)
    (s : O X ⟶ L.sheaf) (t : O X ⟶ M.sheaf) :
    coefficient (tensorFrame L M U e d) (restrictSection U.ι (tensorSection s t)) =
      coefficient e (restrictSection U.ι s) * coefficient d (restrictSection U.ι t) := by
  change (tensorFrame L M U e d).hom.app ⊤
    ((tensorSection s t).app (U.ι ''ᵁ ⊤) ((U.ι.appIso ⊤).inv (1 : Γ(U.toScheme,⊤)))) =
    (show Γ(U.toScheme,⊤) from e.hom.app ⊤ (s.app (U.ι ''ᵁ ⊤)
      ((U.ι.appIso ⊤).inv (1 : Γ(U.toScheme,⊤))))) *
    (show Γ(U.toScheme,⊤) from d.hom.app ⊤ (t.app (U.ι ''ᵁ ⊤)
      ((U.ι.appIso ⊤).inv (1 : Γ(U.toScheme,⊤)))))
  rw [map_one]
  exact (congrArg (fun value => (tensorFrame L M U e d).hom.app ⊤ value)
    (section_apply s t _)).trans
    (local_framed_pure L M U e d ⊤ _ _)
lemma section_open (L M : LineBundle X) (s : O X ⟶ L.sheaf) (t : O X ⟶ M.sheaf) :
    isoOpen (tensorSection s t) = isoOpen s ⊓ isoOpen t := by
  apply SetLike.coe_injective
  ext x
  obtain ⟨U,hx,⟨e⟩,⟨d⟩⟩ := common_affine_frames L M x
  have h : U.1.ι ⁻¹ᵁ isoOpen (tensorSection s t) =
      U.1.ι ⁻¹ᵁ (isoOpen s ⊓ isoOpen t) := by
    refine (preimage_isoOpen (tensorSection s t) U.1.ι (tensorFrame L M U.1 e d)).trans ?_
    refine (congrArg (fun value : Γ(U.1.toScheme,⊤) => U.1.toScheme.basicOpen value)
      (local_section_coefficient L M U.1 e d s t)).trans ?_
    rw [Scheme.basicOpen_mul]
    change _ = (U.1.ι ⁻¹ᵁ isoOpen s) ⊓ (U.1.ι ⁻¹ᵁ isoOpen t)
    exact congrArg₂ (fun left right : U.1.toScheme.Opens => left ⊓ right)
      (preimage_isoOpen s U.1.ι e).symm (preimage_isoOpen t U.1.ι d).symm
  exact SetLike.ext_iff.mp h ⟨x,hx⟩
end
end MaximalSeshadri.TensorPure
end
end
section -- MOD 163: OAI.AlgebraicGeometry.Seshadri.Cohomology.MixedDivisibleExtension
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Frames MaximalSeshadri.TensorPure
variable {X : Scheme.{0}}
theorem LineBundle.divisible_mixed_extension [IsIntegral X] [CompactSpace X] (L M : LineBundle X)
    (s : O X ⟶ L.sheaf) (hD : (sectionOpen X s : Set X).Nonempty)
    (w : Γ(M.sheaf,sectionOpen X s)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : O X ⟶ ((L.pow (n+1)).tensor M).sheaf,
      sectionOpen X t ≤ sectionOpen X s ∧
      t.app (sectionOpen X s) (1 : Γ(X,sectionOpen X s)) =
        pure (L.pow (n+1)).sheaf M.sheaf (sectionOpen X s)
          ((powerSection s (n+1)).app (sectionOpen X s) (1 : Γ(X,sectionOpen X s))) w := by
  obtain ⟨N,hN⟩ := L.mixed_extension M s hD w
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨t,ht⟩ := hN n hn
  let q : O X ⟶ ((L.pow (n+1)).tensor M).sheaf :=
    tensorSection s t ≫ (lineTensorAssoc L (L.pow n) M).inv
  refine ⟨q,?_,?_⟩
  · change SectionOpens.isoOpen (tensorSection s t ≫ (lineTensorAssoc L (L.pow n) M).symm.hom) ≤ _
    exact (SectionOpens.isoOpen_postcomp (tensorSection s t)
      (lineTensorAssoc L (L.pow n) M).symm).le.trans
      ((section_open L ((L.pow n).tensor M) s t).le.trans inf_le_left)
  · let D := sectionOpen X s
    change (lineTensorAssoc L (L.pow n) M).inv.app D ((tensorSection s t).app D (1 : Γ(X,D))) = _
    have h := (section_apply s t D).trans
      (congrArg (pure L.sheaf ((L.pow n).tensor M).sheaf D (s.app D (1 : Γ(X,D)))) ht)
    exact (congrArg (fun sectionValue =>
      (lineTensorAssoc L (L.pow n) M).inv.app D sectionValue) h).trans
      ((assoc_inv_pure L (L.pow n) M D _ _ w).trans
       (congrArg (fun z => pure (L.pow (n+1)).sheaf M.sheaf D z w) (power_succ_apply s n D).symm))
theorem LineBundle.mixed_frame_extension [IsIntegral X] [CompactSpace X] (L M : LineBundle X)
    (s : O X ⟶ L.sheaf) (hD : (sectionOpen X s : Set X).Nonempty)
    (e : M.sheaf.restrict (sectionOpen X s).ι ≅ O (sectionOpen X s).toScheme) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : O X ⟶ ((L.pow (n+1)).tensor M).sheaf,
      sectionOpen X t = sectionOpen X s ∧
      t.app (sectionOpen X s) (1 : Γ(X,sectionOpen X s)) =
        pure (L.pow (n+1)).sheaf M.sheaf (sectionOpen X s)
          ((powerSection s (n+1)).app (sectionOpen X s) (1 : Γ(X,sectionOpen X s)))
          (openSectionEquiv M.sheaf (sectionOpen X s) e.inv) := by
  obtain ⟨N,hN⟩ := L.divisible_mixed_extension M s hD
    (openSectionEquiv M.sheaf (sectionOpen X s) e.inv)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨t,ht,hv⟩ := hN n hn
  refine ⟨t,le_antisymm ht ?_,hv⟩
  have hi : IsIso (restrictSection (sectionOpen X s).ι (powerSection s (n+1))) := by
    have hs := L.sectionOpen_power s (by omega : 0 < n+1)
    exact isIso_restricted_section _ _ hs
  exact mixed_value_open (sectionOpen X s) (powerSection s (n+1)) e.inv t hv
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 164: OAI.AlgebraicGeometry.Seshadri.Divisors.MixedSectionOpen
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.TensorPure MaximalSeshadri.SectionOpens
variable {X : Scheme.{0}}
theorem LineBundle.mixed_section_open_extension [IsIntegral X] [CompactSpace X]
    (L M : LineBundle X) (s : O X ⟶ L.sheaf)
    (hne : (sectionOpen X s : Set X).Nonempty)
    (w : O (sectionOpen X s).toScheme ⟶ M.sheaf.restrict (sectionOpen X s).ι) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : O X ⟶ ((L.pow (n+1)).tensor M).sheaf,
      sectionOpen X t = (sectionOpen X s).ι ''ᵁ isoOpen w := by
  let U := sectionOpen X s
  obtain ⟨N,hN⟩ := L.divisible_mixed_extension M s hne (openSectionEquiv M.sheaf U w)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨t,ht,hv⟩ := hN n hn
  have hi : IsIso (restrictSection U.ι (powerSection s (n+1))) :=
    isIso_restricted_section _ _ (L.sectionOpen_power s (by omega))
  have hpre : U.ι ⁻¹ᵁ isoOpen t = isoOpen w := by
    rw [← isoOpen_restrictSection]
    have hval := mixed_value_restrict U (powerSection s (n+1)) w t hv
    have hpost := isoOpen_postcomp (tensorSection (restrictSection U.ι (powerSection s (n+1))) w)
      (moduleTensorRestrict U (L.pow (n+1)).sheaf M.sheaf).symm
    have hopen := section_open ((L.pow (n+1)).restrict U.ι) (M.restrict U.ι)
      (restrictSection U.ι (powerSection s (n+1))) w
    refine (congrArg isoOpen hval).trans (hpost.trans (hopen.trans ?_))
    have he : isoOpen (restrictSection U.ι (powerSection s (n+1))) = ⊤ := by
      apply top_unique
      intro x _
      apply (mem_isoOpen_iff _ x).mpr
      exact ⟨⊤, trivial, by infer_instance⟩
    exact (congrArg (fun sectionDomain : U.toScheme.Opens => sectionDomain ⊓ isoOpen w)
      he).trans (top_inf_eq _)
  refine ⟨t,?_⟩
  change isoOpen t = _
  rw [← hpre,Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι]
  exact (inf_eq_right.mpr ht).symm
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 165: OAI.AlgebraicGeometry.Seshadri.Sheaves.AmpleFramedCover
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Frames MaximalSeshadri.Projective
variable {X : Scheme.{0}}
theorem LineBundle.ample_framed_cover [CompactSpace X] (L M : LineBundle X)
    (hL : L.IsAmple) (a : ℕ) (ha : 0 < a) :
    ∃ d : ℕ, 0 < d ∧ a ∣ d ∧ ∃ ι : Type, ∃ _ : Fintype ι,
      ∃ s : ι → GlobalSections X (L.pow d).sheaf,
        (⨆ i, sectionOpen X (s i)) = ⊤ ∧
        (∀ i, IsAffineOpen (sectionOpen X (s i))) ∧
        (∀ i, (sectionOpen X (s i) : Set X).Nonempty) ∧
        (∀ i, Nonempty (M.sheaf.restrict (sectionOpen X (s i)).ι ≅ O (sectionOpen X (s i)).toScheme)) := by
  classical
  choose V hV e using M.locallyRankOne
  have hh (x : X) := hL x (V x) (hV x)
  choose d hd s hs hsub haff using hh
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (sectionOpen X (s x) : Set X)) (fun x => (sectionOpen X (s x)).isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x,hs x⟩)
  obtain ⟨n,hn,t,ht⟩ := L.common_degree (fun i : I => d i.val)
    (fun i => hd i.val) (fun i => s i.val)
  let f := linePowerMul L n a
  let q (i : I) : GlobalSections X (L.pow (n*a)).sheaf :=
    powerSection (t i) a ≫ f.hom
  have hq (i : I) : sectionOpen X (q i) = sectionOpen X (s i.val) := by
    change SectionOpens.isoOpen (powerSection (t i) a ≫ f.hom) = _
    exact (SectionOpens.isoOpen_postcomp (powerSection (t i) a) f).trans
      (((L.pow n).sectionOpen_power (t i) ha).trans (ht i))
  refine ⟨n*a,Nat.mul_pos hn ha,dvd_mul_left a n,I,inferInstance,q,?_,?_,?_,?_⟩
  · apply top_unique
    intro x _
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hI (show x ∈ Set.univ from trivial))
    obtain ⟨hi,hx⟩ := Set.mem_iUnion.mp hi
    refine Opens.mem_iSup.mpr ⟨⟨i,hi⟩,?_⟩
    rw [hq]
    exact hx
  · intro i
    rw [hq]
    exact haff i.val
  · intro i
    rw [hq]
    exact ⟨i.val,hs i.val⟩
  · intro i
    exact ⟨frameOnSmaller (Classical.choice (e i.val)) (sectionOpen X (q i)) ((hq i).le.trans (hsub i.val))⟩
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 166: OAI.AlgebraicGeometry.Seshadri.Geometry.AmpleFromCover
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective MaximalSeshadri.TensorPure
variable {X : Scheme.{0}}
theorem LineBundle.section_basicOpen [IsIntegral X] [CompactSpace X]
    (L : LineBundle X) (s : O X ⟶ L.sheaf)
    (hne : (sectionOpen X s : Set X).Nonempty) (f : Γ(X,sectionOpen X s)) :
    ∃ n : ℕ, 0 < n ∧ ∃ t : O X ⟶ (L.pow n).sheaf,
      sectionOpen X t = X.basicOpen f := by
  let U := sectionOpen X s
  obtain ⟨N,hN⟩ := L.power_extension_ratio s hne (U.topIso.inv f)
  let n := max N 1
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0<1) (le_max_right N 1)
  obtain ⟨t,ht⟩ := hN n (le_max_left N 1)
  let q := tensorSection s t
  have hsub : SectionOpens.isoOpen q ≤ U := by
    exact (section_open L (L.pow n) s t).le.trans inf_le_left
  have hi : IsIso (restrictSection U.ι (powerSection s n)) :=
    isIso_restricted_section _ _ (L.sectionOpen_power s hn)
  let e : (L.pow n).sheaf.restrict U.ι ≅ O U.toScheme :=
    (asIso (restrictSection U.ι (powerSection s n))).symm
  have hcoef : coefficient e (restrictSection U.ι t) = U.topIso.inv f := by
    apply coefficient_ratio e (powerSection s n) t
    · exact coefficient_frame e
    · exact ht
  let sectionTrivialization : L.sheaf.restrict U.ι ≅ O U.toScheme := sectionFrame s
  have hnorm : coefficient sectionTrivialization (restrictSection U.ι s) = 1 :=
    sectionFrame_normalized s
  have hpre : U.ι ⁻¹ᵁ SectionOpens.isoOpen q = U.toScheme.basicOpen (U.topIso.inv f) := by
    refine (preimage_isoOpen q U.ι (tensorFrame L (L.pow n) U sectionTrivialization e)).trans ?_
    exact congrArg (fun value : Γ(U.toScheme,⊤) => U.toScheme.basicOpen value)
      ((local_section_coefficient L (L.pow n) U sectionTrivialization e s t).trans
        (by rw [hnorm,hcoef,one_mul]))
  refine ⟨n+1,by omega,q,?_⟩
  change SectionOpens.isoOpen q = _
  calc
    _ = U.ι ''ᵁ (U.ι ⁻¹ᵁ SectionOpens.isoOpen q) := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι,inf_eq_right.mpr hsub]
    _ = _ := by rw [hpre,U.ι_image_basicOpen_topIso_inv]
theorem LineBundle.ample_of_affine_section_cover [IsIntegral X] [CompactSpace X]
    (L : LineBundle X) {ι : Type*} (s : ι → (O X ⟶ L.sheaf))
    (hc : (⨆ i, sectionOpen X (s i)) = ⊤)
    (ha : ∀ i, IsAffineOpen (sectionOpen X (s i))) : L.IsAmple := by
  intro x V hx
  have hc' : x ∈ ⨆ i, sectionOpen X (s i) := by rw [hc]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hc'
  obtain ⟨f,hf,hxf⟩ := (ha i).exists_basicOpen_le ⟨x,hx⟩ hi
  obtain ⟨n,hn,t,ht⟩ := L.section_basicOpen (s i) ⟨x,hi⟩ f
  exact ⟨n,hn,t,ht.symm ▸ hxf,ht.le.trans hf,ht.symm ▸ (ha i).basicOpen f⟩
theorem LineBundle.exists_ample_twist [IsIntegral X] [CompactSpace X]
    (L M : LineBundle X) (hL : L.IsAmple) :
    ∃ d : ℕ, 0 < d ∧ ((L.pow d).tensor M).IsAmple := by
  classical
  obtain ⟨a,ha,-,ι,hi,s,hs,hsa,hsn,he⟩ := L.ample_framed_cover M hL 1 (by decide)
  choose N hN using fun i => (L.pow a).mixed_frame_extension M (s i) (hsn i)
    (Classical.choice (he i))
  let n := Finset.univ.sup N
  choose t ht hval using fun i => hN i n (Finset.le_sup (Finset.mem_univ i))
  let e : (((L.pow a).pow (n+1)).tensor M).sheaf ≅ ((L.pow (a*(n+1))).tensor M).sheaf :=
    moduleTensorIso (linePowerMul L a (n+1)) (Iso.refl M.sheaf)
  let q (i : ι) : O X ⟶ ((L.pow (a*(n+1))).tensor M).sheaf := t i ≫ e.hom
  have hq (i : ι) : sectionOpen X (q i) = sectionOpen X (s i) := by
    exact (SectionOpens.isoOpen_postcomp (t i) e).trans (ht i)
  refine ⟨a*(n+1),Nat.mul_pos ha (by omega),
    ((L.pow (a*(n+1))).tensor M).ample_of_affine_section_cover q ?_ ?_⟩
  · simpa only [hq] using hs
  · intro i
    rw [hq]
    exact hsa i
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 167: OAI.AlgebraicGeometry.Seshadri.Intersection.CurveDegreePositive
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MaximalSeshadri.Projective MaximalSeshadri.Frames MaximalSeshadri.SectionOpens
variable {X : Scheme.{0}}
lemma flasque_zero_of_global_subsingleton (M : X.Modules)
    [TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)]
    [Subsingleton Γ(M,⊤)] : IsZero M := by
  apply (IsZero.iff_id_eq_zero _).mpr
  ext U x
  have hs : Function.Surjective (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) :=
    (AddCommGrpCat.epi_iff_surjective _).mp
      (TopCat.Presheaf.IsFlasque.epi
        (F := ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).obj)
        (homOfLE (le_top : U ≤ ⊤)).op)
  let : Subsingleton Γ(M,U) := ⟨fun x y => by
    obtain ⟨a,rfl⟩ := hs x
    obtain ⟨b,rfl⟩ := hs y
    exact congrArg _ (Subsingleton.elim a b)⟩
  exact Subsingleton.elim _ _
variable [IsIntegral X] [IsNoetherian X]
variable {σ : Type} [Fintype σ]
variable (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {A : X.Modules}
    (a : σ → (O X ⟶ A)) (ha : (⨆ i, isoOpen (a i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (baseScalars p) a ha)]
include hd a ha
theorem projective_section_positive_degree (L : LineBundle X)
    (s : O X ⟶ L.sheaf) (hs : s ≠ 0) (hz : isoOpen s ≠ ⊤) :
    0 < eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (O X) := by
  let := Module.compHom Γ(cokernel s,⊤) (baseScalars p)
  let := Module.compHom (cohomology (cokernel s) 0) (baseScalars p)
  let := projective_section_cokernel_finite p hd a ha L s hs 0
  let : Module.Finite ℂ Γ(cokernel s,⊤) :=
    Module.Finite.of_surjective (cohomologyZeroSections p (cokernel s)).toLinearMap
      (cohomologyZeroSections p (cokernel s)).surjective
  rw [projective_section_euler_difference p hd a ha L s hs]
  have ht : Nontrivial Γ(cokernel s,⊤) := by
    by_contra hn
    let : Subsingleton Γ(cokernel s,⊤) := not_nontrivial_iff_subsingleton.mp hn
    have hzero := @flasque_zero_of_global_subsingleton X (cokernel s)
      (L.cokernel_flasque hd.le s hs) inferInstance
    let := CategoryTheory.Preadditive.epi_of_isZero_cokernel s hzero
    let : Mono s := L.mono_section s hs
    let : IsIso s := isIso_of_mono_of_epi s
    apply hz
    apply top_unique
    intro x _
    exact (mem_isoOpen_iff s x).mpr ⟨⊤,trivial,inferInstance⟩
  let := ht
  exact_mod_cast Module.finrank_pos
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 168: OAI.AlgebraicGeometry.Seshadri.Cohomology.CohomologyIso
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry
variable {X : Scheme.{0}}
public def cohomologyIso (f : X ⟶ Spec (CommRingCat.of ℂ))
    {M N : X.Modules} (e : M ≅ N) (n : ℕ) :
    let _ := Module.compHom (cohomology M n) (baseScalars f)
    let _ := Module.compHom (cohomology N n) (baseScalars f)
    cohomology M n ≃ₗ[ℂ] cohomology N n := by
  dsimp only
  letI := Module.compHom (cohomology M n) (baseScalars f)
  letI := Module.compHom (cohomology N n) (baseScalars f)
  let g := (Ext.mk₀ e.hom).postcompOfLinear Γ(X,⊤) (structureSheaf X) (add_zero n)
  let h := (Ext.mk₀ e.inv).postcompOfLinear Γ(X,⊤) (structureSheaf X) (add_zero n)
  refine
    { toFun := g
      invFun := h
      map_add' := g.map_add
      map_smul' := fun r x => g.map_smul (baseScalars f r) x
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    change (x.comp (Ext.mk₀ e.hom) (add_zero n)).comp (Ext.mk₀ e.inv) (add_zero n) = x
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      e.hom_inv_id, Ext.comp_mk₀_id]
  · intro x
    change (x.comp (Ext.mk₀ e.inv) (add_zero n)).comp (Ext.mk₀ e.hom) (add_zero n) = x
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      e.inv_hom_id, Ext.comp_mk₀_id]
lemma eulerCharacteristic_iso (f : X ⟶ Spec (CommRingCat.of ℂ))
    {M N : X.Modules} (e : M ≅ N) (d : ℕ) :
    eulerCharacteristic f d M = eulerCharacteristic f d N := by
  apply Finset.sum_congr rfl
  intro n _
  congr 2
  let := Module.compHom (cohomology M n) (baseScalars f)
  let := Module.compHom (cohomology N n) (baseScalars f)
  exact (cohomologyIso f e n).finrank_eq
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 169: OAI.AlgebraicGeometry.Seshadri.Sheaves.TensorCurveEuler
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.SectionOpens MaximalSeshadri.Projective
variable {X : Scheme.{0}}
lemma tensor_multiply_isoOpen (L M : LineBundle X) (s : O X ⟶ L.sheaf) :
    isoOpen (sectionMultiply L M s) = isoOpen s := by
  apply SetLike.coe_injective
  ext x
  obtain ⟨U,hx,⟨e⟩,⟨f⟩⟩ := common_affine_frames L M x
  have h : U.1.ι ⁻¹ᵁ isoOpen (sectionMultiply L M s) = U.1.ι ⁻¹ᵁ isoOpen s := by
    let restrictedMultiply : M.sheaf.restrict U.1.ι ⟶
        (L.tensor M).sheaf.restrict U.1.ι :=
      (Scheme.Modules.restrictFunctor U.1.ι).map (sectionMultiply L M s)
    let tensorTrivialization : (L.tensor M).sheaf.restrict U.1.ι ≅ O U.1.toScheme :=
      tensorFrame L M U.1 e f
    calc
      _ = isoOpen restrictedMultiply := (isoOpen_restrict (sectionMultiply L M s) U.1.ι).symm
      _ = isoOpen (restrictedMultiply ≫ tensorTrivialization.hom) :=
        (isoOpen_postcomp restrictedMultiply tensorTrivialization).symm
      _ = isoOpen (f.inv ≫ restrictedMultiply ≫ tensorTrivialization.hom) :=
        (isoOpen_precomp f.symm (restrictedMultiply ≫ tensorTrivialization.hom)).symm
      _ = isoOpen ((tensorUnitTwist M U.1 f).hom ≫ (restrictSection U.1.ι s ≫ e.hom)) :=
        congrArg (fun morphism : O U.1.toScheme ⟶ O U.1.toScheme => isoOpen morphism)
          (tensor_multiply_framed L M s U.1 e f)
      _ = isoOpen (restrictSection U.1.ι s ≫ e.hom) :=
        isoOpen_precomp (tensorUnitTwist M U.1 f) _
      _ = isoOpen (restrictSection U.1.ι s) := isoOpen_postcomp _ e
      _ = _ := isoOpen_restrictSection s U.1.ι
  exact SetLike.ext_iff.mp h ⟨x,hx⟩
lemma tensor_multiply_shortExact [IsIntegral X] (L M : LineBundle X)
    (s : O X ⟶ L.sheaf) (hs : s ≠ 0) :
    (ShortComplex.mk (sectionMultiply L M s) (cokernel.π (sectionMultiply L M s))
      (cokernel.condition _)).ShortExact := by
  exact {
    exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
    mono_f := sectionMultiply_mono L M s hs }
theorem tensor_multiply_cokernel_flasque [IsIntegral X] [IsNoetherian X]
    (hd : topologicalKrullDim X ≤ 1) (L M : LineBundle X)
    (s : O X ⟶ L.sheaf) (hs : s ≠ 0) :
    TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj
      (cokernel (sectionMultiply L M s))) := by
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
  apply cokernel_stalk_subsingleton (sectionMultiply L M s) x
  rw [tensor_multiply_isoOpen]
  exact not_not.mp hx
lemma tensor_multiply_cokernel_ext_zero [IsIntegral X] [IsNoetherian X]
    (hd : topologicalKrullDim X ≤ 1) (L M : LineBundle X)
    (s : O X ⟶ L.sheaf) (hs : s ≠ 0)
    (n : ℕ) (z : cohomology (cokernel (sectionMultiply L M s)) (n+1)) : z = 0 := by
  let : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj
      (cokernel (sectionMultiply L M s))) := tensor_multiply_cokernel_flasque hd L M s hs
  exact FlasqueCohomology.flasque_ext_zero X.ringCatSheaf n
    (cokernel (sectionMultiply L M s)) z
variable [IsIntegral X] [IsNoetherian X]
theorem projective_tensor_cokernel_finite {σ : Type} [Fintype σ]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {A : X.Modules}
    (a : σ → (O X ⟶ A)) (ha : (⨆ i, SectionOpens.isoOpen (a i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (baseScalars p) a ha)]
    (L M : LineBundle X) (s : O X ⟶ L.sheaf) (hs : s ≠ 0) (n : ℕ) :
    letI := Module.compHom (cohomology (cokernel (sectionMultiply L M s)) n) (baseScalars p)
    Module.Finite ℂ (cohomology (cokernel (sectionMultiply L M s)) n) := by
  let : IsClosedImmersion (sectionsMorphism
      (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) a ha) :=
    inferInstanceAs (IsClosedImmersion (sectionsMorphism (baseScalars p) a ha))
  cases n with
  | succ n =>
    let := Module.compHom (cohomology (cokernel (sectionMultiply L M s)) (n+1)) (baseScalars p)
    let : Subsingleton (cohomology (cokernel (sectionMultiply L M s)) (n+1)) := ⟨fun x y =>
      (tensor_multiply_cokernel_ext_zero hd.le L M s hs n x).trans (tensor_multiply_cokernel_ext_zero hd.le L M s hs n y).symm⟩
    infer_instance
  | zero =>
    let := sheafComplexLinear p
    let S : ShortComplex X.Modules :=
      ShortComplex.mk (sectionMultiply L M s) (cokernel.π (sectionMultiply L M s)) (cokernel.condition _)
    have hS := tensor_multiply_shortExact L M s hs
    let hL : Module.Finite ℂ (cohomology (L.tensor M).sheaf 0) := by
      change @Module.Finite ℂ (cohomology (L.tensor M).sheaf 0) _ _ (complexExtModule p (L.tensor M).sheaf 0)
      rw [complexExtModule_eq]
      exact projective_curve_cohomology_finite p hd a ha (L.tensor M) 0
    let hO : Module.Finite ℂ (cohomology M.sheaf 1) := by
      change @Module.Finite ℂ (cohomology M.sheaf 1) _ _ (complexExtModule p M.sheaf 1)
      rw [complexExtModule_eq]
      exact projective_curve_cohomology_finite p hd a ha M 1
    let : Module.Finite ℂ (Ext (O X) S.X₂ 0) := hL
    let : Module.Finite ℂ (Ext (O X) S.X₁ (0+1)) := hO
    have he := Cohomology.finite_middle_of_exact
      (Cohomology.cohomologyMap₂ (K := ℂ) (O X) (S := S) 0)
      (Cohomology.cohomologyBoundary (K := ℂ) (O X) hS 0)
      (Cohomology.cohomology_exact₃ (K := ℂ) (O X) hS 0)
    change @Module.Finite ℂ (cohomology (cokernel (sectionMultiply L M s)) 0) _ _
      (complexExtModule p (cokernel (sectionMultiply L M s)) 0) at he
    rw [complexExtModule_eq] at he
    exact he
theorem projective_tensor_euler_difference {σ : Type} [Fintype σ]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {A : X.Modules}
    (a : σ → (O X ⟶ A)) (ha : (⨆ i, SectionOpens.isoOpen (a i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (baseScalars p) a ha)]
    (L M : LineBundle X) (s : O X ⟶ L.sheaf) (hs : s ≠ 0) :
    eulerCharacteristic p 1 (L.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf =
      letI := Module.compHom Γ(cokernel (sectionMultiply L M s), ⊤) (baseScalars p)
      (Module.finrank ℂ Γ(cokernel (sectionMultiply L M s),⊤) : ℤ) := by
  let : IsClosedImmersion (sectionsMorphism
      (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) a ha) :=
    inferInstanceAs (IsClosedImmersion (sectionsMorphism (baseScalars p) a ha))
  let : M.sheaf.IsQuasicoherent := M.quasicoherent
  let : Subsingleton (cohomology M.sheaf (1+1)) := ⟨fun x y =>
    (projective_curve_ext_zero p hd a ha M.sheaf 0 x).trans
      (projective_curve_ext_zero p hd a ha M.sheaf 0 y).symm⟩
  have he := eulerCharacteristic_add p (tensor_multiply_shortExact L M s hs) 1
    (fun n _ => projective_curve_cohomology_finite p hd a ha M n)
    (fun n _ => projective_curve_cohomology_finite p hd a ha (L.tensor M) n)
    (fun n _ => projective_tensor_cokernel_finite p hd a ha L M s hs n)
  change eulerCharacteristic p 1 (L.tensor M).sheaf =
    eulerCharacteristic p 1 M.sheaf + eulerCharacteristic p 1 (cokernel (sectionMultiply L M s)) at he
  rw [he, add_sub_cancel_left]
  rw [eulerCharacteristic, Finset.sum_range_succ, Finset.sum_range_succ]
  let : Subsingleton (cohomology (cokernel (sectionMultiply L M s)) 1) := ⟨fun x y =>
    (tensor_multiply_cokernel_ext_zero hd.le L M s hs 0 x).trans (tensor_multiply_cokernel_ext_zero hd.le L M s hs 0 y).symm⟩
  have hz : cohomologyDimension p (cokernel (sectionMultiply L M s)) 1 = 0 := by
    let := Module.compHom (cohomology (cokernel (sectionMultiply L M s)) 1) (baseScalars p)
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
section -- MOD 170: OAI.AlgebraicGeometry.Seshadri.Geometry.FiniteSupportTwist
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Frames MaximalSeshadri.SectionOpens
variable {X : Scheme.{0}}
public def openSectionModule (M : X.Modules) (U : X.Opens) : ModuleCat Γ(X,⊤) := by
  letI := Module.compHom Γ(M,U) (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom
  exact ModuleCat.of Γ(X,⊤) Γ(M,U)
public def openSectionRestriction (M : X.Modules) (U : X.Opens) :
    Γ(M,⊤) →ₗ[Γ(X,⊤)] openSectionModule M U where
  toFun := M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
  map_add' := map_add _
  map_smul' := fun r s => M.map_smul _ r s
public def disjointSupportCoverEquiv (M : X.Modules) {ι : Type*} (D : ι → X.Opens)
    (hcover : ⊤ ≤ ⨆ i, D i)
    (hz : ∀ i j, i ≠ j → Subsingleton Γ(M,D i ⊓ D j)) :
    Γ(M,⊤) ≃ₗ[Γ(X,⊤)] ((i : ι) → openSectionModule M (D i)) := by
  let F : (X : TopCat).Sheaf AddCommGrpCat :=
    (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  let f := LinearMap.pi (fun i => openSectionRestriction M (D i))
  apply LinearEquiv.ofBijective f
  constructor
  · intro s t h
    apply F.eq_of_locally_eq' D ⊤ (fun _ => homOfLE le_top) hcover s t
    intro i
    exact congrFun h i
  · intro s
    have hc : TopCat.Presheaf.IsCompatible F.obj D s := by
      intro i j
      by_cases h : i = j
      · subst j; rfl
      · let : Subsingleton (F.obj.obj (op (D i ⊓ D j))) := hz i j h
        exact Subsingleton.elim _ _
    obtain ⟨t,ht,_⟩ := F.existsUnique_gluing' D ⊤ (fun _ => homOfLE le_top) hcover s hc
    exact ⟨t,funext ht⟩
public def openSectionIso (M N : X.Modules) (U : X.Opens)
    (e : M.restrict U.ι ≅ N.restrict U.ι) :
    openSectionModule M U ≃ₗ[Γ(X,⊤)] openSectionModule N U := by
  let etop := ((Scheme.Modules.toPresheaf U.toScheme).mapIso e).app (op ⊤)
  let a := (M.restrictAppIso U.ι ⊤).symm ≪≫ etop ≪≫ N.restrictAppIso U.ι ⊤
  have E : openSectionModule M (U.ι ''ᵁ ⊤) ≃ₗ[Γ(X,⊤)]
      openSectionModule N (U.ι ''ᵁ ⊤) := by
    refine { toFun := fun x => a.hom x
             invFun := fun x => a.inv x
             left_inv := by intro s; exact ConcreteCategory.congr_hom a.hom_inv_id s
             right_inv := by intro s; exact ConcreteCategory.congr_hom a.inv_hom_id s
             map_add' := map_add _
             map_smul' := ?_ }
    intro r s
    change Γ(M,U.ι ''ᵁ ⊤) at s
    change (N.restrictAppIso U.ι ⊤).hom
        (e.hom.app ⊤ ((M.restrictAppIso U.ι ⊤).inv
          ((X.presheaf.map (homOfLE (show U.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op r) • s))) =
      (X.presheaf.map (homOfLE (show U.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op r) • a.hom s
    rw [Scheme.Modules.smul_restrictAppIso_inv_apply,e.hom.app_smul,
      Scheme.Modules.smul_restrictAppIso_hom_apply]
    simp only [← ConcreteCategory.comp_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  have htop : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by
    rw [Scheme.Hom.image_top_eq_opensRange,Scheme.Opens.opensRange_ι]
  exact htop ▸ E
public def tensorCokernelLocalIso (L M : LineBundle X) (s : O X ⟶ L.sheaf)
    (U : X.Opens) (e : L.sheaf.restrict U.ι ≅ O U.toScheme)
    (f : M.sheaf.restrict U.ι ≅ O U.toScheme) :
    (cokernel (sectionMultiply L M s)).restrict U.ι ≅ (cokernel s).restrict U.ι := by
  let t : M.sheaf.restrict U.ι ⟶ (L.tensor M).sheaf.restrict U.ι :=
    (Scheme.Modules.restrictFunctor U.ι).map (sectionMultiply L M s)
  let twist : O U.toScheme ≅ O U.toScheme := tensorUnitTwist M U f
  let frame : (L.tensor M).sheaf.restrict U.ι ≅ O U.toScheme :=
    tensorFrame L M U e f
  let p := f ≪≫ twist
  let q := frame ≪≫ e.symm
  have framed : f.inv ≫ t ≫ frame.hom =
      twist.hom ≫ restrictSection U.ι s ≫ e.hom :=
    tensor_multiply_framed L M s U e f
  have he : t ≫ q.hom = p.hom ≫ restrictSection U.ι s := by
    apply (cancel_epi f.inv).mp
    apply (cancel_mono e.hom).mp
    simpa only [p,q,Iso.trans_hom,Iso.symm_hom,Category.assoc,
      Iso.inv_hom_id_assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id,Category.comp_id] using framed
  exact PreservesCokernel.iso (Scheme.Modules.restrictFunctor U.ι) _ ≪≫
    cokernel.mapIso t (restrictSection U.ι s) p q he ≪≫
      (restrictCokernelIso s U.ι).symm
public def finiteSupportLocallyIsoGlobal (M N : X.Modules) (S : Set X)
    (hfin : S.Finite) (hclosed : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hM : ∀ x ∉ S, Subsingleton (M.presheaf.stalk x))
    (hN : ∀ x ∉ S, Subsingleton (N.presheaf.stalk x))
    (hloc : ∀ x ∈ S, ∃ U : X.Opens, x ∈ U ∧ Nonempty (M.restrict U.ι ≅ N.restrict U.ι)) :
    Γ(M,⊤) ≃ₗ[Γ(X,⊤)] Γ(N,⊤) := by
  classical
  choose U hx he using fun x : S => hloc x x.property
  let e : ∀ x : S, M.restrict (U x).ι ≅ N.restrict (U x).ι := fun x => (he x).some
  have hc : IsClosed S := by
    rw [← Set.biUnion_of_singleton S]
    exact hfin.isClosed_biUnion hclosed
  have hcx (x : S) : IsClosed (S \ {x.val}) := by
    rw [← Set.biUnion_of_singleton (S \ {x.val})]
    exact (hfin.subset Set.sdiff_subset).isClosed_biUnion (fun y hy => hclosed y hy.1)
  let V : S → X.Opens := fun x => U x ⊓ ⟨(S \ {x.val})ᶜ,(hcx x).isOpen_compl⟩
  let D : Option S → X.Opens := fun x => match x with
    | none => ⟨Sᶜ,hc.isOpen_compl⟩
    | some x => V x
  have hV (x : S) : x.val ∈ V x := ⟨hx x,fun h => h.2 rfl⟩
  have hcover : ⊤ ≤ ⨆ i, D i := by
    intro x _
    by_cases hs : x ∈ S
    · exact Opens.mem_iSup.mpr ⟨some ⟨x,hs⟩,hV ⟨x,hs⟩⟩
    · exact Opens.mem_iSup.mpr ⟨none,hs⟩
  have honly (x : X) (hs : x ∈ S) (i : Option S) (hi : x ∈ D i) :
      i = some ⟨x,hs⟩ := by
    cases i with
    | none => exact (hi hs).elim
    | some y =>
      congr 1
      apply Subtype.ext
      by_contra hne
      exact hi.2 ⟨hs,fun h => hne h.symm⟩
  have hz (P : X.Modules) (hP : ∀ x ∉ S, Subsingleton (P.presheaf.stalk x)) :
      ∀ i j, i ≠ j → Subsingleton Γ(P,D i ⊓ D j) := by
    intro i j hij
    apply FiniteSupport.sections_subsingleton_of_stalks
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj P)
    intro x hx
    apply hP
    intro hs
    exact hij ((honly x hs i hx.1).trans (honly x hs j hx.2).symm)
  have eD (i : Option S) : openSectionModule M (D i) ≃ₗ[Γ(X,⊤)] openSectionModule N (D i) := by
    cases i with
    | none =>
      letI : Subsingleton (openSectionModule M (D none)) := by
        change Subsingleton Γ(M,D none)
        exact FiniteSupport.sections_subsingleton_of_stalks
          ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) _ (fun x hx => hM x hx)
      letI : Subsingleton (openSectionModule N (D none)) := by
        change Subsingleton Γ(N,D none)
        exact FiniteSupport.sections_subsingleton_of_stalks
          ((SheafOfModules.toSheaf X.ringCatSheaf).obj N) _ (fun x hx => hN x hx)
      exact LinearEquiv.ofSubsingleton _ _
    | some x =>
      let hVu : V x ≤ U x := inf_le_left
      let nest (P : X.Modules) : (P.restrict (U x).ι).restrict (X.homOfLE hVu) ≅ P.restrict (V x).ι :=
        ((Scheme.Modules.restrictFunctorComp (X.homOfLE hVu) (U x).ι).app P).symm ≪≫
          (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι hVu)).app P
      exact openSectionIso M N (V x) ((nest M).symm ≪≫
        (Scheme.Modules.restrictFunctor (X.homOfLE hVu)).mapIso (e x) ≪≫ nest N)
  exact (disjointSupportCoverEquiv M D hcover (hz M hM)).trans
    ((LinearEquiv.piCongrRight eD).trans (disjointSupportCoverEquiv N D hcover (hz N hN)).symm)
lemma LineBundle.sectionSupport_closed_points [IsIntegral X] [IsNoetherian X]
    (hd : topologicalKrullDim X ≤ 1) (L : LineBundle X)
    (s : O X ⟶ L.sheaf) (hs : s ≠ 0) (x : X) (hx : x ∉ isoOpen s) :
    IsClosed ({x} : Set X) := by
  let S : Set X := (isoOpen s : Set X)ᶜ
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
public def tensorCokernelGlobalEquiv [IsIntegral X] [IsNoetherian X]
    (hd : topologicalKrullDim X ≤ 1) (L M : LineBundle X)
    (s : O X ⟶ L.sheaf) (hs : s ≠ 0) :
    Γ(cokernel (sectionMultiply L M s),⊤) ≃ₗ[Γ(X,⊤)] Γ(cokernel s,⊤) := by
  classical
  apply finiteSupportLocallyIsoGlobal _ _ (isoOpen s : Set X)ᶜ
    (L.cokernel_support_finite hd s hs) (L.sectionSupport_closed_points hd s hs)
  · intro x hx
    apply cokernel_stalk_subsingleton (sectionMultiply L M s) x
    rw [tensor_multiply_isoOpen]
    exact not_not.mp hx
  · intro x hx
    exact cokernel_stalk_subsingleton s x (not_not.mp hx)
  · intro x _
    obtain ⟨U,hx,⟨e⟩,⟨f⟩⟩ := common_affine_frames L M x
    exact ⟨U.1,hx,⟨tensorCokernelLocalIso L M s U.1 e f⟩⟩
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 171: OAI.AlgebraicGeometry.Seshadri.Intersection.CurveDegreeAdditivity
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Projective MaximalSeshadri.Frames
variable {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
public def tensorCokernelComplexEquiv (p : X ⟶ Spec (CommRingCat.of ℂ))
    (hd : topologicalKrullDim X ≤ 1) (L M : LineBundle X)
    (s : O X ⟶ L.sheaf) (hs : s ≠ 0) :
    letI := Module.compHom Γ(cokernel (sectionMultiply L M s),⊤) (baseScalars p)
    letI := Module.compHom Γ(cokernel s,⊤) (baseScalars p)
    Γ(cokernel (sectionMultiply L M s),⊤) ≃ₗ[ℂ] Γ(cokernel s,⊤) := by
  letI := Module.compHom Γ(cokernel (sectionMultiply L M s),⊤) (baseScalars p)
  letI := Module.compHom Γ(cokernel s,⊤) (baseScalars p)
  let e := tensorCokernelGlobalEquiv hd L M s hs
  let f : Γ(cokernel (sectionMultiply L M s),⊤) →ₗ[ℂ] Γ(cokernel s,⊤) :=
    { toFun := fun x => e x
      map_add' := e.map_add
      map_smul' := by
        intro r x
        change e (baseScalars p r • x) = baseScalars p r • e x
        exact e.map_smul _ _ }
  exact LinearEquiv.ofBijective f e.bijective
theorem projective_section_tensor_euler_add {σ : Type} [Fintype σ]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {A : X.Modules}
    (a : σ → (O X ⟶ A)) (ha : (⨆ i, SectionOpens.isoOpen (a i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (baseScalars p) a ha)]
    (L M : LineBundle X) (s : O X ⟶ L.sheaf) (hs : s ≠ 0) :
    eulerCharacteristic p 1 (L.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (O X) := by
  let := Module.compHom Γ(cokernel (sectionMultiply L M s),⊤) (baseScalars p)
  let := Module.compHom Γ(cokernel s,⊤) (baseScalars p)
  rw [projective_tensor_euler_difference p hd a ha L M s hs,
    projective_section_euler_difference p hd a ha L s hs]
  exact_mod_cast (tensorCokernelComplexEquiv p hd.le L M s hs).finrank_eq
theorem projective_section_power_euler {σ : Type} [Fintype σ]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {A : X.Modules}
    (a : σ → (O X ⟶ A)) (ha : (⨆ i, SectionOpens.isoOpen (a i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (baseScalars p) a ha)]
    (L : LineBundle X) (s : O X ⟶ L.sheaf) (hs : s ≠ 0) (n : ℕ) :
    eulerCharacteristic p 1 (L.pow n).sheaf - eulerCharacteristic p 1 (O X) =
      (n : ℤ) * (eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (O X)) := by
  induction n with
  | zero => simp [LineBundle.pow,modulePow,O]
  | succ n ih =>
    have he := projective_section_tensor_euler_add p hd a ha L (L.pow n) s hs
    change eulerCharacteristic p 1 (L.pow (n+1)).sheaf -
      eulerCharacteristic p 1 (L.pow n).sheaf = _ at he
    push_cast
    nlinarith
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 172: OAI.AlgebraicGeometry.Seshadri.Intersection.CurvePowerDegree
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Projective MaximalSeshadri.Frames
variable {X : Scheme.{0}}
lemma positive_curve_euler_section (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules)
    (hpos : 0 < eulerCharacteristic p 1 M) : ∃ s : O X ⟶ M, s ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  let : Subsingleton Γ(M,⊤) := ⟨fun x y =>
    (moduleSectionEquiv M).symm.injective ((hn _).trans (hn _).symm)⟩
  have hz : cohomologyDimension p M 0 = 0 := by
    rw [cohomologyDimension_zero]
    let := Module.compHom Γ(M,⊤) (baseScalars p)
    exact Module.finrank_zero_of_subsingleton
  rw [eulerCharacteristic,Finset.sum_range_succ,Finset.sum_range_succ] at hpos
  simp only [Finset.sum_range_zero,zero_add,pow_zero,one_mul,hz,Nat.cast_zero,
    pow_one,neg_mul,one_mul,zero_add] at hpos
  omega
variable [IsIntegral X] [IsNoetherian X]
variable {σ : Type} [Fintype σ]
variable (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {A : X.Modules}
    (a : σ → (O X ⟶ A)) (ha : (⨆ i, SectionOpens.isoOpen (a i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (baseScalars p) a ha)]
include hd a ha
theorem projective_power_euler_progression (L : LineBundle X) (m : ℕ)
    (s : O X ⟶ (L.pow m).sheaf) (hs : s ≠ 0) (k n : ℕ) :
    eulerCharacteristic p 1 (L.pow (m*k+n)).sheaf =
      (k : ℤ) * (eulerCharacteristic p 1 (L.pow m).sheaf - eulerCharacteristic p 1 (O X)) +
        eulerCharacteristic p 1 (L.pow n).sheaf := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := projective_section_tensor_euler_add p hd a ha (L.pow m) (L.pow (m*k+n)) s hs
    change eulerCharacteristic p 1 (moduleTensor X (modulePow X L.sheaf m)
      (modulePow X L.sheaf (m*k+n))) - _ = _ at he
    rw [← eulerCharacteristic_iso p (linePowerAdd L m (m*k+n)) 1] at he
    change eulerCharacteristic p 1 (L.pow (m+(m*k+n))).sheaf - _ = _ at he
    have hi : m*(k+1)+n = m+(m*k+n) := by ring
    rw [hi]
    push_cast
    linarith
theorem projective_power_euler_of_positive_effective_power
    (L : LineBundle X) (m : ℕ) (s : O X ⟶ (L.pow m).sheaf) (hs : s ≠ 0)
    (hdeg : 0 < eulerCharacteristic p 1 (L.pow m).sheaf - eulerCharacteristic p 1 (O X))
    (n : ℕ) :
    eulerCharacteristic p 1 (L.pow n).sheaf - eulerCharacteristic p 1 (O X) =
      (n : ℤ) * (eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (O X)) := by
  let χ (j : ℕ) := eulerCharacteristic p 1 (L.pow j).sheaf
  let χ₀ := eulerCharacteristic p 1 (O X)
  have hprog (k j : ℕ) : χ (m*k+j) = (k : ℤ) * (χ m - χ₀) + χ j :=
    projective_power_euler_progression p hd a ha L m s hs k j
  obtain ⟨k,hk⟩ := exists_nat_gt (-χ 1)
  have hpos : 0 < χ (m*k+1) := by
    rw [hprog]
    have hm : 1 ≤ χ m - χ₀ := hdeg
    have hkn : (0 : ℤ) ≤ k := Nat.cast_nonneg k
    nlinarith
  obtain ⟨t,ht⟩ := positive_curve_euler_section p (L.pow (m*k+1)).sheaf hpos
  have hstep (j : ℕ) : χ (j+1) - χ j = χ 1 - χ₀ := by
    have he := projective_section_tensor_euler_add p hd a ha
      (L.pow (m*k+1)) (L.pow j) t ht
    change eulerCharacteristic p 1 (moduleTensor X (modulePow X L.sheaf (m*k+1))
      (modulePow X L.sheaf j)) - _ = _ at he
    rw [← eulerCharacteristic_iso p (linePowerAdd L (m*k+1) j) 1] at he
    change χ (m*k+1+j) - χ j = χ (m*k+1) - χ₀ at he
    have hj : m*k+1+j = m*k+(j+1) := by omega
    rw [hj,hprog,hprog] at he
    linarith
  have hresult (j : ℕ) : χ j - χ₀ = (j : ℤ) * (χ 1 - χ₀) := by
    induction j with
    | zero => simp [χ,χ₀,LineBundle.pow,modulePow,O]
    | succ j ih =>
      have hj := hstep j
      push_cast
      nlinarith
  have h1 : χ 1 = eulerCharacteristic p 1 L.sheaf := by
    exact eulerCharacteristic_iso p (moduleTensorRightUnit L.sheaf) 1
  change χ n - χ₀ = _
  rw [hresult,h1]
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 173: OAI.AlgebraicGeometry.Seshadri.Intersection.AmpleCurveDegree
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MaximalSeshadri.Projective MaximalSeshadri.Frames MaximalSeshadri.SectionOpens
variable {X : Scheme.{0}}
lemma section_ne_zero_of_mem_isoOpen (L : LineBundle X) (s : O X ⟶ L.sheaf)
    (x : X) (hx : x ∈ isoOpen s) : s ≠ 0 := by
  obtain ⟨U,hxU,⟨e⟩⟩ := L.locallyRankOne x
  have hm : (⟨x,hxU⟩ : U.toScheme) ∈ U.ι ⁻¹ᵁ isoOpen s := hx
  rw [preimage_isoOpen s U.ι e] at hm
  intro hz
  subst s
  rw [restrictSection_zero,coefficient_zero (X := U.toScheme) e,
    Scheme.basicOpen_zero] at hm
  exact hm
lemma exists_proper_nonempty_open [IsIntegral X] (hd : topologicalKrullDim X = 1) :
    ∃ (U : X.Opens) (x : X), x ∈ U ∧ U ≠ ⊤ := by
  have ht : Nontrivial X := by
    by_contra hn
    let : Subsingleton X := not_nontrivial_iff_subsingleton.mp hn
    have hh := topologicalKrullDim_zero_of_discreteTopology X
    rw [hd] at hh
    norm_num at hh
  let := ht
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  obtain ⟨U,hU,hxyU⟩ := exists_isOpen_xor_mem hxy
  rcases hxyU with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · refine ⟨⟨U,hU⟩,x,hx,?_⟩
    intro hh
    have : y ∈ (⟨U,hU⟩ : X.Opens) := by rw [hh]; trivial
    exact hy this
  · refine ⟨⟨U,hU⟩,y,hx,?_⟩
    intro hh
    have : x ∈ (⟨U,hU⟩ : X.Opens) := by rw [hh]; trivial
    exact hy this
variable [IsIntegral X] [IsNoetherian X]
variable {σ : Type} [Fintype σ]
variable (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) {A : X.Modules}
    (a : σ → (O X ⟶ A)) (ha : (⨆ i, isoOpen (a i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (baseScalars p) a ha)]
include hd a ha
theorem ample_curve_positive_effective_power (L : LineBundle X) (hL : L.IsAmple) :
    ∃ (m : ℕ) (s : O X ⟶ (L.pow m).sheaf), 0 < m ∧ s ≠ 0 ∧
      0 < eulerCharacteristic p 1 (L.pow m).sheaf - eulerCharacteristic p 1 (O X) := by
  obtain ⟨U,x,hx,hU⟩ := exists_proper_nonempty_open hd
  obtain ⟨m,hm,s,hxs,hle,haff⟩ := hL x U hx
  have hs : s ≠ 0 := section_ne_zero_of_mem_isoOpen (L.pow m) s x hxs
  refine ⟨m,s,hm,hs,projective_section_positive_degree p hd a ha (L.pow m) s hs ?_⟩
  intro hz
  apply hU
  exact top_unique (hz ▸ hle)
theorem ample_curve_degree_positive_and_powers (L : LineBundle X) (hL : L.IsAmple) :
    0 < eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (O X) ∧
      ∀ n : ℕ, eulerCharacteristic p 1 (L.pow n).sheaf - eulerCharacteristic p 1 (O X) =
        (n : ℤ) * (eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (O X)) := by
  obtain ⟨m,s,hm,hs,hdeg⟩ := ample_curve_positive_effective_power p hd a ha L hL
  have hp := projective_power_euler_of_positive_effective_power p hd a ha L m s hs hdeg
  refine ⟨?_,hp⟩
  rw [hp] at hdeg
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  nlinarith
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 174: OAI.AlgebraicGeometry.Seshadri.Sheaves.PullbackSectionOpenExact
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective MaximalSeshadri.SectionOpens
variable {X Y : Scheme.{0}}
theorem pullback_isoOpen_eq (L : LineBundle X) (s : O X ⟶ L.sheaf) (f : Y ⟶ X) :
    isoOpen (pullbackSection f s) = f ⁻¹ᵁ isoOpen s := by
  ext y
  obtain ⟨U,hy,⟨e⟩⟩ := L.locallyRankOne (f y)
  obtain ⟨eF,he⟩ := exists_restricted_pullback_frame_all f U e
  calc
    y ∈ isoOpen (pullbackSection f s) ↔
        (⟨y,hy⟩ : (f ⁻¹ᵁ U).toScheme) ∈ (f ⁻¹ᵁ U).toScheme.basicOpen
          (coefficient eF (restrictSection (f ⁻¹ᵁ U).ι (pullbackSection f s))) :=
      (congrArg (fun V => (⟨y,hy⟩ : (f ⁻¹ᵁ U).toScheme) ∈ V)
        (preimage_isoOpen (pullbackSection f s) (f ⁻¹ᵁ U).ι eF)).to_iff
    _ ↔ (⟨f y,hy⟩ : U.toScheme) ∈ U.toScheme.basicOpen
          (coefficient e (restrictSection U.ι s)) := by
      rw [he,← Scheme.preimage_basicOpen_top]
      change (f ∣_ U) ⟨y,hy⟩ ∈ U.toScheme.basicOpen
        (coefficient e (restrictSection U.ι s)) ↔ _
      rw [morphismRestrict_base]
      rfl
    _ ↔ f y ∈ isoOpen s :=
      (congrArg (fun V => (⟨f y,hy⟩ : U.toScheme) ∈ V)
        (preimage_isoOpen s U.ι e)).to_iff.symm
theorem IntegralCurve.exists_positive_ambient_power (S : Surface) (C : IntegralCurve S)
    (L : LineBundle S.scheme) (hL : L.IsAmple) :
    ∃ m : ℕ, 0 < m ∧ 0 < curveDegree S (L.pow m) C := by
  obtain ⟨U,x,hx,hU⟩ := exists_proper_nonempty_open C.dimension
  have hUC : IsOpen (U : Set C.scheme) := U.isOpen
  obtain ⟨V,hV,hVU⟩ := C.embedding.isClosedEmbedding.isInducing.isOpen_iff.mp hUC
  let W : S.scheme.Opens := ⟨V,hV⟩
  have hxW : C.embedding x ∈ W := by
    change x ∈ C.embedding ⁻¹' V
    rw [hVU]
    exact hx
  obtain ⟨m,hm,s,hxs,hsW,_⟩ := hL (C.embedding x) W hxW
  let t : O C.scheme ⟶ ((L.pow m).pullback C.embedding).sheaf :=
    pullbackSection C.embedding s
  have htopen : isoOpen t = C.embedding ⁻¹ᵁ isoOpen s :=
    pullback_isoOpen_eq (L.pow m) s C.embedding
  have hxt : x ∈ isoOpen t := by
    rw [htopen]
    exact hxs
  have ht : t ≠ 0 := section_ne_zero_of_mem_isoOpen
    ((L.pow m).pullback C.embedding) t x hxt
  have hproper : isoOpen t ≠ ⊤ := by
    intro he
    apply hU
    apply top_unique
    intro y _hy
    have hyt : y ∈ isoOpen t := by rw [he]; trivial
    rw [htopen] at hyt
    have hyW := hsW hyt
    change y ∈ (U : Set C.scheme)
    rw [← hVU]
    exact hyW
  obtain ⟨σ,hσ,B,a,ha,hc⟩ := C.exists_projective_sections S L hL
  let := hσ
  let := hc
  refine ⟨m,hm,?_⟩
  exact projective_section_positive_degree (C.embedding ≫ S.structureMap)
    C.dimension a ha ((L.pow m).pullback C.embedding) t ht hproper
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 175: OAI.AlgebraicGeometry.Seshadri.Geometry.RelativeProjectivity
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.SectionOpens MaximalSeshadri.Projective
variable {X : Scheme.{0}}
theorem LineBundle.twist_affine_cover [IsIntegral X] [CompactSpace X]
    (P J : LineBundle X) {κ : Type} (t : κ → (O X ⟶ P.sheaf))
    (ht : (⨆ i,isoOpen (t i)) = ⊤)
    (hlocal : ∀ i, ∃ (α : Type)
      (w : α → (O (isoOpen (t i)).toScheme ⟶ J.sheaf.restrict (isoOpen (t i)).ι)),
        (⨆ a,isoOpen (w a)) = ⊤ ∧ ∀ a, IsAffineOpen (isoOpen (w a))) :
    ∃ n : ℕ, 0 < n ∧ ∃ (σ : Type) (_ : Fintype σ)
      (s : σ → (O X ⟶ ((P.pow n).tensor J).sheaf)),
        (⨆ a,isoOpen (s a)) = ⊤ ∧
        (∀ a, IsAffineOpen (isoOpen (s a))) ∧
        (∀ a, (isoOpen (s a) : Set X).Nonempty) := by
  classical
  choose α w hw hwa using hlocal
  have hex (x : X) : ∃ i, x ∈ isoOpen (t i) := by
    apply Opens.mem_iSup.mp
    rw [ht]; trivial
  choose i hi using hex
  have hex' (x : X) : ∃ a, (⟨x,hi x⟩ : (isoOpen (t (i x))).toScheme) ∈
      isoOpen (w (i x) a) := by
    apply Opens.mem_iSup.mp
    exact (hw (i x)).symm ▸ (show
      (⟨x,hi x⟩ : (isoOpen (t (i x))).toScheme) ∈
        (⊤ : (isoOpen (t (i x))).toScheme.Opens) from trivial)
  choose a ha using hex'
  let V (x : X) : X.Opens := (isoOpen (t (i x))).ι ''ᵁ isoOpen (w (i x) (a x))
  have hxV (x : X) : x ∈ V x := ⟨⟨x,hi x⟩,ha x,rfl⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) (by intro x _; exact Set.mem_iUnion.mpr ⟨x,hxV x⟩)
  choose N hN using fun x : F => P.mixed_section_open_extension J (t (i x.val))
    ⟨x.val,hi x.val⟩ (w (i x.val) (a x.val))
  let n := Finset.univ.sup N
  choose s hs using fun x : F => hN x n (Finset.le_sup (Finset.mem_univ x))
  refine ⟨n+1,by omega,F,inferInstance,s,?_,?_,?_⟩
  · apply top_unique
    intro x _
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hF (show x ∈ Set.univ from trivial))
    obtain ⟨hyF,hxy⟩ := Set.mem_iUnion.mp hy
    apply Opens.mem_iSup.mpr
    refine ⟨⟨y,hyF⟩,?_⟩
    rw [show isoOpen (s ⟨y,hyF⟩) = V y from hs ⟨y,hyF⟩]
    exact hxy
  · intro x
    rw [show isoOpen (s x) = V x.val from hs x]
    exact (hwa (i x.val) (a x.val)).image_of_isOpenImmersion _
  · intro x
    rw [show isoOpen (s x) = V x.val from hs x]
    exact ⟨x.val,hxV x.val⟩
variable {B : Scheme.{0}} {I : X.IdealSheafData} {π : B ⟶ X}
theorem IsBlowup.ample_exceptional_twist [IsIntegral B] [CompactSpace B]
    [CompactSpace X] (hπ : IsBlowup I π) (L : LineBundle X) (hL : L.IsAmple)
    (J : LineBundle B) (ι : J.sheaf ⟶ O B) (hJ : PresentsPullbackIdeal I π J ι) :
    ∃ a n : ℕ, 0 < a ∧ 0 < n ∧
      ((((L.pow a).pullback π).pow n).tensor J).IsAmple := by
  classical
  obtain ⟨a,ha,l,s,hs,hsa,-⟩ := L.ample_common_degree_cover hL
  let P := (L.pow a).pullback π
  let t (i : Fin l) : O B ⟶ P.sheaf := pullbackSection π (s i)
  have ht i : isoOpen (t i) = π ⁻¹ᵁ isoOpen (s i) := pullback_isoOpen_eq (L.pow a) (s i) π
  have hc : (⨆ i,isoOpen (t i)) = ⊤ := pullback_sections_cover s hs π
  have hloc (i : Fin l) : ∃ (α : Type)
      (w : α → (O (isoOpen (t i)).toScheme ⟶ J.sheaf.restrict (isoOpen (t i)).ι)),
        (⨆ a,isoOpen (w a)) = ⊤ ∧ ∀ a, IsAffineOpen (isoOpen (w a)) := by
    rw [ht]
    let U : X.affineOpens := ⟨isoOpen (s i),hsa i⟩
    let : IsAffine U.1.toScheme := U.2
    exact (hπ.morphismRestrict U.1).affine_section_cover (J.restrict (π ⁻¹ᵁ U.1).ι)
      (InvertibleLocal.restrictedInclusion J ι (π ⁻¹ᵁ U.1).ι)
      (presents_morphismRestrict J ι hJ U)
  obtain ⟨n,hn,σ,hσ,q,hq,hqa,-⟩ := P.twist_affine_cover J t hc hloc
  exact ⟨a,n,ha,hn,((P.pow n).tensor J).ample_of_affine_section_cover q hq hqa⟩
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 176: OAI.AlgebraicGeometry.Seshadri.Geometry.SmoothSurfaceDimension
section
namespace MaximalSeshadri.LocalCurve
noncomputable section
open MvPolynomial
open MaximalSeshadri.AlgebraicJets
theorem two_le_dimension_of_standard_smooth {K S : Type} [Field K] [CommRing S]
    [Algebra K S] [Algebra.IsStandardSmoothOfRelativeDimension 2 K S]
    (ρ : S →ₐ[K] K) : 2 ≤ ringKrullDim S := by
  obtain ⟨x,hx,he⟩ := exists_centered_etale_coordinates 2 ρ
  let φ := aeval (R := K) x
  let : Algebra (MvPolynomial (Fin 2) K) S := φ.toRingHom.toAlgebra
  let : IsScalarTower K (MvPolynomial (Fin 2) K) S :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let : Algebra.Etale (MvPolynomial (Fin 2) K) S := he
  let q := RingHom.ker ρ
  have : q.IsPrime := RingHom.ker_isPrime ρ
  have hq : q.under (MvPolynomial (Fin 2) K) = idealOfVars (Fin 2) K := by
    rw [idealOfVars_eq_ker_constantCoeff]
    have hc : ρ.toRingHom.comp φ.toRingHom = constantCoeff := by
      apply ringHom_ext
      · intro c; simp [φ]
      · intro i; simpa [φ] using hx i
    change RingHom.ker (ρ.toRingHom.comp φ.toRingHom) = _
    rw [hc]
  let : (idealOfVars (Fin 2) K).IsPrime := by
    rw [idealOfVars_eq_ker_constantCoeff]
    exact RingHom.ker_isPrime _
  let : q.LiesOver (idealOfVars (Fin 2) K) := ⟨hq.symm⟩
  let P : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X (0 : Fin 2)}
  let : P.IsPrime := (Ideal.span_singleton_prime (X_ne_zero 0)).mpr X_prime
  have hP : P < idealOfVars (Fin 2) K := by
    refine lt_of_le_of_ne (Ideal.span_le.mpr (by
      rintro _ rfl
      exact Ideal.subset_span ⟨0,rfl⟩)) ?_
    intro H
    have h1 : X (1 : Fin 2) ∈ P := H ▸ Ideal.subset_span ⟨1,rfl⟩
    have hd : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ∣ X 1 :=
      Ideal.mem_span_singleton.mp h1
    have := X_dvd_X.mp hd
    norm_num at this
  obtain ⟨Q,hQ,hQP,hQL⟩ := Ideal.exists_ideal_lt_liesOver_of_lt q hP
  have := hQP
  have := hQL
  have hbot : (⊥ : Ideal (MvPolynomial (Fin 2) K)) < P := by
    apply bot_lt_iff_ne_bot.mpr
    intro H
    have h0 : X (0 : Fin 2) ∈ P := Ideal.subset_span (by simp)
    rw [H,Ideal.mem_bot] at h0
    exact X_ne_zero 0 h0
  obtain ⟨Q₀,hQ₀,hQ₀P,hQ₀L⟩ := Ideal.exists_ideal_lt_liesOver_of_lt Q hbot
  let l : LTSeries (PrimeSpectrum S) :=
    ((RelSeries.singleton {(a,b) : PrimeSpectrum S × PrimeSpectrum S | a < b} (⟨Q₀,hQ₀P⟩ : PrimeSpectrum S)).snoc
      (⟨Q,hQP⟩ : PrimeSpectrum S) hQ₀).snoc (⟨q,inferInstance⟩ : PrimeSpectrum S) hQ
  simpa only [show l.length = 2 from rfl, Nat.cast_ofNat, ringKrullDim] using
    Order.LTSeries.length_le_krullDim l
end
end MaximalSeshadri.LocalCurve
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.ProjectiveBertini
lemma Surface.two_le_dimension (S : Surface) : 2 ≤ topologicalKrullDim S.scheme := by
  obtain ⟨U,hxU,hU,hstd⟩ := exists_standard_smooth_affine_inside S.structureMap 2
    ⊤ (Classical.ofNonempty : S.scheme) (by trivial)
  let : Nonempty U.1 := ⟨⟨_,hxU⟩⟩
  let := (openScalars S.structureMap U.1).toAlgebra
  let : Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ Γ(S.scheme,U.1) := hstd
  let : Algebra.IsStandardSmooth ℂ Γ(S.scheme,U.1) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 2
  have : Uncountable ℂ := by
    rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum
  obtain ⟨ρ,-⟩ := point_avoiding_sequence (F := ℂ) (A := Γ(S.scheme,U.1))
    (fun _ => 1) (fun _ => one_ne_zero)
  have hd := LocalCurve.two_le_dimension_of_standard_smooth ρ
  have : IsOpenImmersion U.2.fromSpec :=
    IsAffineOpen.isOpenImmersion_fromSpec U.2
  have he := U.2.fromSpec.isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  change topologicalKrullDim (PrimeSpectrum Γ(S.scheme,U.1)) ≤ _ at he
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at he
  exact hd.trans he
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 177: OAI.AlgebraicGeometry.Seshadri.Blowup.PointBlowupExistence
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective MaximalSeshadri.SectionOpens
lemma Surface.centre_support_ne_top (S : Surface) (r : ℕ) (p : Configuration S r) :
    (centreIdeal S r p).support ≠ ⊤ := by
  classical
  intro h
  let q : Fin r → (Spec (.of ℂ) ⟶ S.scheme) := fun i => (p.val i).left
  let f : Fin r → Set S.scheme := fun i => ((q i).ker.support : Set S.scheme)
  have hc : ∀ i, IsClosed (f i) := fun i => ((q i).ker.support).isClosed
  have hu : Set.univ ⊆ ⋃₀ (↑(Finset.univ.image f) : Set (Set S.scheme)) := by
    intro x _
    have hx : x ∈ (centreIdeal S r p).support := by rw [h]; trivial
    obtain ⟨i,hi⟩ := (FinitePointBlowup.mem_centre_support q x).mp hx
    exact Set.mem_sUnion.mpr ⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hi⟩
  obtain ⟨z,hz,huz⟩ := isIrreducible_iff_sUnion_isClosed.mp
    (IrreducibleSpace.isIrreducible_univ S.scheme : IsIrreducible (Set.univ : Set S.scheme))
    (Finset.univ.image f) (by
      intro z hz
      obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hz
      exact hc i) hu
  obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hz
  have hs := FinitePointBlowup.point_support q
    S.structureMap (fun i => (p.val i).w) i
  let : Subsingleton S.scheme := ⟨fun x y => by
    have hx := huz (show x ∈ Set.univ from trivial)
    have hy := huz (show y ∈ Set.univ from trivial)
    change x ∈ ((q i).ker.support : Set S.scheme) at hx
    change y ∈ ((q i).ker.support : Set S.scheme) at hy
    rw [hs] at hx hy
    exact hx.trans hy.symm⟩
  have hd := topologicalKrullDim_zero_of_discreteTopology S.scheme
  have h2 := S.two_le_dimension
  exact (by norm_num : ¬ (2 : WithBot ℕ∞) ≤ 0) (h2.trans hd)
theorem LineBundle.projective_embedding {X : Scheme.{0}} [IsIntegral X] [CompactSpace X]
    (p : X ⟶ Spec (.of ℂ)) [IsProper p] (L : LineBundle X) (hL : L.IsAmple) :
    ∃ N : ℕ, ∃ e : X ⟶ complexProjectiveSpace N,
      IsClosedImmersion e ∧ e ≫ projectiveSpaceToSpec N = p := by
  classical
  obtain ⟨n,hn,σ,hσ,s,hs,hc⟩ := L.ample_projective_sections p hL
  have hne : Nonempty σ := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have hx : x ∈ ⨆ i, isoOpen (s i) := by rw [hs]; trivial
    obtain ⟨i,-⟩ := Opens.mem_iSup.mp hx
    exact ⟨i⟩
  have hpos := Fintype.card_pos_iff.mpr hne
  obtain ⟨N,hN⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hpos)
  let e : Fin (N+1) ≃ σ := ((Fintype.equivFin σ).trans (finCongr hN)).symm
  have ht : (⨆ i,isoOpen (s (e i))) = ⊤ := (e.iSup_comp (g := fun j => isoOpen (s j))).trans hs
  let k := p.appTop.hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom
  refine ⟨N,sectionsMorphism k (s ∘ e) ht,sectionsMorphism_reindex_closed _ s hs e ht,?_⟩
  change sectionsMorphism k (s ∘ e) ht ≫ projectiveBase = p
  exact (sectionsMorphism_over k (s ∘ e) ht).trans (SpecMaps.factor p)
theorem Surface.pointBlowup_exists (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) (r : ℕ) (p : Configuration S r) :
    Nonempty (PointBlowup S r p) := by
  classical
  let I := centreIdeal S r p
  let B := BlowupGluing.scheme I
  let π : B ⟶ S.scheme := BlowupGluing.projection I
  have hπ : IsBlowup I π := BlowupGluing.isBlowup I
  let : IsIntegral B := BlowupGluing.scheme_isIntegral I (S.centre_support_ne_top r p)
  let : IsProper π := BlowupGluing.projection_proper I
  let : IsProper (π ≫ S.structureMap) := inferInstance
  let : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace π
  let q : Fin r → (Spec (.of ℂ) ⟶ S.scheme) := fun i => (p.val i).left
  have hq : ∀ i, q i ≫ S.structureMap = 𝟙 _ := fun i => (p.val i).w
  have hd : Function.Injective (fun i => q i (⟨⊥,Ideal.isPrime_bot⟩ : Spec (.of ℂ))) :=
    p.property
  let : SmoothOfRelativeDimension 2 (π ≫ S.structureMap) :=
    FinitePointBlowup.smooth_finite_point_blowup q S.structureMap hq hd π hπ
  obtain ⟨J,ι,hJ⟩ := hπ.1
  obtain ⟨a,n,ha,hn,hA⟩ := hπ.ample_exceptional_twist L hL J ι hJ
  obtain ⟨N,e,he,hep⟩ := ((((L.pow a).pullback π).pow n).tensor J).projective_embedding
    (π ≫ S.structureMap) hA
  let T : Surface := ⟨B,π ≫ S.structureMap,inferInstance,inferInstance,N,e,he,hep⟩
  have hE i : InvertiblePullbackIdeal (q i).ker π :=
    FinitePointBlowup.exceptional_invertible q S.structureMap hq hd π hπ i
  choose E j hj using hE
  exact ⟨⟨T,π,rfl,hπ,E,j,hj⟩⟩
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 178: OAI.AlgebraicGeometry.Seshadri.Blowup.SchemeHartogs
section
namespace MaximalSeshadri.Hartogs
noncomputable section
open MvPolynomial
open scoped Pointwise
variable (K : Type) [Field K]
lemma variable_pow_dvd_iff {σ : Type} [DecidableEq σ]
    (i : σ) (m : ℕ) (p : MvPolynomial σ K) :
    X i ^ m ∣ p ↔ ∀ d : σ →₀ ℕ, d i < m → p.coeff d = 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_one_dvd_iff_modMonomial_eq_zero]
  constructor
  · intro h d hd
    have he : ¬ Finsupp.single i m ≤ d := by
      simpa only [Finsupp.single_le_iff] using (not_le.mpr hd)
    simp only [← MvPolynomial.coeff_modMonomial_of_not_le p he, h,
      MvPolynomial.coeff_zero, Finsupp.zero_apply]
  · intro h
    ext d
    by_cases hd : Finsupp.single i m ≤ d
    · simp [MvPolynomial.coeff_modMonomial_of_le p hd]
    · rw [MvPolynomial.coeff_modMonomial_of_not_le p hd, MvPolynomial.coeff_zero]
      exact h d (by simpa only [Finsupp.single_le_iff, not_le] using hd)
lemma power_variable_dvd_other_mul {σ : Type} [DecidableEq σ]
    (i j : σ) (hij : i ≠ j) (m n : ℕ) (p : MvPolynomial σ K)
    (hp : X i ^ m ∣ X j ^ n * p) : X i ^ m ∣ p := by
  rw [variable_pow_dvd_iff] at hp ⊢
  intro d hd
  have h := hp (Finsupp.single j n + d) (by simpa [Finsupp.single_eq_of_ne hij] using hd)
  rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul] at h
  exact h
lemma mem_smul_top_iff_dvd {A : Type*} [CommRing A] (x a : A) :
    a ∈ x • (⊤ : Submodule A A) ↔ x ∣ a := by
  simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
    smul_eq_mul, dvd_def, eq_comm]
lemma polynomial_power_sequence {σ : Type} [DecidableEq σ] (i j : σ)
    (hij : i ≠ j) (m n : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ K) [(X i : MvPolynomial σ K) ^ m, X j ^ n] := by
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_cons_iff]
  refine ⟨(isRegular_iff_ne_zero.mpr (pow_ne_zero m (X_ne_zero i))).isSMulRegular, ?_,
    RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro p hp
  rw [mem_smul_top_iff_dvd] at hp ⊢
  exact power_variable_dvd_other_mul K i j hij m n p hp
lemma flat_power_sequence {A : Type*} [CommRing A]
    [Algebra (MvPolynomial (Fin 2) K) A] [Module.Flat (MvPolynomial (Fin 2) K) A]
    (m n : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular A
      [(algebraMap (MvPolynomial (Fin 2) K) A (X 0))^m,
       (algebraMap (MvPolynomial (Fin 2) K) A (X 1))^n] := by
  simpa using (polynomial_power_sequence K (0 : Fin 2) 1 (by decide) m n).of_flat (S := A)
lemma flat_cancel_other_coordinate {A : Type*} [CommRing A]
    [Algebra (MvPolynomial (Fin 2) K) A] [Module.Flat (MvPolynomial (Fin 2) K) A]
    (m n : ℕ) (a : A)
    (h : (algebraMap (MvPolynomial (Fin 2) K) A (X 0))^m ∣
      (algebraMap (MvPolynomial (Fin 2) K) A (X 1))^n * a) :
    (algebraMap (MvPolynomial (Fin 2) K) A (X 0))^m ∣ a := by
  have hs := flat_power_sequence K (A := A) m n
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_cons_iff] at hs
  have ht := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hs.2.1 a
  simpa only [mem_smul_top_iff_dvd, smul_eq_mul] using ht (by
    simpa only [mem_smul_top_iff_dvd, smul_eq_mul] using h)
theorem flat_hartogs {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra (MvPolynomial (Fin 2) K) A] [Module.Flat (MvPolynomial (Fin 2) K) A]
    [Algebra A F] [IsFractionRing A F] (z : F)
    (hx : ∃ m : ℕ, ∃ a : A,
      algebraMap A F ((algebraMap (MvPolynomial (Fin 2) K) A (X 0))^m) * z = algebraMap A F a)
    (hy : ∃ n : ℕ, ∃ b : A,
      algebraMap A F ((algebraMap (MvPolynomial (Fin 2) K) A (X 1))^n) * z = algebraMap A F b) :
    ∃ c : A, algebraMap A F c = z := by
  obtain ⟨m, a, ha⟩ := hx
  obtain ⟨n, b, hb⟩ := hy
  let x : A := algebraMap (MvPolynomial (Fin 2) K) A (X 0)
  let y : A := algebraMap (MvPolynomial (Fin 2) K) A (X 1)
  have hc : y^n * a = x^m * b := by
    apply IsFractionRing.injective A F
    simp only [map_mul]
    change algebraMap A F (y^n) * algebraMap A F a =
      algebraMap A F (x^m) * algebraMap A F b
    rw [← ha, ← hb]
    ring
  obtain ⟨c, hc⟩ := flat_cancel_other_coordinate K m n a ⟨b, hc⟩
  refine ⟨c, ?_⟩
  have hx0 : x ≠ 0 := by
    have hr := (flat_power_sequence K (A := A) 1 0)
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hr
    have hi := hr.1
    simp only [pow_one] at hi
    intro hx0
    have he : x • (1 : A) = x • (0 : A) := by simp [hx0]
    exact one_ne_zero (hi he)
  have hxF : algebraMap A F (x^m) ≠ 0 :=
    fun h => pow_ne_zero m hx0 ((IsFractionRing.injective A F) (by simpa using h))
  apply mul_left_cancel₀ hxF
  rw [← map_mul, ← hc]
  exact ha.symm
end
end MaximalSeshadri.Hartogs
namespace MaximalSeshadri.Hartogs
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
variable (K : Type) [Field K] (X : Scheme) [IsIntegral X] [IsAffine X]
local instance : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
omit [IsAffine X] in
lemma functionField_restrict {U V : X.Opens} [Nonempty U] [Nonempty V]
    (h : U ≤ V) (s : Γ(X, V)) :
    X.germToFunctionField U (X.presheaf.map (homOfLE h).op s) =
      X.germToFunctionField V s :=
  X.presheaf.germ_res_apply (homOfLE h) _ _ s
omit [IsAffine X] in
lemma basicOpen_nonempty (x : Γ(X, ⊤)) (hx : x ≠ 0) : Nonempty (X.basicOpen x) := by
  by_contra h
  exact hx ((basicOpen_eq_bot_iff x).mp ((Opens.not_nonempty_iff_eq_bot _).mp (fun ⟨p, hp⟩ => h ⟨⟨p, hp⟩⟩)))
lemma coordinate_denominator {U : X.Opens} [Nonempty U] (s : Γ(X, U))
    (x : Γ(X, ⊤)) (hx : x ≠ 0) (h : X.basicOpen x ≤ U) :
    ∃ m : ℕ, ∃ a : Γ(X, ⊤),
      algebraMap Γ(X, ⊤) X.functionField (x^m) * X.germToFunctionField U s =
        algebraMap Γ(X, ⊤) X.functionField a := by
  let := basicOpen_nonempty X x hx
  let t : Γ(X, X.basicOpen x) := X.presheaf.map (homOfLE h).op s
  let q := IsLocalization.Away.sec x t
  refine ⟨q.2, q.1, ?_⟩
  have he := congrArg (X.germToFunctionField (X.basicOpen x))
    (IsLocalization.Away.sec_spec x t)
  change (X.germToFunctionField (X.basicOpen x)).hom
      (t * algebraMap Γ(X, ⊤) Γ(X, X.basicOpen x) (x^q.2)) =
    (X.germToFunctionField (X.basicOpen x)).hom
      (algebraMap Γ(X, ⊤) Γ(X, X.basicOpen x) q.1) at he
  rw [map_mul] at he
  change X.germToFunctionField (X.basicOpen x) t *
      X.germToFunctionField (X.basicOpen x)
        (X.presheaf.map (homOfLE (X.basicOpen_le x)).op (x^q.2)) =
    X.germToFunctionField (X.basicOpen x)
      (X.presheaf.map (homOfLE (X.basicOpen_le x)).op q.1) at he
  rw [functionField_restrict, functionField_restrict] at he
  dsimp only [t] at he
  rw [functionField_restrict] at he
  exact (mul_comm _ _).trans he
theorem affine_hartogs
    [Algebra (MvPolynomial (Fin 2) K) Γ(X, ⊤)]
    [Module.Flat (MvPolynomial (Fin 2) K) Γ(X, ⊤)]
    (U : X.Opens)
    (h0 : X.basicOpen (algebraMap (MvPolynomial (Fin 2) K) Γ(X, ⊤)
      (MvPolynomial.X 0)) ≤ U)
    (h1 : X.basicOpen (algebraMap (MvPolynomial (Fin 2) K) Γ(X, ⊤)
      (MvPolynomial.X 1)) ≤ U) (s : Γ(X, U)) :
    ∃! t : Γ(X, ⊤), X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op t = s := by
  let x : Γ(X, ⊤) := algebraMap (MvPolynomial (Fin 2) K) Γ(X, ⊤) (MvPolynomial.X 0)
  let y : Γ(X, ⊤) := algebraMap (MvPolynomial (Fin 2) K) Γ(X, ⊤) (MvPolynomial.X 1)
  have hreg := flat_power_sequence K (A := Γ(X, ⊤)) 1 1
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hreg
  have hx : x ≠ 0 := by
    intro he
    have hi := hreg.1
    simp only [pow_one] at hi
    apply one_ne_zero (hi (a₁ := (1 : Γ(X, ⊤))) (a₂ := 0) ?_)
    change x * 1 = x * 0
    simp [he]
  have hy : y ≠ 0 := by
    have hs := (polynomial_power_sequence K (1 : Fin 2) 0 (by decide) 1 1).of_flat
      (S := Γ(X, ⊤))
    simp only [List.map_cons, List.map_nil] at hs
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hs
    have hi := hs.1
    simp only [pow_one] at hi
    intro he
    apply one_ne_zero (hi (a₁ := (1 : Γ(X, ⊤))) (a₂ := 0) ?_)
    change y * 1 = y * 0
    simp [he]
  let : Nonempty U := (basicOpen_nonempty X x hx).map fun p => ⟨p.1, h0 p.2⟩
  let := functionField_isFractionRing_of_isAffineOpen X ⊤ (isAffineOpen_top X)
  obtain ⟨t, ht⟩ := flat_hartogs K (X.germToFunctionField U s)
    (coordinate_denominator X s x hx h0) (coordinate_denominator X s y hy h1)
  refine ⟨t, ?_, ?_⟩
  · apply X.germToFunctionField_injective U
    rw [functionField_restrict]
    exact ht
  · intro t' ht'
    apply X.germToFunctionField_injective ⊤
    change algebraMap Γ(X, ⊤) X.functionField t' =
      algebraMap Γ(X, ⊤) X.functionField t
    rw [ht]
    rw [← ht', functionField_restrict]
    rfl
end
end MaximalSeshadri.Hartogs
namespace MaximalSeshadri.Hartogs
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
variable {X B U : Scheme.{0}}
lemma open_appTop_injective [IsIntegral X] [Nonempty U]
    (j : U ⟶ X) [IsOpenImmersion j] : Function.Injective j.appTop := by
  let : Nonempty (j.opensRange ⊓ ⊤ : X.Opens) :=
    Nonempty.map (fun u : U => ⟨j u, ⟨⟨u, rfl⟩, trivial⟩⟩) inferInstance
  intro a b h
  apply map_injective_of_isIntegral X (homOfLE (show j.opensRange ⊓ ⊤ ≤ ⊤ from le_top))
  have he := congrArg (IsOpenImmersion.ΓIso j ⊤).hom h
  change (j.app ⊤ ≫ (IsOpenImmersion.ΓIso j ⊤).hom) a =
    (j.app ⊤ ≫ (IsOpenImmersion.ΓIso j ⊤).hom) b at he
  rwa [IsOpenImmersion.app_ΓIso_hom] at he
lemma restrict_topIso (V : X.Opens) :
    V.ι.appTop ≫ V.topIso.hom = X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op := by
  exact (X.presheaf.map_comp (homOfLE (x := V.ι ''ᵁ ⊤) le_top).op
    (eqToHom V.ι_image_top.symm).op).symm
theorem blowup_descend (K : Type) [Field K] [IsIntegral X] [IsAffine X] [IsIntegral B]
    [Algebra (MvPolynomial (Fin 2) K) Γ(X, ⊤)]
    [Module.Flat (MvPolynomial (Fin 2) K) Γ(X, ⊤)]
    {I : X.IdealSheafData} {π : B ⟶ X} (hπ : Geometry.IsBlowup I π)
    (hI : I.support ≠ ⊤)
    (h0 : X.basicOpen (algebraMap (MvPolynomial (Fin 2) K) Γ(X, ⊤)
      (MvPolynomial.X 0)) ≤ Geometry.centreComplement I)
    (h1 : X.basicOpen (algebraMap (MvPolynomial (Fin 2) K) Γ(X, ⊤)
      (MvPolynomial.X 1)) ≤ Geometry.centreComplement I)
    (s : Γ(B, ⊤)) : ∃! a : Γ(X, ⊤), π.appTop a = s := by
  let V := Geometry.centreComplement I
  let : Nonempty V.toScheme := Geometry.complement_nonempty hI
  let t : Γ(X, V) := V.topIso.hom (hπ.complementLift.appTop s)
  obtain ⟨a, ha, huniq⟩ := affine_hartogs K X V h0 h1 t
  have hae : π.appTop a = s := by
    apply open_appTop_injective hπ.complementLift
    apply (ConcreteCategory.bijective_of_isIso V.topIso.hom).injective
    change (π.appTop ≫ hπ.complementLift.appTop ≫ V.topIso.hom) a = t
    rw [← Category.assoc, ← Scheme.Hom.comp_appTop, Geometry.IsBlowup.complementLift_comp,
      restrict_topIso]
    exact ha
  refine ⟨a, hae, fun b hb => ?_⟩
  apply huniq b
  change (X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op) b = t
  rw [← restrict_topIso]
  rw [← Geometry.IsBlowup.complementLift_comp hπ, Scheme.Hom.comp_appTop]
  change V.topIso.hom (hπ.complementLift.appTop (π.appTop b)) = t
  rw [hb]
end
end MaximalSeshadri.Hartogs
end
end
section -- MOD 179: OAI.AlgebraicGeometry.Seshadri.Blowup.BlowupSectionDescent
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini
lemma IsBlowup.dominant {X B : Scheme.{0}} [IsIntegral X]
    {I : X.IdealSheafData} {π : B ⟶ X} (hπ : IsBlowup I π) (hI : I.support ≠ ⊤) :
    IsDominant π := by
  have hd : Dense (centreComplement I : Set X) :=
    (centreComplement I).isOpen.dense (by
      obtain ⟨x⟩ := complement_nonempty hI
      exact ⟨x.val,x.property⟩)
  let : IsDominant (centreComplement I).ι := Opens.isDominant_ι hd
  let : IsDominant (hπ.complementLift ≫ π) := by rw [hπ.complementLift_comp]; infer_instance
  exact IsDominant.of_comp hπ.complementLift π
lemma Surface.blowup_chart_app_surjective (S : Surface) {r : ℕ} (p : Configuration S r)
    {B : Scheme.{0}} [IsIntegral B] {π : B ⟶ S.scheme}
    (hπ : IsBlowup (centreIdeal S r p) π)
    (U : S.scheme.affineOpens) [Nonempty U.1]
    (t : Fin 2 → Γ(S.scheme,U.1))
    (het : (MvPolynomial.eval₂Hom (openScalars S.structureMap U.1) t).Etale)
    (ht : ∀ i, S.scheme.basicOpen (t i) ≤ centreComplement (centreIdeal S r p)) :
    Function.Surjective (π.app U.1) := by
  let X := U.1.toScheme
  let φ : MvPolynomial (Fin 2) ℂ →+* Γ(X,⊤) :=
    U.1.topIso.inv.hom.comp (MvPolynomial.eval₂Hom (openScalars S.structureMap U.1) t)
  let : Algebra (MvPolynomial (Fin 2) ℂ) Γ(X,⊤) := φ.toAlgebra
  let : Algebra.Etale (MvPolynomial (Fin 2) ℂ) Γ(X,⊤) :=
    RingHom.Etale.respectsIso.1 _ U.1.topIso.symm.commRingCatIsoToRingEquiv het
  let : Module.Flat (MvPolynomial (Fin 2) ℂ) Γ(X,⊤) := inferInstance
  have hI := support_comap_ne_top_of_open (centreIdeal S r p)
    (S.centre_support_ne_top r p) U.1.ι
  let : Nonempty (π ⁻¹ᵁ U.1).toScheme := (hπ.morphismRestrict U.1).nonempty_of_support_ne_top hI
  have hb (i : Fin 2) : X.basicOpen (algebraMap (MvPolynomial (Fin 2) ℂ) Γ(X,⊤) (MvPolynomial.X i)) ≤
      centreComplement ((centreIdeal S r p).comap U.1.ι) := by
    intro y hy hyc
    have hy' : U.1.ι y ∈ S.scheme.basicOpen (t i) := by
      rw [← U.1.ι_image_basicOpen_topIso_inv]
      refine ⟨y,?_,rfl⟩
      change y ∈ U.1.toScheme.basicOpen (U.1.topIso.inv
        ((MvPolynomial.eval₂Hom (openScalars S.structureMap U.1) t) (MvPolynomial.X i))) at hy
      change y ∈ U.1.toScheme.basicOpen (U.1.topIso.inv (t i))
      simpa only [MvPolynomial.eval₂Hom_X'] using hy
    rw [Scheme.IdealSheafData.support_comap] at hyc
    exact ht i hy' hyc
  intro s
  obtain ⟨a,ha,-⟩ := MaximalSeshadri.Hartogs.blowup_descend ℂ
    (hπ.morphismRestrict U.1) hI (hb 0) (hb 1) ((π ⁻¹ᵁ U.1).topIso.inv s)
  refine ⟨U.1.topIso.hom a,?_⟩
  apply (ConcreteCategory.bijective_of_isIso (π ⁻¹ᵁ U.1).topIso.inv).injective
  rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appTop,
    Scheme.Hom.resLE_app_top] at ha
  simpa only [Scheme.Hom.appLE_eq_app,CommRingCat.comp_apply] using ha
theorem Surface.blowup_structureMap_isIso (S : Surface) {r : ℕ} (p : Configuration S r)
    {B : Scheme.{0}} [IsIntegral B] {π : B ⟶ S.scheme} [QuasiCompact π]
    (hπ : IsBlowup (centreIdeal S r p) π) :
    IsIso (IdealModule.structureMap π) := by
  let : IsDominant π := hπ.dominant (S.centre_support_ne_top r p)
  let : IsSchemeTheoreticallyDominant π := .of_isDominant π
  have hm : Mono (IdealModule.structureMap π).val := by
    apply PresheafOfModules.mono_of_injective
    intro U
    exact π.app_injective U.unop
  let : Mono (IdealModule.structureMap π) :=
    (SheafOfModules.forget S.scheme.ringCatSheaf).mono_of_mono_map hm
  let F := SheafOfModules.toSheaf S.scheme.ringCatSheaf
  have hl : TopCat.Presheaf.IsLocallySurjective (F.map (IdealModule.structureMap π)).hom := by
    apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
    intro U s x hx
    obtain ⟨V,hxV,hVU,t,het,ht⟩ := S.hartogs_chart p U x hx
    let : Nonempty V.1 := ⟨⟨x,hxV⟩⟩
    obtain ⟨a,ha⟩ := S.blowup_chart_app_surjective p hπ V t het ht
      (((F.obj ((Scheme.Modules.pushforward π).obj (IdealModule.unit B))).obj.map
        (homOfLE hVU).op) s)
    exact ⟨V.1,hVU,⟨a,ha⟩,hxV⟩
  let : Epi (F.map (IdealModule.structureMap π)) :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp hl
  let : Epi (IdealModule.structureMap π) := F.epi_of_epi_map inferInstance
  exact isIso_of_mono_of_epi _
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 180: OAI.AlgebraicGeometry.Seshadri.Divisors.SectionCoefficientOrder
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective
variable {X : Scheme.{0}}
public def affineCoefficient {M : X.Modules} (U : X.affineOpens)
    (e : M.restrict U.1.ι ≅ O U.1.toScheme) (s : O X ⟶ M) : Γ(X,U.1) :=
  U.1.topIso.hom (coefficient e (restrictSection U.1.ι s))
lemma affineCoefficient_change {M : X.Modules} (U : X.affineOpens)
    (e f : M.restrict U.1.ι ≅ O U.1.toScheme) (s : O X ⟶ M) :
    Associated (affineCoefficient U e s) (affineCoefficient U f s) := by
  unfold affineCoefficient
  rw [coefficient_change e f, map_mul]
  exact associated_unit_mul_right _ _ ((frameChange e f).isUnit.map U.1.topIso.hom.hom)
lemma affineCoefficient_iso {M N : X.Modules} (U : X.affineOpens)
    (e : M.restrict U.1.ι ≅ O U.1.toScheme)
    (f : N.restrict U.1.ι ≅ O U.1.toScheme) (g : M ≅ N) (s : O X ⟶ M) :
    Associated (affineCoefficient U e s) (affineCoefficient U f (s ≫ g.hom)) := by
  have h := affineCoefficient_change U e
    ((Scheme.Modules.restrictFunctor U.1.ι).mapIso g ≪≫ f) s
  let restriction := Scheme.Modules.restrictFunctor U.1.ι
  let unitIso := Scheme.Modules.restrictUnitIso U.1.ι
  have composition :
      (unitIso.inv ≫ restriction.map s) ≫ restriction.map g.hom ≫ f.hom =
        (unitIso.inv ≫ restriction.map (s ≫ g.hom)) ≫ f.hom := by
    calc
      _ = unitIso.inv ≫ (restriction.map s ≫ restriction.map g.hom) ≫ f.hom :=
        (Category.assoc _ _ _).trans
          (congrArg (fun morphism => unitIso.inv ≫ morphism)
            (Category.assoc _ _ _).symm)
      _ = unitIso.inv ≫ restriction.map (s ≫ g.hom) ≫ f.hom :=
        congrArg (fun morphism => unitIso.inv ≫ morphism ≫ f.hom)
          (restriction.map_comp s g.hom).symm
      _ = _ := (Category.assoc _ _ _).symm
  have equality : affineCoefficient U (restriction.mapIso g ≪≫ f) s =
      affineCoefficient U f (s ≫ g.hom) :=
    congrArg (fun value => U.1.topIso.hom value) (congrArg endValue composition)
  exact equality ▸ h
lemma affineCoefficient_ne_zero [IsIntegral X] (L : LineBundle X)
    (U : X.affineOpens) [Nonempty U.1]
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (s : O X ⟶ L.sheaf) (hs : s ≠ 0) : affineCoefficient U e s ≠ 0 := by
  exact (isRegular_iff_ne_zero.mp (L.section_coefficient_regular s hs U e))
lemma coefficient_postcompose {Y : Scheme.{0}} {M N : Y.Modules}
    (e : M ≅ O Y) (f : N ≅ O Y) (s : O Y ⟶ M) (a : M ⟶ N) :
    coefficient f (s ≫ a) = coefficient e s * endValue (e.inv ≫ a ≫ f.hom) := by
  unfold coefficient
  rw [← endValue_comp]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
lemma associated_unit_middle {R : Type*} [CommMonoid R] (a b u : R) (hu : IsUnit u) :
    Associated (a*b) (b*(u*a)) := by
  rw [show b*(u*a) = u*(a*b) by ac_rfl]
  exact associated_unit_mul_right _ _ hu
lemma affineCoefficient_sectionMultiply (L M : LineBundle X) (U : X.affineOpens)
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (f : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (g : (L.tensor M).sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (s : O X ⟶ L.sheaf) (t : O X ⟶ M.sheaf) :
    Associated (affineCoefficient U e s * affineCoefficient U f t)
      (affineCoefficient U g (t ≫ sectionMultiply L M s)) := by
  apply Associated.trans _ (affineCoefficient_change U (tensorFrame L M U.1 e f) g _)
  let multiplication : M.sheaf ⟶ (L.tensor M).sheaf := sectionMultiply L M s
  let restriction := Scheme.Modules.restrictFunctor U.1.ι
  let unitIso := Scheme.Modules.restrictUnitIso U.1.ι
  let tensorTrivialization : (L.tensor M).sheaf.restrict U.1.ι ≅ O U.1.toScheme :=
    tensorFrame L M U.1 e f
  have restrictedComposition : restrictSection U.1.ι (t ≫ multiplication) =
      restrictSection U.1.ι t ≫ restriction.map multiplication :=
    (congrArg (fun morphism => unitIso.inv ≫ morphism)
      (restriction.map_comp t multiplication)).trans (Category.assoc _ _ _).symm
  have he : coefficient (tensorFrame L M U.1 e f)
      (restrictSection U.1.ι (t ≫ sectionMultiply L M s)) =
      coefficient f (restrictSection U.1.ι t) *
        (endValue (tensorUnitTwist M U.1 f).hom * coefficient e (restrictSection U.1.ι s)) := by
    calc
      _ = coefficient tensorTrivialization
          (restrictSection U.1.ι t ≫ restriction.map multiplication) :=
        congrArg (coefficient tensorTrivialization) restrictedComposition
      _ = coefficient f (restrictSection U.1.ι t) *
          endValue (f.inv ≫ restriction.map multiplication ≫ tensorTrivialization.hom) :=
        coefficient_postcompose f tensorTrivialization _ _
      _ = coefficient f (restrictSection U.1.ι t) *
          endValue ((tensorUnitTwist M U.1 f).hom ≫ (restrictSection U.1.ι s ≫ e.hom)) :=
        congrArg (fun morphism : O U.1.toScheme ⟶ O U.1.toScheme =>
          coefficient f (restrictSection U.1.ι t) * endValue morphism)
          (tensor_multiply_framed L M s U.1 e f)
      _ = _ := congrArg (coefficient f (restrictSection U.1.ι t) * ·)
        (endValue_comp _ _)
  have equality : affineCoefficient U tensorTrivialization (t ≫ multiplication) =
      affineCoefficient U f t *
        (U.1.topIso.hom (endValue (tensorUnitTwist M U.1 f).hom) * affineCoefficient U e s) :=
    (congrArg (fun value => U.1.topIso.hom value) he).trans
      (by simp only [map_mul, affineCoefficient])
  exact equality.symm ▸ associated_unit_middle
    (U.1.topIso.hom (coefficient e (restrictSection U.1.ι s)))
    (U.1.topIso.hom (coefficient f (restrictSection U.1.ι t)))
    (U.1.topIso.hom (endValue (tensorUnitTwist M U.1 f).hom))
    (((end_isIso_iff _).mp (tensorUnitTwist M U.1 f).isIso_hom).map
      U.1.topIso.hom.hom)
lemma affineCoefficient_power (L : LineBundle X) (U : X.affineOpens)
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (s : O X ⟶ L.sheaf) (n : ℕ)
    (f : (L.pow n).sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    Associated ((affineCoefficient U e s)^n)
      (affineCoefficient U f (powerSection s n)) := by
  apply Associated.trans _ (affineCoefficient_change U (localPowerFrame U.1 e n) f _)
  have equality : affineCoefficient U (localPowerFrame U.1 e n) (powerSection s n) =
      U.1.topIso.hom (endValue (powerRestrictionUnit U.1 n).hom) *
        (affineCoefficient U e s) ^ n :=
    (congrArg (fun value => U.1.topIso.hom value)
      (local_powerSection_coefficient U.1 e s n)).trans
        (by simp only [map_mul, map_pow, affineCoefficient])
  exact equality.symm ▸ associated_unit_mul_right _ _
    ((local_powerSection_coefficient_unit U.1 n).map U.1.topIso.hom.hom)
lemma affineCoefficient_division (L : LineBundle X) (U : X.affineOpens)
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme) (d n : ℕ)
    (s : O X ⟶ (L.pow d).sheaf) (t : O X ⟶ (L.pow n).sheaf) :
    Associated
      (affineCoefficient U (localPowerFrame U.1 e d) s *
       affineCoefficient U (localPowerFrame U.1 e n) t)
      (affineCoefficient U (localPowerFrame U.1 e (d+n))
        (t ≫ sectionMultiply (L.pow d) (L.pow n) s ≫ (linePowerAdd L d n).inv)) := by
  exact (affineCoefficient_sectionMultiply (L.pow d) (L.pow n) U _ _
    (tensorFrame (L.pow d) (L.pow n) U.1 (localPowerFrame U.1 e d)
      (localPowerFrame U.1 e n)) s t).trans
    (affineCoefficient_iso U _ _ (linePowerAdd L d n).symm _)
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 181: OAI.AlgebraicGeometry.Seshadri.Geometry.EtaleDimension
section
noncomputable section
section
namespace MaximalSeshadri.EtaleDimension
noncomputable section
open IsLocalRing
lemma local_unramified_dimension_le (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S]
    [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] :
    ringKrullDim S ≤ ringKrullDim R := by
  have hm := Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)
  have h := Ideal.height_le_height_add_of_liesOver (maximalIdeal R) (maximalIdeal S)
  rw [hm, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h
  have H : ((maximalIdeal S).height : WithBot ℕ∞) ≤ (maximalIdeal R).height := by exact_mod_cast h
  simpa only [maximalIdeal_height_eq_ringKrullDim] using H
lemma etale_dimension_le (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] :
    ringKrullDim S ≤ ringKrullDim R := by
  apply (ringKrullDim_le_iff_height_le _).mpr
  intro q hq
  let := hq
  let p := q.under R
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let : Algebra Rp Sq := Localization.AtPrime.algebraOfLiesOver p q
  let : Algebra.EssFiniteType Rp Sq := Algebra.EssFiniteType.of_comp R Rp Sq
  let : Algebra.FormallyUnramified R Sq := Algebra.FormallyUnramified.comp R S Sq
  let : Algebra.FormallyUnramified Rp Sq := Algebra.FormallyUnramified.of_restrictScalars R Rp Sq
  have H := local_unramified_dimension_le Rp Sq
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p Rp,
    IsLocalization.AtPrime.ringKrullDim_eq_height q Sq] at H
  exact H.trans ((ringKrullDim_le_iff_height_le _).mp le_rfl inferInstance)
lemma etale_polynomial_dimension_le (K S ι : Type*) [Field K] [CommRing S] [Finite ι]
    [Algebra (MvPolynomial ι K) S] [Algebra.Etale (MvPolynomial ι K) S] :
    ringKrullDim S ≤ (Nat.card ι : WithBot ℕ∞) := by
  let := Fintype.ofFinite ι
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing (MvPolynomial ι K) S
  have h := etale_dimension_le (MvPolynomial ι K) S
  simpa only [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    zero_add, ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card, WithBot.coe_natCast] using h
lemma etale_surface_dimension_le (K S : Type*) [Field K] [CommRing S]
    [Algebra (MvPolynomial (Fin 2) K) S]
    [Algebra.Etale (MvPolynomial (Fin 2) K) S] : ringKrullDim S ≤ 2 := by
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin 2) K) S
  have h := etale_dimension_le (MvPolynomial (Fin 2) K) S
  simpa [MvPolynomial.ringKrullDim_of_isNoetherianRing] using h
end
end MaximalSeshadri.EtaleDimension
end
end
end
end
section -- MOD 182: OAI.AlgebraicGeometry.Seshadri.Geometry.EtaleLowerDimension
section
namespace MaximalSeshadri.EtaleDimension
noncomputable section
open IsLocalRing
lemma polynomial_point_height (K : Type*) [Field K] (n : ℕ)
    (f : MvPolynomial (Fin n) K →ₐ[K] K) : (RingHom.ker f).height = n := by
  induction n with
  | zero =>
    have h := Ideal.height_le_ringKrullDim_of_ne_top (R := MvPolynomial (Fin 0) K)
      (RingHom.ker_ne_top f)
    simp only [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
      Nat.cast_zero, zero_add] at h
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_zero] at h
    have hh : (RingHom.ker f).height ≤ 0 := WithBot.coe_le_coe.mp h
    simpa only [Nat.cast_zero] using le_antisymm hh (bot_le : 0 ≤ (RingHom.ker f).height)
  | succ n ih =>
    let e := MvPolynomial.finSuccEquiv K n
    let g : Polynomial (MvPolynomial (Fin n) K) →ₐ[K] K := f.comp e.symm.toAlgHom
    let h : MvPolynomial (Fin n) K →ₐ[K] K := g.comp (Polynomial.CAlgHom (R := K))
    let : (RingHom.ker g).IsMaximal := RingHom.ker_isMaximal_of_surjective g
      (fun k => ⟨algebraMap K _ k,g.commutes k⟩)
    let : (RingHom.ker g).LiesOver (RingHom.ker h) := ⟨by rfl⟩
    have H := Polynomial.height_eq_height_add_one (RingHom.ker h) (RingHom.ker g)
    have he : (RingHom.ker g).height = (RingHom.ker f).height :=
      e.symm.toRingEquiv.height_comap (RingHom.ker f)
    rw [he,ih h] at H
    simpa only [Nat.cast_add,Nat.cast_one] using H
lemma polynomial_point_height_finite (K ι : Type*) [Field K] [Fintype ι]
    (f : MvPolynomial ι K →ₐ[K] K) : (RingHom.ker f).height = Fintype.card ι := by
  let e := MvPolynomial.renameEquiv K (Fintype.equivFin ι)
  have h := polynomial_point_height K (Fintype.card ι) (f.comp e.symm.toAlgHom)
  have he : (RingHom.ker (f.comp e.symm.toAlgHom)).height = (RingHom.ker f).height :=
    e.symm.toRingEquiv.height_comap (RingHom.ker f)
  rwa [he] at h
theorem etale_principal_dimension_lower (K S ι : Type*) [Field K] [CommRing S]
    [Fintype ι] [Algebra K S] [Algebra (MvPolynomial ι K) S]
    [IsScalarTower K (MvPolynomial ι K) S] [Algebra.Etale (MvPolynomial ι K) S]
    (f : S →ₐ[K] K) (r : S) (hr : f r = 0) :
    (Fintype.card ι : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ Ideal.span {r}) + 1 := by
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing (MvPolynomial ι K) S
  let g : MvPolynomial ι K →ₐ[K] S := IsScalarTower.toAlgHom K (MvPolynomial ι K) S
  let p := RingHom.ker (f.comp g)
  let P := RingHom.ker f
  let : p.IsPrime := RingHom.ker_isPrime (f.comp g)
  let : P.IsPrime := RingHom.ker_isPrime f
  let : P.LiesOver p := ⟨by rfl⟩
  have H := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P
  have hh : p.height ≤ P.height := H ▸ le_add_of_nonneg_right bot_le
  rw [show p.height = Fintype.card ι from polynomial_point_height_finite K ι (f.comp g)] at hh
  have hh' : (Fintype.card ι : WithBot ℕ∞) ≤ (P.height : WithBot ℕ∞) := by exact_mod_cast hh
  exact hh'.trans (Ideal.height_le_ringKrullDim_quotient_add_one hr)
end
end MaximalSeshadri.EtaleDimension
end
end
section -- MOD 183: OAI.AlgebraicGeometry.Seshadri.Geometry.IntegralImage
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
variable {X Y : Scheme.{0}}
lemma integral_scheme_image (f : X ⟶ Y) [QuasiCompact f] [IsIntegral X] : IsIntegral f.image := by
  let (chart : f.ker.subschemeCover.openCover.I₀) :
      AlgebraicGeometry.IsReduced (f.ker.subschemeCover.openCover.X chart) := by
    change Y.affineOpens at chart
    let : _root_.IsReduced (Γ(Y,chart.1) ⧸ f.ker.ideal chart) := by
      rw [Scheme.Hom.ker_apply]
      exact isReduced_of_injective (RingHom.kerLift (f.app chart.1).hom)
        (RingHom.kerLift_injective (f.app chart.1).hom)
    change IsReduced (Spec (.of (Γ(Y,chart.1) ⧸ f.ker.ideal chart)))
    infer_instance
  let : IsReduced f.image := IsReduced.of_openCover f.image f.ker.subschemeCover.openCover
  have hi : IsIrreducible (Set.range f.toImage) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (X := X)).image f.toImage
        f.toImage.continuous.continuousOn
  let : IrreducibleSpace f.image := (irreducibleSpace_def _).mpr (by
    change IsIrreducible (Set.univ : Set f.image)
    rw [← f.toImage.denseRange.closure_range]
    exact hi.closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced _
lemma residue_image_integral (X : Scheme.{0}) (x : X) :
    IsIntegral (X.fromSpecResidueField x).image := integral_scheme_image _
lemma residue_image_range (X : Scheme.{0}) (x : X) :
    Set.range (X.fromSpecResidueField x).imageι = closure {x} := by
  rw [Scheme.Hom.imageι, Scheme.IdealSheafData.range_subschemeι,
    Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField]
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 184: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.LocalDimension
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry TopologicalSpace Order
lemma scheme_dimension_eq_point_dimension (X : Scheme) :
    topologicalKrullDim X = Order.krullDim X :=
  Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))
lemma scheme_dimension_le_of_neighborhoods (X : Scheme) (d : WithBot ℕ∞)
    (h : ∀ x : X, ∃ (U : Scheme) (f : U ⟶ X), IsOpenImmersion f ∧
      x ∈ Set.range f ∧ topologicalKrullDim U ≤ d) : topologicalKrullDim X ≤ d := by
  rw [scheme_dimension_eq_point_dimension, Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro x
  obtain ⟨U,f,hf,⟨y,rfl⟩,hd⟩ := h x
  let := hf
  rw [AlgebraicGeometry.coheight_eq_of_isOpenImmersion]
  exact (Order.coheight_le_krullDim y).trans ((scheme_dimension_eq_point_dimension U) ▸ hd)
lemma subscheme_dimension_le_of_affine_neighborhoods {X : Scheme}
    (I : X.IdealSheafData) (d : WithBot ℕ∞)
    (h : ∀ x : I.subscheme, ∃ U : X.affineOpens, I.subschemeι x ∈ U.1 ∧
      ringKrullDim (Γ(X,U.1) ⧸ I.ideal U) ≤ d) :
    topologicalKrullDim I.subscheme ≤ d := by
  apply scheme_dimension_le_of_neighborhoods
  intro x
  obtain ⟨U,hx,hd⟩ := h x
  let := I.subschemeCover.map_prop U
  refine ⟨_, I.subschemeCover.f U,inferInstance,?_,?_⟩
  · change x ∈ (I.subschemeCover.f U).opensRange
    rw [I.opensRange_subschemeCover_map]
    exact hx
  · exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).le.trans hd
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 185: OAI.AlgebraicGeometry.Seshadri.Divisors.SectionComponent
section
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.SectionOpens MaximalSeshadri.ProjectiveBertini
variable {X Y : Scheme.{0}}
lemma pullback_zero_of_range (L : LineBundle X) (s : O X ⟶ L.sheaf)
    (f : Y ⟶ X) [IsIntegral Y] (h : ∀ y, f y ∉ isoOpen s) :
    pullbackSection f s = 0 := by
  let pulledSection : O Y ⟶ (L.pullback f).sheaf := pullbackSection f s
  have htopen : isoOpen pulledSection = f ⁻¹ᵁ isoOpen s := pullback_isoOpen_eq L s f
  change pulledSection = 0
  by_contra hn
  apply (L.pullback f).isoOpen_ne_bot pulledSection hn
  rw [htopen]
  apply bot_unique
  intro y hy
  exact (h y hy).elim
lemma affineCoefficient_basicOpen (L : LineBundle X) (s : O X ⟶ L.sheaf)
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    X.basicOpen (affineCoefficient U e s) = U.1 ⊓ isoOpen s := by
  rw [← Scheme.Opens.ι_image_basicOpen_topIso_inv]
  have he : U.1.topIso.inv (affineCoefficient U e s) =
      coefficient e (restrictSection U.1.ι s) := by
    exact ConcreteCategory.congr_hom U.1.topIso.hom_inv_id _
  rw [he,← preimage_isoOpen s U.1.ι e]
  ext x
  change (∃ q : U.1.toScheme, q.1 ∈ isoOpen s ∧ q.1 = x) ↔ _
  constructor
  · rintro ⟨q,hq,rfl⟩; exact ⟨q.property,hq⟩
  · rintro ⟨hx,hq⟩; exact ⟨⟨x,hx⟩,hq,rfl⟩
lemma Surface.annihilated_subscheme_dimension (S : Surface)
    (L : LineBundle S.scheme) (s : O S.scheme ⟶ L.sheaf) (hs : s ≠ 0)
    (I : S.scheme.IdealSheafData) (hi : pullbackSection I.subschemeι s = 0) :
    topologicalKrullDim I.subscheme ≤ 1 := by
  apply subscheme_dimension_le_of_affine_neighborhoods
  intro x
  obtain ⟨U,hx,-,e,t,het⟩ := S.etale_line_frame_inside L ⊤ (I.subschemeι x) (by trivial)
  let : Nonempty U.1 := ⟨⟨_,hx⟩⟩
  let φ := MvPolynomial.eval₂Hom (openScalars S.structureMap U.1) t
  let : Algebra (MvPolynomial (Fin 2) ℂ) Γ(S.scheme,U.1) := φ.toAlgebra
  let : Algebra.Etale (MvPolynomial (Fin 2) ℂ) Γ(S.scheme,U.1) := het
  have hd := MaximalSeshadri.EtaleDimension.etale_surface_dimension_le ℂ Γ(S.scheme,U.1)
  let a := affineCoefficient U e s
  have ha : a ≠ 0 := (isRegular_iff_ne_zero).mp (L.section_coefficient_regular s hs U e)
  have ham : a ∈ I.ideal U := pullback_zero_coefficient_mem S.structureMap I L s hi U e
  refine ⟨U,hx,ENat.WithBot.add_le_add_one_right_iff.mp ?_⟩
  exact (ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk (I.ideal U))
    Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
      (Ideal.Quotient.eq_zero_iff_mem.mpr ham)).trans hd
lemma residue_image_one_le (X : Scheme.{0}) (x y : X) (hxy : x ⤳ y) (hne : x ≠ y) :
    1 ≤ topologicalKrullDim (X.fromSpecResidueField x).image := by
  let f := (X.fromSpecResidueField x).imageι
  have hx : x ∈ Set.range f := (residue_image_range X x).symm ▸ subset_closure (Set.mem_singleton x)
  have hy : y ∈ Set.range f := (residue_image_range X x).symm ▸ hxy.mem_closure
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  rw [scheme_dimension_eq_point_dimension,Order.one_le_krullDim_iff]
  refine ⟨b,a,lt_iff_le_not_ge.mpr ⟨?_,?_⟩⟩
  · apply Scheme.le_iff_specializes.mpr
    apply f.isEmbedding.isInducing.specializes_iff.mp
    rwa [ha,hb]
  · intro he
    apply hne
    have hba : y ⤳ x := by
      have H := (Scheme.le_iff_specializes.mp he).map f.continuous
      rwa [ha,hb] at H
    exact (hxy.antisymm hba).eq
theorem Surface.section_contains_curve (S : Surface) (L : LineBundle S.scheme)
    (s : O S.scheme ⟶ L.sheaf) (hs : s ≠ 0)
    (U : S.scheme.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (t : Fin 2 → Γ(S.scheme,U.1))
    (het : (MvPolynomial.eval₂Hom (openScalars S.structureMap U.1) t).Etale)
    (ρ : letI := (openScalars S.structureMap U.1).toAlgebra; Γ(S.scheme,U.1) →ₐ[ℂ] ℂ)
    (hρ : ρ (affineCoefficient U e s) = 0) :
    ∃ C : IntegralCurve S, pullbackSection C.embedding s = 0 := by
  classical
  let := (openScalars S.structureMap U.1).toAlgebra
  let φ := MvPolynomial.eval₂Hom (openScalars S.structureMap U.1) t
  let : Algebra (MvPolynomial (Fin 2) ℂ) Γ(S.scheme,U.1) := φ.toAlgebra
  let : IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) Γ(S.scheme,U.1) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext z
      change openScalars S.structureMap U.1 z = φ (MvPolynomial.C z)
      simp [φ])
  let : Algebra.Etale (MvPolynomial (Fin 2) ℂ) Γ(S.scheme,U.1) := het
  let a := affineCoefficient U e s
  let J := Ideal.span {a}
  have hd := MaximalSeshadri.EtaleDimension.etale_principal_dimension_lower ℂ Γ(S.scheme,U.1)
    (Fin 2) ρ a hρ
  have hd' : 1 ≤ ringKrullDim (Γ(S.scheme,U.1) ⧸ J) := by
    apply ENat.WithBot.add_le_add_one_right_iff.mp
    convert hd using 1
    norm_num [J]
  rw [ringKrullDim_quotient,Order.one_le_krullDim_iff] at hd'
  obtain ⟨x,y,hxy⟩ := hd'
  let z := U.2.fromSpec x.val
  let w := U.2.fromSpec y.val
  have hzw : z ⤳ w :=
    ((PrimeSpectrum.le_iff_specializes x.val y.val).mp hxy.le).map U.2.fromSpec.continuous
  have hne : z ≠ w := by
    let : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
    have hinj : Function.Injective U.2.fromSpec := U.2.fromSpec.isOpenEmbedding.injective
    intro h
    exact hxy.ne (Subtype.ext (hinj h))
  have hz : z ∉ isoOpen s := by
    intro h
    have hxU : z ∈ U.1 := by
      have H := Set.mem_range_self (f := U.2.fromSpec) x.val
      rwa [U.2.range_fromSpec] at H
    have H : z ∈ S.scheme.basicOpen a := by
      rw [affineCoefficient_basicOpen L s U e]; exact ⟨hxU,h⟩
    have H' : x.val ∈ PrimeSpectrum.basicOpen a := by
      rw [← U.2.fromSpec_preimage_basicOpen]
      exact H
    exact H' (x.property (Ideal.subset_span (Set.mem_singleton a)))
  let g := S.scheme.fromSpecResidueField z
  let := residue_image_integral S.scheme z
  have hzero : pullbackSection g.imageι s = 0 := by
    apply pullback_zero_of_range L s
    intro q
    have hq : g.imageι q ∈ closure {z} :=
      (residue_image_range S.scheme z) ▸ Set.mem_range_self q
    exact closure_minimal (Set.singleton_subset_iff.mpr hz) (isoOpen s).isOpen.isClosed_compl hq
  have hdim : topologicalKrullDim g.image = 1 := le_antisymm
    (S.annihilated_subscheme_dimension L s hs g.ker hzero)
    (residue_image_one_le S.scheme z w hzw hne)
  exact ⟨⟨g.image,g.imageι,inferInstance,inferInstance,hdim⟩,hzero⟩
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 186: OAI.AlgebraicGeometry.Seshadri.Analytic.PolynomialCharts
section
noncomputable section
section
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {𝕜 ι E : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
public def polynomialDifferential (L : ι → E →L[𝕜] 𝕜) (p : MvPolynomial ι 𝕜) (x : E) :
    E →L[𝕜] 𝕜 := ∑ i, eval (fun i => L i x) (pderiv i p) • L i
lemma polynomialDifferential_C (L : ι → E →L[𝕜] 𝕜) (c : 𝕜) (x : E) :
    polynomialDifferential L (C c) x = 0 := by
  ext v
  simp [polynomialDifferential]
lemma polynomialDifferential_add (L : ι → E →L[𝕜] 𝕜) (p q : MvPolynomial ι 𝕜) (x : E) :
    polynomialDifferential L (p + q) x =
      polynomialDifferential L p x + polynomialDifferential L q x := by
  ext v
  simp [polynomialDifferential, add_mul, Finset.sum_add_distrib]
lemma polynomialDifferential_mul (L : ι → E →L[𝕜] 𝕜) (p q : MvPolynomial ι 𝕜) (x : E) :
    polynomialDifferential L (p * q) x =
      eval (fun i => L i x) p • polynomialDifferential L q x +
        eval (fun i => L i x) q • polynomialDifferential L p x := by
  ext v
  simp [polynomialDifferential, Derivation.leibniz, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum]
lemma polynomialDifferential_X (L : ι → E →L[𝕜] 𝕜) (i : ι) (x : E) :
    polynomialDifferential L (X i) x = L i := by
  classical
  ext v
  simp [polynomialDifferential, pderiv_X, Pi.single_apply, apply_ite, ite_apply]
theorem hasFDerivAt_polynomialEval (L : ι → E →L[𝕜] 𝕜) (p : MvPolynomial ι 𝕜) (x : E) :
    HasFDerivAt (fun y => eval (fun i => L i y) p) (polynomialDifferential L p x) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [polynomialDifferential_C] using hasFDerivAt_const (𝕜 := 𝕜) c x
  | add p q hp hq =>
      simpa [polynomialDifferential_add, Pi.add_def] using hp.add hq
  | mul_X p i hp =>
      simpa [polynomialDifferential_mul, polynomialDifferential_X, Pi.mul_def] using
        hp.mul ((L i).hasFDerivAt (x := x))
theorem analyticAt_polynomial_eval (p : MvPolynomial ι 𝕜) (x : ι → 𝕜) :
    AnalyticAt 𝕜 (fun y => eval y p) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using analyticAt_const (𝕜 := 𝕜) (E := ι → 𝕜) (v := c) (x := x)
  | add p q hp hq => simpa [Pi.add_def] using hp.add hq
  | mul_X p i hp =>
      simpa [Pi.mul_def] using hp.mul ((ContinuousLinearMap.proj (R := 𝕜) i).analyticAt x)
end
end MaximalSeshadri.AlgebraicJets
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open scoped BigOperators Matrix
variable {F ι σ : Type*} [Field F] [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
public def augmentedLinear (j : σ → ι) (J : Matrix σ ι F) :
    (ι → F) →ₗ[F] ((σ → F) × ({i : ι // i ∉ Set.range j} → F)) :=
  (Matrix.toLin' J).prod (LinearMap.pi fun i => LinearMap.proj i.val)
omit [Fintype σ] [DecidableEq σ] in
lemma augmentedLinear_apply (j : σ → ι) (J : Matrix σ ι F) (v : ι → F) :
    augmentedLinear j J v = (J.mulVec v, fun i => v i.val) := rfl
theorem augmentedLinear_bijective (j : σ → ι) (hj : Function.Injective j)
    (J : Matrix σ ι F) (hJ : IsUnit (J.submatrix id j).det) :
    Function.Bijective (augmentedLinear j J) := by
  classical
  have hinj : Function.Injective (augmentedLinear j J) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hfree (i : ι) (hi : i ∉ Set.range j) : v i = 0 := by
      exact congrFun (congrArg Prod.snd hv) ⟨i, hi⟩
    have hsel : (J.submatrix id j).mulVec (v ∘ j) = 0 := by
      ext i
      calc
        _ = (J.mulVec v) i := Fintype.sum_of_injective j hj
          (fun k => J i (j k) * v (j k)) (fun k => J i k * v k)
          (fun k hk => by rw [hfree k hk, mul_zero]) (fun _ => rfl)
        _ = 0 := congrFun (congrArg Prod.fst hv) i
    have hm : v ∘ j = 0 := by
      apply (Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr hJ))
      simpa using hsel
    ext i
    by_cases hi : i ∈ Set.range j
    · obtain ⟨k, rfl⟩ := hi
      exact congrFun hm k
    · exact hfree i hi
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
  rw [Module.finrank_pi, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi]
  have hc := Fintype.card_congr (Equiv.ofInjective j hj)
  have hd := Fintype.card_congr (Equiv.Set.sumCompl (Set.range j))
  rw [Fintype.card_sum] at hd
  have he : Fintype.card {i : ι // i ∉ Set.range j} =
      Fintype.card ↥(Set.range j)ᶜ := Fintype.card_congr (Equiv.refl _)
  omega
variable {S : Type*} [CommRing S] [Algebra F S]
omit [Fintype ι] [DecidableEq ι] in
theorem submersive_jacobian_at_point
    (P : Algebra.SubmersivePresentation F S ι σ) (ρ : S →ₐ[F] F) :
    IsUnit (Matrix.det (Matrix.of fun i k : σ => MvPolynomial.eval (fun a => ρ (P.val a))
      (MvPolynomial.pderiv (P.map k) (P.relation i)))) := by
  classical
  have h := P.jacobian_isUnit.map ρ.toRingHom
  rw [P.jacobian_eq_jacobiMatrix_det] at h
  have he (f : MvPolynomial ι F) :
      ρ (MvPolynomial.aeval P.val f) =
        MvPolynomial.eval (fun a => ρ (P.val a)) f := by
    change (ρ.comp (MvPolynomial.aeval P.val)) f = _
    rw [MvPolynomial.comp_aeval]
    rfl
  rw [P.algebraMap_apply] at h
  change IsUnit (ρ (MvPolynomial.aeval P.val P.jacobiMatrix.det)) at h
  rw [he, RingHom.map_det] at h
  have heq : (MvPolynomial.eval (fun a => ρ (P.val a))).mapMatrix P.jacobiMatrix =
      (Matrix.of fun i k : σ => MvPolynomial.eval (fun a => ρ (P.val a))
        (MvPolynomial.pderiv (P.map k) (P.relation i)))ᵀ := by
    ext i k
    simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, Matrix.transpose_apply]
  rw [heq, Matrix.det_transpose] at h
  exact h
end
end MaximalSeshadri.AlgebraicJets
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open scoped BigOperators Matrix ContDiff
open MvPolynomial
variable {F ι σ S : Type*} [RCLike F] [Fintype ι] [Fintype σ]
  [DecidableEq ι] [DecidableEq σ] [CommRing S] [Algebra F S]
public def augmentedPolynomial (P : Algebra.SubmersivePresentation F S ι σ) (x : ι → F) :
    (σ → F) × ({i : ι // i ∉ Set.range P.map} → F) :=
  ((fun a => eval x (P.relation a)), fun i => x i.val)
public def augmentedDerivative (P : Algebra.SubmersivePresentation F S ι σ) (x : ι → F) :
    (ι → F) →L[F] ((σ → F) × ({i : ι // i ∉ Set.range P.map} → F)) :=
  (augmentedLinear P.map (Matrix.of fun i a => eval x (pderiv a (P.relation i)))).toContinuousLinearMap
omit [DecidableEq σ] in
lemma augmentedPolynomial_hasFDerivAt (P : Algebra.SubmersivePresentation F S ι σ)
    (x : ι → F) : HasFDerivAt (augmentedPolynomial P) (augmentedDerivative P x) x := by
  have h₁ := (hasFDerivAt_pi.mpr fun i : σ =>
    hasFDerivAt_polynomialEval (fun a : ι => ContinuousLinearMap.proj (R := F) a)
      (P.relation i) x)
  have h₂ : HasFDerivAt (fun y : ι → F => fun i : {i : ι // i ∉ Set.range P.map} => y i.val)
      (ContinuousLinearMap.pi fun i : {i : ι // i ∉ Set.range P.map} =>
        ContinuousLinearMap.proj (R := F) i.val) x :=
    hasFDerivAt_pi.mpr fun i => (ContinuousLinearMap.proj (R := F) i.val).hasFDerivAt (x := x)
  apply (h₁.prodMk h₂).congr_fderiv
  ext v
  all_goals simp [augmentedDerivative, augmentedLinear, polynomialDifferential,
    Matrix.mulVec, dotProduct]
omit [DecidableEq σ] in
lemma augmentedPolynomial_analyticAt (P : Algebra.SubmersivePresentation F S ι σ)
    (x : ι → F) : AnalyticAt F (augmentedPolynomial P) x := by
  exact (AnalyticAt.pi fun i => analyticAt_polynomial_eval (P.relation i) x).prod
    (AnalyticAt.pi fun i => (ContinuousLinearMap.proj (R := F) i.val).analyticAt x)
public def augmentedDerivativeEquiv (P : Algebra.SubmersivePresentation F S ι σ)
    (ρ : S →ₐ[F] F) :
    (ι → F) ≃L[F] ((σ → F) × ({i : ι // i ∉ Set.range P.map} → F)) :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective
    (augmentedLinear P.map (Matrix.of fun i a => eval (fun a => ρ (P.val a))
      (pderiv a (P.relation i))))
    (augmentedLinear_bijective P.map P.map_inj _ (submersive_jacobian_at_point P ρ)))
theorem exists_analytic_augmented_inverse
    (P : Algebra.SubmersivePresentation F S ι σ) (ρ : S →ₐ[F] F) :
    ∃ ψ : ((σ → F) × ({i : ι // i ∉ Set.range P.map} → F)) → (ι → F),
      ψ (augmentedPolynomial P (fun a => ρ (P.val a))) = (fun a => ρ (P.val a)) ∧
      AnalyticAt F ψ (augmentedPolynomial P (fun a => ρ (P.val a))) ∧
      ∀ᶠ y in nhds (augmentedPolynomial P (fun a => ρ (P.val a))),
        augmentedPolynomial P (ψ y) = y := by
  let x : ι → F := fun a => ρ (P.val a)
  let f := augmentedPolynomial P
  let e' := augmentedDerivativeEquiv P ρ
  have hd : HasFDerivAt f (e' : (ι → F) →L[F] _) x := by
    convert! augmentedPolynomial_hasFDerivAt P x using 1
  have hc : ContDiffAt F ω f x := (augmentedPolynomial_analyticAt P x).contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let e := hc.toOpenPartialHomeomorph f hd hn
  let ψ := hc.localInverse hd hn
  refine ⟨ψ, hc.localInverse_apply_image hd hn, (hc.to_localInverse hd hn).analyticAt, ?_⟩
  have hm : f x ∈ e.target := hc.image_mem_toOpenPartialHomeomorph_target hd hn
  filter_upwards [e.open_target.mem_nhds hm] with y hy
  exact e.right_inv hy
end
end MaximalSeshadri.AlgebraicJets
end
end
end
end
section -- MOD 187: OAI.AlgebraicGeometry.Seshadri.Analytic.PointCharts
section
noncomputable section
section
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open MvPolynomial
variable {F S ι σ : Type*} [CommRing F] [CommRing S] [Algebra F S]
public def presentationPoint (P : Algebra.Presentation F S ι σ)
    (x : ι → F) (hx : ∀ i, eval x (P.relation i) = 0) : S →ₐ[F] F :=
  (Ideal.Quotient.liftₐ P.ker (aeval x) (by
    change P.ker ≤ RingHom.ker (aeval x).toRingHom
    rw [← P.span_range_relation_eq_ker]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change aeval x (P.relation i) = 0
    simpa using hx i)).comp (P.quotientEquiv.restrictScalars F).symm.toAlgHom
lemma presentationPoint_apply (P : Algebra.Presentation F S ι σ)
    (x : ι → F) (hx : ∀ i, eval x (P.relation i) = 0) (s : S) :
    presentationPoint P x hx s = eval x (P.σ s) := by
  simp [presentationPoint]
lemma presentationPoint_aeval (P : Algebra.Presentation F S ι σ)
    (x : ι → F) (hx : ∀ i, eval x (P.relation i) = 0) (f : MvPolynomial ι F) :
    presentationPoint P x hx (aeval P.val f) = eval x f := by
  have he : (P.quotientEquiv.restrictScalars F).symm (aeval P.val f) =
      Ideal.Quotient.mk P.ker f := by
    apply (P.quotientEquiv.restrictScalars F).injective
    simp
  simp only [presentationPoint, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [he]
  simp
lemma presentationPoint_val (P : Algebra.Presentation F S ι σ)
    (x : ι → F) (hx : ∀ i, eval x (P.relation i) = 0) (i : ι) :
    presentationPoint P x hx (P.val i) = x i := by
  simpa using presentationPoint_aeval P x hx (X i)
lemma evaluation_relations (P : Algebra.Presentation F S ι σ) (ρ : S →ₐ[F] F) (i : σ) :
    eval (fun a => ρ (P.val a)) (P.relation i) = 0 := by
  have he : aeval (fun a => ρ (P.val a)) = ρ.comp (aeval P.val) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp
  change aeval (fun a => ρ (P.val a)) (P.relation i) = 0
  rw [he]
  simp
lemma presentationPoint_at_point (P : Algebra.Presentation F S ι σ) (ρ : S →ₐ[F] F) :
    presentationPoint P (fun a => ρ (P.val a)) (evaluation_relations P ρ) = ρ := by
  ext s
  obtain ⟨f, rfl⟩ := P.aeval_val_surjective s
  rw [presentationPoint_aeval]
  change aeval (fun a => ρ (P.val a)) f = _
  rw [← MvPolynomial.comp_aeval]
  rfl
end
noncomputable section
open MvPolynomial
open scoped BigOperators Matrix ContDiff
variable {F ι σ S : Type*} [RCLike F] [Fintype ι] [Fintype σ]
  [DecidableEq ι] [DecidableEq σ] [CommRing S] [Algebra F S]
theorem exists_analytic_zero_chart
    (P : Algebra.SubmersivePresentation F S ι σ) (ρ : S →ₐ[F] F) :
    ∃ γ : ({i : ι // i ∉ Set.range P.map} → F) → (ι → F),
      γ (fun i => ρ (P.val i.val)) = (fun a => ρ (P.val a)) ∧
      AnalyticAt F γ (fun i => ρ (P.val i.val)) ∧
      ∀ᶠ z in nhds (fun i : {i : ι // i ∉ Set.range P.map} => ρ (P.val i.val)),
        (∀ i, eval (γ z) (P.relation i) = 0) ∧ (∀ i, γ z i.val = z i) := by
  obtain ⟨ψ, hbase, han, hinv⟩ := exists_analytic_augmented_inverse P ρ
  have he : augmentedPolynomial P (fun a => ρ (P.val a)) =
      (0, fun i : {i : ι // i ∉ Set.range P.map} => ρ (P.val i.val)) := by
    ext a
    · exact evaluation_relations P.toPresentation ρ a
    · rfl
  rw [he] at hbase han hinv
  let γ : ({i : ι // i ∉ Set.range P.map} → F) → (ι → F) := fun z => ψ (0, z)
  have hz : AnalyticAt F (fun z : ({i : ι // i ∉ Set.range P.map} → F) =>
      ((0 : σ → F), z)) (fun i => ρ (P.val i.val)) :=
    analyticAt_const.prod analyticAt_id
  refine ⟨γ, hbase, han.comp hz, ?_⟩
  filter_upwards [hz.continuousAt.eventually hinv] with z hz'
  constructor
  · intro i
    exact congrArg (fun y => y.1 i) hz'
  · intro i
    exact congrArg (fun y => y.2 i) hz'
theorem exists_analytic_point_chart
    (P : Algebra.SubmersivePresentation F S ι σ) (ρ : S →ₐ[F] F) :
    ∃ q : ({i : ι // i ∉ Set.range P.map} → F) → (S →ₐ[F] F),
      q (fun i => ρ (P.val i.val)) = ρ ∧
      (∀ s : S, AnalyticAt F (fun z => q z s) (fun i => ρ (P.val i.val))) ∧
      ∀ᶠ z in nhds (fun i : {i : ι // i ∉ Set.range P.map} => ρ (P.val i.val)),
        ∀ i, q z (P.val i.val) = z i := by
  classical
  obtain ⟨γ, hbase, han, hrel⟩ := exists_analytic_zero_chart P ρ
  let q : ({i : ι // i ∉ Set.range P.map} → F) → (S →ₐ[F] F) := fun z =>
    if h : ∀ i, eval (γ z) (P.relation i) = 0 then
      presentationPoint P.toPresentation (γ z) h else ρ
  have heq : ∀ᶠ z in nhds (fun i : {i : ι // i ∉ Set.range P.map} => ρ (P.val i.val)),
      ∀ s, q z s = eval (γ z) (P.σ s) := by
    filter_upwards [hrel] with z hz
    intro s
    simp only [q, dif_pos hz.1]
    exact presentationPoint_apply P.toPresentation (γ z) hz.1 s
  refine ⟨q, ?_, ?_, ?_⟩
  · have hzero : ∀ i, eval (γ (fun i => ρ (P.val i.val))) (P.relation i) = 0 := by
      rw [hbase]
      exact evaluation_relations P.toPresentation ρ
    simp only [q, dif_pos hzero]
    simpa only [hbase] using presentationPoint_at_point P.toPresentation ρ
  · intro s
    have h := (analyticAt_polynomial_eval (P.σ s) _).comp han
    apply h.congr
    filter_upwards [heq] with z hz
    exact (hz s).symm
  · filter_upwards [hrel] with z hz
    intro i
    simp only [q, dif_pos hz.1]
    rw [presentationPoint_val]
    exact hz.2 i
end
end MaximalSeshadri.AlgebraicJets
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open scoped Topology ContDiff
open MvPolynomial
variable {ι σ S : Type*} [Fintype ι] [Fintype σ]
  [DecidableEq ι] [DecidableEq σ] [CommRing S] [Algebra ℂ S]
theorem exists_binary_point_chart
    (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (e : {i : ι // i ∉ Set.range P.map} ≃ Fin 2) (ρ : S →ₐ[ℂ] ℂ) :
    ∃ q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ), q 0 = ρ ∧
      (∀ s : S, AnalyticAt ℂ (fun z => q z s) 0) ∧
      ∀ᶠ z in 𝓝 0, ∀ i : Fin 2,
        q z (P.val (e.symm i)) = ρ (P.val (e.symm i)) +
          (if i = 0 then z.2 else z.1) := by
  obtain ⟨q₀, hbase, han, hc⟩ := exists_analytic_point_chart P ρ
  let α (z : ℂ × ℂ) (i : {i : ι // i ∉ Set.range P.map}) :=
    ρ (P.val i) + (if e i = 0 then z.2 else z.1)
  have hα : AnalyticAt ℂ α 0 := by
    apply AnalyticAt.pi
    intro i
    apply AnalyticAt.add analyticAt_const
    by_cases h : e i = 0
    · simpa only [if_pos h] using (analyticAt_snd (𝕜 := ℂ) (p := (0 : ℂ × ℂ)))
    · simpa only [if_neg h] using (analyticAt_fst (𝕜 := ℂ) (p := (0 : ℂ × ℂ)))
  have hα₀ : α 0 = (fun i : {i : ι // i ∉ Set.range P.map} => ρ (P.val i)) := by
    ext i
    simp [α]
  refine ⟨fun z => q₀ (α z), ?_, ?_, ?_⟩
  · change q₀ (α 0) = ρ
    rw [hα₀, hbase]
  · intro s
    have h : AnalyticAt ℂ (fun z => q₀ z s) (α 0) := by
      rw [hα₀]
      exact han s
    exact h.comp hα
  · have hcp : ∀ᶠ z in 𝓝 (α 0), ∀ i, q₀ z (P.val i.val) = z i := by
      rw [hα₀]
      exact hc
    have hpull := hα.continuousAt.eventually hcp
    filter_upwards [hpull] with z hz
    intro i
    simpa [α] using hz (e.symm i)
end
end MaximalSeshadri.AlgebraicJets
end
end
end
end
section -- MOD 188: OAI.AlgebraicGeometry.Seshadri.Geometry.LocalQuadratic
section
noncomputable section
section
namespace MaximalSeshadri.QuadraticJets
noncomputable section
open MvPolynomial IsLocalRing
local instance {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] (f : R →+* S) : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
lemma pair_square_eq (A : Type*) [CommRing A] (x y : A) :
    (Ideal.span ({x,y} : Set A)) ^ 2 = Ideal.span ({x^2,x*y,y^2} : Set A) := by
  rw [pow_two, Ideal.span_pair_mul_span_pair]
  congr 1
  ext t
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, pow_two, mul_comm y x]
  tauto
lemma mem_pair_square {A : Type*} [CommRing A] (x y f : A)
    (hf : f ∈ (Ideal.span ({x,y} : Set A)) ^ 2) :
    ∃ a b c : A, f = a*x^2 + b*x*y + c*y^2 := by
  rw [pair_square_eq, Ideal.mem_span_insert] at hf
  obtain ⟨a, g, hg, hfg⟩ := hf
  obtain ⟨b,c,hg⟩ := Ideal.mem_span_pair.mp hg
  refine ⟨a,b,c,?_⟩
  rw [← hg] at hfg
  simpa only [mul_add, add_assoc, mul_assoc] using hfg
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  [Algebra (MvPolynomial (Fin 2) K) A] [IsScalarTower K (MvPolynomial (Fin 2) K) A]
theorem etale_coordinates_generate_local [Algebra.Etale (MvPolynomial (Fin 2) K) A]
    (ρ : A →ₐ[K] K)
    (hρ : ∀ i : Fin 2, ρ (algebraMap (MvPolynomial (Fin 2) K) A (X i)) = 0) :
    maximalIdeal (Localization.AtPrime (RingHom.ker ρ)) = Ideal.span
      (Set.range fun i : Fin 2 => algebraMap A (Localization.AtPrime (RingHom.ker ρ))
        (algebraMap (MvPolynomial (Fin 2) K) A (X i))) := by
  let R := MvPolynomial (Fin 2) K
  let q := RingHom.ker ρ
  let p := q.under R
  have hp : p = idealOfVars (Fin 2) K := by
    rw [MaximalSeshadri.AlgebraicJets.idealOfVars_eq_ker_constantCoeff]
    change RingHom.ker (ρ.toRingHom.comp (algebraMap R A)) = _
    have heq : ρ.toRingHom.comp (algebraMap R A) = constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, constantCoeff_C]
        change ρ (algebraMap R A (algebraMap K R c)) = c
        rw [← IsScalarTower.algebraMap_apply K R A]
        exact ρ.commutes c
      · intro i
        simp only [RingHom.comp_apply, constantCoeff_X]
        change ρ (algebraMap (MvPolynomial (Fin 2) K) A (X i)) = 0
        exact hρ i
    rw [heq]
  let Rp := Localization.AtPrime p
  let Aq := Localization.AtPrime q
  let : Algebra Rp Aq := Localization.AtPrime.algebraOfLiesOver p q
  let : Algebra.EssFiniteType Rp Aq := Algebra.EssFiniteType.of_comp R Rp Aq
  let : Algebra.FormallyEtale R Aq := Algebra.FormallyEtale.comp R A Aq
  let : Algebra.FormallyEtale Rp Aq := Algebra.FormallyEtale.of_restrictScalars (R := R)
  have hmax : (maximalIdeal Rp).map (algebraMap Rp Aq) = maximalIdeal Aq :=
    Algebra.FormallyUnramified.map_maximalIdeal
  rw [← hmax, ← IsLocalization.AtPrime.map_eq_maximalIdeal p Rp, Ideal.map_map,
    ← IsScalarTower.algebraMap_eq R Rp Aq, hp, idealOfVars, Ideal.map_span]
  congr 1
  rw [← Set.range_comp]
  congr 1
theorem etale_quadratic_local [Algebra.Etale (MvPolynomial (Fin 2) K) A]
    (ρ : A →ₐ[K] K)
    (hρ : ∀ i : Fin 2, ρ (algebraMap (MvPolynomial (Fin 2) K) A (X i)) = 0)
    (f : A) (hf : f ∈ (RingHom.ker ρ)^2) :
    let B := Localization.AtPrime (RingHom.ker ρ)
    let x := algebraMap A B (algebraMap (MvPolynomial (Fin 2) K) A (X 0))
    let y := algebraMap A B (algebraMap (MvPolynomial (Fin 2) K) A (X 1))
    ∃ a b c : B, algebraMap A B f = a*x^2 + b*x*y + c*y^2 := by
  dsimp only
  apply mem_pair_square
  have hm := etale_coordinates_generate_local ρ hρ
  have hr (g : Fin 2 → Localization.AtPrime (RingHom.ker ρ)) :
      Set.range g = {g 0,g 1} := by
    ext t
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hr] at hm
  rw [← hm, ← IsLocalization.AtPrime.map_eq_maximalIdeal (RingHom.ker ρ), ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hf
theorem etale_quadratic_neighborhood [Algebra.Etale (MvPolynomial (Fin 2) K) A]
    (ρ : A →ₐ[K] K)
    (hρ : ∀ i : Fin 2, ρ (algebraMap (MvPolynomial (Fin 2) K) A (X i)) = 0)
    (f : A) (hf : f ∈ (RingHom.ker ρ)^2) :
    let x := algebraMap (MvPolynomial (Fin 2) K) A (X 0)
    let y := algebraMap (MvPolynomial (Fin 2) K) A (X 1)
    ∃ d a b c : A, ρ d ≠ 0 ∧ d*f = a*x^2 + b*x*y + c*y^2 := by
  dsimp only
  let B := Localization.AtPrime (RingHom.ker ρ)
  let x := algebraMap (MvPolynomial (Fin 2) K) A (X 0)
  let y := algebraMap (MvPolynomial (Fin 2) K) A (X 1)
  have hmem : algebraMap A B f ∈
      ((Ideal.span ({x,y} : Set A))^2).map (algebraMap A B) := by
    rw [Ideal.map_pow, Ideal.map_span]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rw [pair_square_eq, Ideal.mem_span_insert]
    obtain ⟨a,b,c,heq⟩ := etale_quadratic_local ρ hρ f hf
    refine ⟨a, b*(algebraMap A B x * algebraMap A B y) +
      c*(algebraMap A B y)^2, Ideal.mem_span_pair.mpr ⟨b,c,rfl⟩, ?_⟩
    simpa only [add_assoc, mul_assoc] using heq
  obtain ⟨d, hd, hdf⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (RingHom.ker ρ).primeCompl B _ f).mp hmem
  obtain ⟨a,b,c,heq⟩ := mem_pair_square x y _ hdf
  exact ⟨d,a,b,c,hd,heq⟩
theorem etale_linear_neighborhood [Algebra.Etale (MvPolynomial (Fin 2) K) A]
    (ρ : A →ₐ[K] K)
    (hρ : ∀ i : Fin 2, ρ (algebraMap (MvPolynomial (Fin 2) K) A (X i)) = 0)
    (f : A) (hf : ρ f = 0) :
    let x := algebraMap (MvPolynomial (Fin 2) K) A (X 0)
    let y := algebraMap (MvPolynomial (Fin 2) K) A (X 1)
    ∃ d a b : A, ρ d ≠ 0 ∧ d*f = a*x + b*y := by
  let B := Localization.AtPrime (RingHom.ker ρ)
  let x := algebraMap (MvPolynomial (Fin 2) K) A (X 0)
  let y := algebraMap (MvPolynomial (Fin 2) K) A (X 1)
  have heq : (Ideal.span ({x,y} : Set A)).map (algebraMap A B) = maximalIdeal B := by
    rw [etale_coordinates_generate_local ρ hρ, Ideal.map_span]
    simp only [Set.image_insert_eq, Set.image_singleton]
    congr 1
    ext t
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hmem : algebraMap A B f ∈ (Ideal.span ({x,y} : Set A)).map (algebraMap A B) := by
    rw [heq, ← IsLocalization.AtPrime.map_eq_maximalIdeal (RingHom.ker ρ)]
    exact Ideal.mem_map_of_mem _ hf
  obtain ⟨d,hd,hdf⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (RingHom.ker ρ).primeCompl B _ f).mp hmem
  obtain ⟨a,b,heq⟩ := Ideal.mem_span_pair.mp hdf
  exact ⟨d,a,b,hd,heq.symm⟩
end
end MaximalSeshadri.QuadraticJets
end
end
end
end
section -- MOD 189: OAI.AlgebraicGeometry.Seshadri.Jets.EtaleAnalytic
section
noncomputable section
section
namespace MaximalSeshadri.QuadraticJets
noncomputable section
open MvPolynomial
open scoped Topology ContDiff
variable {A : Type} [CommRing A] [Algebra ℂ A]
  [Algebra (MvPolynomial (Fin 2) ℂ) A] [IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) A]
  [Algebra.Etale (MvPolynomial (Fin 2) ℂ) A]
theorem etale_tangent_separates
    (ρ : A →ₐ[ℂ] ℂ)
    (hρ : ∀ i : Fin 2, ρ (algebraMap (MvPolynomial (Fin 2) ℂ) A (X i)) = 0)
    (q : (ℂ × ℂ) → (A →ₐ[ℂ] ℂ)) (hq₀ : q 0 = ρ)
    (hq : ∀ s : A, AnalyticAt ℂ (fun z => q z s) 0)
    (v : ℂ × ℂ)
    (hv : ∀ i : Fin 2, fderiv ℂ (fun z => q z (algebraMap (MvPolynomial (Fin 2) ℂ) A (X i))) 0 v = 0) :
    ∀ s : A, fderiv ℂ (fun z => q z s) 0 v = 0 := by
  intro s
  let x := algebraMap (MvPolynomial (Fin 2) ℂ) A (X 0)
  let y := algebraMap (MvPolynomial (Fin 2) ℂ) A (X 1)
  let f := s - algebraMap ℂ A (ρ s)
  have hf : ρ f = 0 := by simp [f]
  obtain ⟨d,a,b,hd,heq⟩ := etale_linear_neighborhood ρ hρ f hf
  have hfun : (fun z => q z d * (q z s - ρ s)) =
      (fun z => q z a * q z x + q z b * q z y) := by
    funext z
    have h := congrArg (q z) heq
    simpa [f, x, y] using h
  have hD := (hq d).differentiableAt.hasFDerivAt.mul
    ((hq s).differentiableAt.hasFDerivAt.sub_const (ρ s))
  change HasFDerivAt (fun z => q z d * (q z s - ρ s)) _ _ at hD
  rw [hfun] at hD
  have hE := ((hq a).differentiableAt.hasFDerivAt.mul
    (hq x).differentiableAt.hasFDerivAt).add
    ((hq b).differentiableAt.hasFDerivAt.mul (hq y).differentiableAt.hasFDerivAt)
  have hh := congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L v) (hD.unique hE)
  simp only [hq₀, hρ 0, hρ 1, x, y, sub_self, add_zero,
    add_apply, smul_apply, smul_eq_mul,
    hv 0, hv 1, mul_zero, zero_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left hd
theorem etale_coordinates_analytic_inverse
    (ρ : A →ₐ[ℂ] ℂ)
    (hρ : ∀ i : Fin 2, ρ (algebraMap (MvPolynomial (Fin 2) ℂ) A (X i)) = 0)
    (q : (ℂ × ℂ) → (A →ₐ[ℂ] ℂ)) (hq₀ : q 0 = ρ)
    (hq : ∀ s : A, AnalyticAt ℂ (fun z => q z s) 0)
    (u w : A)
    (hu : ∀ᶠ z in 𝓝 0, q z u = ρ u + z.1)
    (hw : ∀ᶠ z in 𝓝 0, q z w = ρ w + z.2) :
    ∃ ψ : (ℂ × ℂ) → (ℂ × ℂ), ψ 0 = 0 ∧ AnalyticAt ℂ ψ 0 ∧
      (∀ᶠ z in 𝓝 0, ∀ i : Fin 2,
        q (ψ z) (algebraMap (MvPolynomial (Fin 2) ℂ) A (X i)) =
          if i = 0 then z.2 else z.1) ∧
      (∃ e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), HasFDerivAt ψ (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) 0) ∧
      ∃ V : Set (ℂ × ℂ), IsOpen V ∧ 0 ∈ V ∧ Set.InjOn ψ V := by
  let F : (ℂ × ℂ) → (ℂ × ℂ) := fun z =>
    (q z (algebraMap (MvPolynomial (Fin 2) ℂ) A (X 1)),
      q z (algebraMap (MvPolynomial (Fin 2) ℂ) A (X 0)))
  have hF₀ : F 0 = 0 := by simp [F, hq₀, hρ]
  have hF : AnalyticAt ℂ F 0 := (hq _).prod (hq _)
  have hinj : Function.Injective (fderiv ℂ F 0) := by
    change Function.Injective (fderiv ℂ F 0).toLinearMap
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hder := ((hq (algebraMap (MvPolynomial (Fin 2) ℂ) A (X 1))).differentiableAt.hasFDerivAt).prodMk
      ((hq (algebraMap (MvPolynomial (Fin 2) ℂ) A (X 0))).differentiableAt.hasFDerivAt)
    have hder' := hder.fderiv
    change fderiv ℂ F 0 = _ at hder'
    rw [hder'] at hv
    have hc : ∀ i : Fin 2, fderiv ℂ (fun z => q z (algebraMap (MvPolynomial (Fin 2) ℂ) A (X i))) 0 v = 0 := by
      intro i
      fin_cases i
      · exact congrArg Prod.snd hv
      · exact congrArg Prod.fst hv
    have hs := etale_tangent_separates ρ hρ q hq₀ hq v hc
    have hdu : HasFDerivAt (fun z => q z u) (ContinuousLinearMap.fst ℂ ℂ ℂ) 0 := by
      exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.const_add (ρ u)).congr_of_eventuallyEq hu
    have hdw : HasFDerivAt (fun z => q z w) (ContinuousLinearMap.snd ℂ ℂ ℂ) 0 := by
      exact ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.const_add (ρ w)).congr_of_eventuallyEq hw
    apply Prod.ext
    · change (ContinuousLinearMap.fst ℂ ℂ ℂ) v = 0
      rw [← hdu.fderiv]
      exact hs u
    · change (ContinuousLinearMap.snd ℂ ℂ ℂ) v = 0
      rw [← hdw.fderiv]
      exact hs w
  have hbij : Function.Bijective (fderiv ℂ F 0) :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℂ F 0).toLinearMap)).mp hinj⟩
  let e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    (LinearEquiv.ofBijective (fderiv ℂ F 0).toLinearMap hbij).toContinuousLinearEquiv
  have hder : HasFDerivAt F (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) 0 := hF.differentiableAt.hasFDerivAt
  have hcont : ContDiffAt ℂ ω F 0 := hF.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let T := hcont.toOpenPartialHomeomorph F hder hn
  let ψ := hcont.localInverse hder hn
  have hψ₀ : ψ 0 = 0 := by simpa only [hF₀] using hcont.localInverse_apply_image hder hn
  have hψ : AnalyticAt ℂ ψ 0 := by simpa only [hF₀] using (hcont.to_localInverse hder hn).analyticAt
  have ht : (0 : ℂ × ℂ) ∈ T.target := by
    simpa only [hF₀] using hcont.image_mem_toOpenPartialHomeomorph_target hder hn
  have hright : ∀ᶠ z in 𝓝 0, F (ψ z) = z := by
    filter_upwards [T.open_target.mem_nhds ht] with z hz
    exact T.right_inv hz
  refine ⟨ψ,hψ₀,hψ,?_,⟨e.symm, ?_⟩,T.target,T.open_target,ht,T.symm.injOn⟩
  swap
  · have hderψ : HasFDerivAt F (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (ψ 0) := by
      simpa only [hψ₀] using hder
    have hc := hderψ.comp (0 : ℂ × ℂ) hψ.differentiableAt.hasFDerivAt
    have hi : HasFDerivAt (fun z => F (ψ z)) (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 :=
      (hasFDerivAt_id (0 : ℂ × ℂ)).congr_of_eventuallyEq hright
    have heq := hc.unique hi
    apply hψ.differentiableAt.hasFDerivAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    apply e.injective
    simpa using DFunLike.congr_fun heq v
  filter_upwards [T.open_target.mem_nhds ht] with z hz
  have heq := T.right_inv hz
  change F (ψ z) = z at heq
  intro i
  fin_cases i
  · simpa [F] using congrArg Prod.snd heq
  · simpa [F] using congrArg Prod.fst heq
end
end MaximalSeshadri.QuadraticJets
end
end
end
end
section -- MOD 190: OAI.AlgebraicGeometry.Seshadri.Geometry.EtaleRealization
section
noncomputable section
section
namespace MaximalSeshadri.QuadraticJets
noncomputable section
open MvPolynomial MaximalSeshadri.AlgebraicJets
open scoped Topology
lemma polynomial_binary_standardSmooth :
    Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ (MvPolynomial (Fin 2) ℂ) := by
  let b := KaehlerDifferential.mvPolynomialBasis ℂ (Fin 2)
  have : Algebra.IsStandardSmooth ℂ (MvPolynomial (Fin 2) ℂ) :=
    Algebra.IsStandardSmooth.of_basis_kaehlerDifferential b (by
      rintro _ ⟨i,rfl⟩
      exact ⟨X i, (KaehlerDifferential.mvPolynomialBasis_apply ℂ (Fin 2) i).symm⟩)
  rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth]
  rw [rank_eq_card_basis b]
  simp
variable {A : Type} [CommRing A] [Algebra ℂ A]
  [Algebra (MvPolynomial (Fin 2) ℂ) A] [IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) A]
  [Algebra.Etale (MvPolynomial (Fin 2) ℂ) A]
theorem exists_etale_analytic_chart
    (ρ : A →ₐ[ℂ] ℂ)
    (hρ : ∀ i : Fin 2, ρ (algebraMap (MvPolynomial (Fin 2) ℂ) A (X i)) = 0) :
    ∃ q : (ℂ × ℂ) → (A →ₐ[ℂ] ℂ), q 0 = ρ ∧
      (∀ s : A, AnalyticAt ℂ (fun z => q z s) 0) ∧
      ∀ᶠ z in 𝓝 0, ∀ i : Fin 2,
        q z (algebraMap (MvPolynomial (Fin 2) ℂ) A (X i)) =
          if i = 0 then z.2 else z.1 := by
  classical
  have : Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ (MvPolynomial (Fin 2) ℂ) :=
    polynomial_binary_standardSmooth
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin 2) ℂ) A :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp inferInstance
  have : Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ A :=
    Algebra.IsStandardSmoothOfRelativeDimension.trans 2 0 ℂ (MvPolynomial (Fin 2) ℂ) A
  obtain ⟨ι,σ,hσ,hι,P,hP⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := 2) (R := ℂ) (S := A)
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype σ := Fintype.ofFinite σ
  have hcard : Fintype.card {i : ι // i ∉ Set.range P.map} = 2 := by
    rw [← hP]
    change Fintype.card ((Set.range P.map)ᶜ : Set ι) = P.dimension
    simp only [Algebra.Presentation.dimension, Nat.card_eq_fintype_card,
      Fintype.card_compl_set, Set.card_range_of_injective P.map_inj]
  let e : {i : ι // i ∉ Set.range P.map} ≃ Fin 2 :=
    Fintype.equivFinOfCardEq hcard
  obtain ⟨q,hq₀,hq,hcoord⟩ := exists_binary_point_chart P e ρ
  have hu : ∀ᶠ z in 𝓝 0, q z (P.val (e.symm 1)) = ρ (P.val (e.symm 1)) + z.1 := by
    filter_upwards [hcoord] with z hz
    simpa using hz 1
  have hw : ∀ᶠ z in 𝓝 0, q z (P.val (e.symm 0)) = ρ (P.val (e.symm 0)) + z.2 := by
    filter_upwards [hcoord] with z hz
    simpa using hz 0
  obtain ⟨ψ,hψ₀,hψ,hψcoord,-,-⟩ :=
    etale_coordinates_analytic_inverse ρ hρ q hq₀ hq _ _ hu hw
  refine ⟨fun z => q (ψ z), by simp [hψ₀,hq₀], ?_, hψcoord⟩
  intro s
  exact (hq s).comp_of_eq hψ hψ₀
end
end MaximalSeshadri.QuadraticJets
end
end
end
end
section -- MOD 191: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.IdealEquation
section
namespace MaximalSeshadri.InvertibleLocal
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open MaximalSeshadri.Geometry MaximalSeshadri.Frames
variable {X : Scheme.{0}}
lemma presented_frame_equation (I : X.IdealSheafData) (J : LineBundle X)
    (ι : J.sheaf ⟶ O X) (h : PresentsPullbackIdeal I (𝟙 X) J ι)
    (U : X.affineOpens) (e : J.sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    I.ideal U = Ideal.span {U.1.topIso.hom (endValue (e.inv ≫
      (Scheme.Modules.restrictFunctor U.1.ι).map ι ≫
        (Scheme.Modules.restrictUnitIso U.1.ι).hom))} := by
  let g : O U.1.toScheme ⟶ O U.1.toScheme :=
    e.inv ≫ restrictedInclusion J ι U.1.ι
  have H : ((I.comap (𝟙 X)).comap U.1.ι).ideal ⟨⊤,isAffineOpen_top _⟩ =
      Ideal.span {endValue g} := by
    change _ = Ideal.span {UnitEndomorphism.equation g ⊤}
    rw [← UnitEndomorphism.image_principal g ⊤,
      ← restricted_image_on_chart J ι h U.1.ι ⟨⊤,isAffineOpen_top _⟩ U
        (by simpa only [Scheme.Opens.ι_image_top,Scheme.Hom.id_preimage] using
          (le_rfl : U.1 ≤ U.1))]
    ext r
    change (∃ s, (restrictedInclusion J ι U.1.ι).val.app (op ⊤) s = r) ↔
      ∃ s, (restrictedInclusion J ι U.1.ι).val.app (op ⊤) (e.inv.val.app (op ⊤) s) = r
    constructor
    · rintro ⟨s,hs⟩
      refine ⟨e.hom.val.app (op ⊤) s,?_⟩
      have ht : e.inv.val.app (op ⊤) (e.hom.val.app (op ⊤) s) = s :=
        congrArg (fun k : J.sheaf.restrict U.1.ι ⟶ J.sheaf.restrict U.1.ι =>
          k.val.app (op ⊤) s) e.hom_inv_id
      rw [ht]; exact hs
    · rintro ⟨s,hs⟩
      exact ⟨e.inv.val.app (op ⊤) s,hs⟩
  rw [Scheme.IdealSheafData.comap_id,IdealPullback.comap_ι_top] at H
  have H' := congrArg (Ideal.map U.1.topIso.hom.hom) H
  rw [Ideal.map_map,Ideal.map_span,Set.image_singleton] at H'
  have hi : U.1.topIso.hom.hom.comp U.1.topIso.inv.hom = RingHom.id _ := by
    ext x; exact U.1.topIso.inv_hom_id_apply x
  rw [hi,Ideal.map_id] at H'
  exact H'
end
end MaximalSeshadri.InvertibleLocal
end
end
section -- MOD 192: OAI.AlgebraicGeometry.Seshadri.Sheaves.TensorInclusion
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames
variable {X : Scheme.{0}}
lemma moduleTensorIso_inv {M N P Q : X.Modules} (e : M ≅ N) (f : P ≅ Q) :
    (moduleTensorIso e f).inv = moduleTensorMap e.inv f.inv := rfl
public def tensorInclusion (J M : LineBundle X) (ι : J.sheaf ⟶ O X) :
    (J.tensor M).sheaf ⟶ M.sheaf :=
  moduleTensorMap ι (𝟙 M.sheaf) ≫ (moduleTensorUnit M.sheaf).hom
lemma tensor_inclusion_framed (J M : LineBundle X) (ι : J.sheaf ⟶ O X)
    (U : X.Opens) (e : J.sheaf.restrict U.ι ≅ O U.toScheme)
    (f : M.sheaf.restrict U.ι ≅ O U.toScheme) :
    (tensorFrame J M U e f).inv ≫
        (Scheme.Modules.restrictFunctor U.ι).map (tensorInclusion J M ι) ≫ f.hom =
      (e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map ι ≫
        (Scheme.Modules.restrictUnitIso U.ι).hom) ≫ (tensorUnitTwist M U f).inv := by
  let restrictionFunctor : X.Modules ⥤ U.toScheme.Modules :=
    Scheme.Modules.restrictFunctor U.ι
  let unitRestriction : restrictionFunctor.obj (O X) ≅ O U.toScheme :=
    Scheme.Modules.restrictUnitIso U.ι
  let sourceUnit : moduleTensor X (O X) M.sheaf ≅ M.sheaf :=
    moduleTensorUnit M.sheaf
  let targetUnit : moduleTensor U.toScheme (O U.toScheme) (O U.toScheme) ≅
      O U.toScheme := moduleTensorUnit (O U.toScheme)
  let sourceRestriction : restrictionFunctor.obj (moduleTensor X J.sheaf M.sheaf) ≅
      moduleTensor U.toScheme (restrictionFunctor.obj J.sheaf)
        (restrictionFunctor.obj M.sheaf) := moduleTensorRestrict U J.sheaf M.sheaf
  let targetRestriction : restrictionFunctor.obj (moduleTensor X (O X) M.sheaf) ≅
      moduleTensor U.toScheme (restrictionFunctor.obj (O X))
        (restrictionFunctor.obj M.sheaf) := moduleTensorRestrict U (O X) M.sheaf
  let tensorMap : moduleTensor X J.sheaf M.sheaf ⟶ moduleTensor X (O X) M.sheaf :=
    moduleTensorMap ι (𝟙 M.sheaf)
  let inclusion : moduleTensor X J.sheaf M.sheaf ⟶ M.sheaf := tensorInclusion J M ι
  let frame : restrictionFunctor.obj (moduleTensor X J.sheaf M.sheaf) ≅
      O U.toScheme := tensorFrame J M U e f
  let twist : O U.toScheme ≅ O U.toScheme := tensorUnitTwist M U f
  let scalar : O U.toScheme ⟶ O U.toScheme :=
    e.inv ≫ restrictionFunctor.map ι ≫ unitRestriction.hom
  have inclusion_eq : inclusion = tensorMap ≫ sourceUnit.hom := rfl
  have naturality : restrictionFunctor.map tensorMap ≫ targetRestriction.hom =
      sourceRestriction.hom ≫ moduleTensorMap (restrictionFunctor.map ι)
        (𝟙 (restrictionFunctor.obj M.sheaf)) := by
    have naturality' : restrictionFunctor.map tensorMap ≫ targetRestriction.hom =
        sourceRestriction.hom ≫ moduleTensorMap (restrictionFunctor.map ι)
          (restrictionFunctor.map (𝟙 M.sheaf)) :=
      moduleTensorRestrict_natural U ι (𝟙 M.sheaf)
    simpa only [restrictionFunctor.map_id] using naturality'
  change frame.inv ≫ restrictionFunctor.map inclusion ≫ f.hom = scalar ≫ twist.inv
  apply (cancel_mono twist.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have frame_inv : frame.inv =
      (targetUnit.inv ≫ moduleTensorMap (X := U.toScheme) e.inv f.inv) ≫
        sourceRestriction.inv := rfl
  have twist_hom : twist.hom = f.inv ≫
      restrictionFunctor.map sourceUnit.inv ≫ targetRestriction.hom ≫
      moduleTensorMap unitRestriction.hom f.hom ≫ targetUnit.hom := rfl
  rw [frame_inv, twist_hom]
  rw [inclusion_eq, restrictionFunctor.map_comp]
  simp only [Category.assoc, f.hom_inv_id_assoc]
  rw [← restrictionFunctor.map_comp_assoc sourceUnit.hom sourceUnit.inv,
    sourceUnit.hom_inv_id,
    restrictionFunctor.map_id, Category.id_comp]
  rw [← Category.assoc (restrictionFunctor.map tensorMap), naturality]
  simp only [Category.assoc, sourceRestriction.inv_hom_id_assoc]
  rw [← Category.assoc (moduleTensorMap (X := U.toScheme) e.inv f.inv),
    ← moduleTensorMap_comp (X := U.toScheme), Category.comp_id,
    ← Category.assoc (moduleTensorMap (X := U.toScheme) _ _),
    ← moduleTensorMap_comp (X := U.toScheme), f.inv_hom_id]
  have hscalar : moduleTensorMap scalar (𝟙 (O U.toScheme)) ≫ targetUnit.hom =
      targetUnit.hom ≫ scalar := by
    exact (moduleTensorUnit_scalar (X := U.toScheme) scalar (𝟙 (O U.toScheme))).trans
      (congrArg (fun morphism : O U.toScheme ⟶ O U.toScheme =>
        targetUnit.hom ≫ morphism) (Category.comp_id scalar))
  rw [Category.assoc e.inv, hscalar, targetUnit.inv_hom_id_assoc]
theorem tensorInclusion_mono (J M : LineBundle X) (ι : J.sheaf ⟶ O X) [Mono ι] :
    Mono (tensorInclusion J M ι) := by
  apply ModuleLocal.mono_of_local
  intro x
  obtain ⟨U,hx,⟨e⟩,⟨f⟩⟩ := common_affine_frames J M x
  refine ⟨U.1,hx,?_⟩
  have : CategoryTheory.Limits.PreservesFiniteLimits
      (Scheme.Modules.restrictFunctor U.1.ι) := by
    have : CategoryTheory.Limits.PreservesFiniteLimits
        (Scheme.Modules.restrictFunctor U.1.ι ⋙ Scheme.Modules.toPresheaf U.1.toScheme) := by
      change CategoryTheory.Limits.PreservesFiniteLimits
        (Scheme.Modules.toPresheaf X ⋙ (Functor.whiskeringLeft _ _ _).obj U.1.ι.opensFunctor.op)
      have : CategoryTheory.Limits.PreservesFiniteLimits
          (Scheme.Modules.toPresheaf X) := inferInstance
      have : CategoryTheory.Limits.PreservesFiniteLimits
          ((Functor.whiskeringLeft _ _ Ab).obj U.1.ι.opensFunctor.op) := inferInstance
      exact CategoryTheory.Limits.comp_preservesFiniteLimits _ _
    exact CategoryTheory.Limits.preservesFiniteLimits_of_reflects_of_preserves _
      (Scheme.Modules.toPresheaf U.1.toScheme)
  have hm : Mono ((tensorFrame J M U.1 e f).inv ≫
      (Scheme.Modules.restrictFunctor U.1.ι).map (tensorInclusion J M ι) ≫ f.hom) := by
    let restrictionFunctor : X.Modules ⥤ U.1.toScheme.Modules :=
      Scheme.Modules.restrictFunctor U.1.ι
    let unitRestriction : restrictionFunctor.obj (O X) ≅ O U.1.toScheme :=
      Scheme.Modules.restrictUnitIso U.1.ι
    let twist : O U.1.toScheme ≅ O U.1.toScheme := tensorUnitTwist M U.1 f
    have restricted_mono : Mono (restrictionFunctor.map ι) := inferInstance
    have scalar_mono : Mono ((e.inv ≫ restrictionFunctor.map ι ≫ unitRestriction.hom) ≫
        twist.inv) := inferInstance
    exact (congrArg (fun morphism : O U.1.toScheme ⟶ O U.1.toScheme => Mono morphism)
      (tensor_inclusion_framed J M ι U.1 e f)).mpr scalar_mono
  exact (mono_comp_iff_of_mono _ f.hom).mp
    ((mono_comp_iff_of_isIso (tensorFrame J M U.1 e f).inv _).mp hm)
lemma tensor_inclusion_ideal (J M : LineBundle X) (ι : J.sheaf ⟶ O X)
    (U : X.affineOpens) (e : J.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (f : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    Ideal.span {U.1.topIso.hom (endValue ((tensorFrame J M U.1 e f).inv ≫
      (Scheme.Modules.restrictFunctor U.1.ι).map (tensorInclusion J M ι) ≫ f.hom))} =
    Ideal.span {U.1.topIso.hom (endValue (e.inv ≫
      (Scheme.Modules.restrictFunctor U.1.ι).map ι ≫
        (Scheme.Modules.restrictUnitIso U.1.ι).hom))} := by
  let scalar : O U.1.toScheme ⟶ O U.1.toScheme := e.inv ≫
    (Scheme.Modules.restrictFunctor U.1.ι).map ι ≫
      (Scheme.Modules.restrictUnitIso U.1.ι).hom
  let twist : O U.1.toScheme ≅ O U.1.toScheme := tensorUnitTwist M U.1 f
  have framed : (tensorFrame J M U.1 e f).inv ≫
      (Scheme.Modules.restrictFunctor U.1.ι).map (tensorInclusion J M ι) ≫ f.hom =
      scalar ≫ twist.inv := tensor_inclusion_framed J M ι U.1 e f
  refine (congrArg (fun morphism : O U.1.toScheme ⟶ O U.1.toScheme =>
    Ideal.span {U.1.topIso.hom (endValue morphism)}) framed).trans ?_
  change Ideal.span {U.1.topIso.hom (endValue (scalar ≫ twist.inv))} =
    Ideal.span {U.1.topIso.hom (endValue scalar)}
  rw [endValue_comp, map_mul, ← Ideal.span_singleton_mul_span_singleton]
  have hu : IsUnit (endValue twist.inv) :=
    (end_isIso_iff twist.inv).mp inferInstance
  rw [Ideal.span_singleton_eq_top.mpr (hu.map U.1.topIso.hom.hom), Ideal.mul_top]
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 193: OAI.AlgebraicGeometry.Seshadri.Divisors.CartierResidual
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective MaximalSeshadri.ProjectiveBertini
variable {X Y : Scheme.{0}}
lemma pullback_zero_coefficient_mem_closed (_p : X ⟶ Spec (CommRingCat.of ℂ))
    (f : Y ⟶ X) [IsClosedImmersion f] (L : LineBundle X) (s : O X ⟶ L.sheaf)
    (hs : pullbackSection f s = 0) (U : X.affineOpens)
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    affineCoefficient U e s ∈ f.ker.ideal U := by
  rw [Scheme.Hom.ker_apply]
  change f.app U.1 (affineCoefficient U e s) = 0
  obtain ⟨eF,he⟩ := exists_restricted_pullback_frame f U.1 e s
  have hzero : coefficient eF
      (restrictSection (f ⁻¹ᵁ U.1).ι (pullbackSection f s)) = 0 := by
    rw [hs,restrictSection_zero,coefficient_zero]
  rw [he] at hzero
  apply ((ConcreteCategory.bijective_of_isIso (f ⁻¹ᵁ U.1).topIso.inv).injective)
  rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appTop,
    Scheme.Hom.resLE_app_top] at hzero
  simpa only [affineCoefficient, Scheme.Hom.appLE_eq_app, CommRingCat.comp_apply,
    map_zero] using hzero
theorem IntegralCurve.divide_section (S : Surface) (C : IntegralCurve S)
    (J M : LineBundle S.scheme) (ι : J.sheaf ⟶ O S.scheme)
    (hJ : PresentsPullbackIdeal C.embedding.ker (𝟙 S.scheme) J ι)
    (s : O S.scheme ⟶ M.sheaf) (hs : pullbackSection C.embedding s = 0) :
    ∃! q : O S.scheme ⟶ (J.tensor M).sheaf, q ≫ tensorInclusion J M ι = s := by
  let : Mono (C := S.scheme.Modules) (tensorInclusion J M ι) :=
    @tensorInclusion_mono S.scheme J M ι hJ.1
  apply global_division_of_local_lifts
  intro x
  obtain ⟨U,hx,⟨e⟩,⟨f⟩⟩ := common_affine_frames J M x
  refine ⟨U.1,hx,?_⟩
  apply framed_local_division (tensorFrame J M U.1 e f) f
  have hm := pullback_zero_coefficient_mem_closed S.structureMap C.embedding M s hs U f
  rw [InvertibleLocal.presented_frame_equation C.embedding.ker J ι hJ U e,
    ← tensor_inclusion_ideal J M ι U e f,Ideal.mem_span_singleton] at hm
  obtain ⟨a,ha⟩ := hm
  rw [Ideal.mem_span_singleton]
  refine ⟨U.1.topIso.inv a,?_⟩
  have H := congrArg (fun sectionValue => U.1.topIso.inv sectionValue) ha
  simpa only [affineCoefficient,map_mul,U.1.topIso.hom_inv_id_apply] using H
lemma affineCoefficient_tensorInclusion (J M : LineBundle X) (ι : J.sheaf ⟶ O X)
    (U : X.affineOpens) (e : J.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (f : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (q : O X ⟶ (J.tensor M).sheaf) :
    Associated
      (U.1.topIso.hom (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map ι ≫
        (Scheme.Modules.restrictUnitIso U.1.ι).hom)) *
        affineCoefficient U (tensorFrame J M U.1 e f) q)
      (affineCoefficient U f (q ≫ tensorInclusion J M ι)) := by
  unfold affineCoefficient
  have hvalue : endValue ((tensorFrame J M U.1 e f).inv ≫
      (Scheme.Modules.restrictFunctor U.1.ι).map (tensorInclusion J M ι) ≫ f.hom) =
      endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map ι ≫
        (Scheme.Modules.restrictUnitIso U.1.ι).hom) *
        endValue (tensorUnitTwist M U.1 f).inv :=
    (congrArg (endValue (X := U.1.toScheme))
      (tensor_inclusion_framed J M ι U.1 e f)).trans
        (endValue_comp _ _)
  rw [show restrictSection U.1.ι (q ≫ tensorInclusion J M ι) =
    restrictSection U.1.ι q ≫ (Scheme.Modules.restrictFunctor U.1.ι).map
      (tensorInclusion J M ι) by
        exact (congrArg (fun morphism => (Scheme.Modules.restrictUnitIso U.1.ι).inv ≫
          morphism) ((Scheme.Modules.restrictFunctor U.1.ι).map_comp q
            (tensorInclusion J M ι))).trans (Category.assoc _ _ _).symm]
  rw [coefficient_postcompose (tensorFrame J M U.1 e f) f,
    hvalue, map_mul, map_mul]
  have hu : IsUnit (U.1.topIso.hom (endValue (tensorUnitTwist M U.1 f).inv)) :=
    ((end_isIso_iff _).mp (inferInstance : IsIso (tensorUnitTwist M U.1 f).inv)).map
      U.1.topIso.hom.hom
  rw [show U.1.topIso.hom (coefficient (tensorFrame J M U.1 e f) (restrictSection U.1.ι q)) *
    (U.1.topIso.hom (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map ι ≫
      (Scheme.Modules.restrictUnitIso U.1.ι).hom)) *
      U.1.topIso.hom (endValue (tensorUnitTwist M U.1 f).inv)) =
    (U.1.topIso.hom (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map ι ≫
      (Scheme.Modules.restrictUnitIso U.1.ι).hom)) *
      U.1.topIso.hom (coefficient (tensorFrame J M U.1 e f) (restrictSection U.1.ι q))) *
      U.1.topIso.hom (endValue (tensorUnitTwist M U.1 f).inv) by ring]
  simpa only [mul_one] using (associated_one_iff_isUnit.mpr hu).symm.mul_left
    (U.1.topIso.hom (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map ι ≫
      (Scheme.Modules.restrictUnitIso U.1.ι).hom)) *
      U.1.topIso.hom (coefficient (tensorFrame J M U.1 e f) (restrictSection U.1.ι q)))
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 194: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.IntegralCurveIdeal
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.ProjectiveBertini
lemma IntegralCurve.affine_ideal_prime (S : Surface) (C : IntegralCurve S)
    (U : S.scheme.affineOpens) (hne : Nonempty (C.embedding ⁻¹ᵁ U.1)) :
    (C.embedding.ker.ideal U).IsPrime := by
  have := hne
  rw [Scheme.Hom.ker_apply]
  exact RingHom.ker_isPrime _
lemma IntegralCurve.affine_ideal_not_maximal (S : Surface) (C : IntegralCurve S)
    (U : S.scheme.affineOpens) (hne : Nonempty (C.embedding ⁻¹ᵁ U.1)) :
    ¬ (C.embedding.ker.ideal U).IsMaximal := by
  intro hmax
  have := hmax
  have : Smooth S.structureMap := SmoothOfRelativeDimension.smooth 2 S.structureMap
  have : JacobsonSpace C.scheme := LocallyOfFiniteType.jacobsonSpace
    (C.embedding ≫ S.structureMap)
  let I := C.embedding.ker.ideal U
  have hr : (C.embedding.ker.support : Set S.scheme) = Set.range C.embedding := by
    rw [Scheme.Hom.support_ker]
    exact C.embedding.isClosedEmbedding.isClosed_range.closure_eq
  have he : (Set.range C.embedding) ∩ (U.1 : Set S.scheme) =
      {U.2.fromSpec ⟨I,inferInstance⟩} := by
    rw [← hr,C.embedding.ker.coe_support_inter U,← U.2.fromSpec_image_zeroLocus,
      PrimeSpectrum.zeroLocus_eq_singleton]
    exact Set.image_singleton
  obtain ⟨x,hx⟩ := hne
  have hxq : C.embedding x = U.2.fromSpec ⟨I,inferInstance⟩ :=
    Set.mem_singleton_iff.mp (he ▸ ⟨Set.mem_range_self x,hx⟩)
  have hs : (C.embedding ⁻¹ᵁ U.1 : Set C.scheme) = {x} := by
    ext y
    constructor
    · intro hy
      apply Set.mem_singleton_iff.mpr
      apply C.embedding.isEmbedding.injective
      exact (Set.mem_singleton_iff.mp (he ▸ ⟨Set.mem_range_self y,hy⟩)).trans hxq.symm
    · rintro rfl
      exact hx
  have ho : IsOpen ({x} : Set C.scheme) := hs ▸ (C.embedding ⁻¹ᵁ U.1).isOpen
  have hc : IsClosed ({x} : Set C.scheme) :=
    isClosed_singleton_of_isLocallyClosed_singleton ho.isLocallyClosed
  have hu : ({x} : Set C.scheme) = Set.univ := by
    rw [← hc.closure_eq]
    exact (ho.dense (Set.singleton_nonempty x)).closure_eq
  have : Subsingleton C.scheme := ⟨fun y z => by
    have hy : y = x := Set.mem_singleton_iff.mp (hu ▸ Set.mem_univ y)
    have hz : z = x := Set.mem_singleton_iff.mp (hu ▸ Set.mem_univ z)
    exact hy.trans hz.symm⟩
  have hd := topologicalKrullDim_zero_of_discreteTopology C.scheme
  rw [C.dimension] at hd
  norm_num at hd
lemma IntegralCurve.affine_ideal_ne_bot (S : Surface) (C : IntegralCurve S)
    (U : S.scheme.affineOpens) (hne : Nonempty (C.embedding ⁻¹ᵁ U.1)) :
    C.embedding.ker.ideal U ≠ ⊥ := by
  intro hzero
  have affineOpen : IsAffineOpen U.1 := U.2
  have hr : (C.embedding.ker.support : Set S.scheme) = Set.range C.embedding := by
    rw [Scheme.Hom.support_ker]
    exact C.embedding.isClosedEmbedding.isClosed_range.closure_eq
  have he := C.embedding.ker.coe_support_inter U
  rw [hr,← affineOpen.fromSpec_image_zeroLocus,hzero,PrimeSpectrum.zeroLocus_bot] at he
  change Set.range C.embedding ∩ (U.1 : Set S.scheme) =
    affineOpen.fromSpec '' (Set.univ : Set (Spec Γ(S.scheme, U.1))) at he
  rw [Set.image_univ,affineOpen.range_fromSpec] at he
  have hsub : (U.1 : Set S.scheme) ⊆ Set.range C.embedding := fun x hx =>
    (he.symm ▸ hx).1
  obtain ⟨x,hx⟩ := hne
  have hd := U.1.isOpen.dense ⟨C.embedding x,hx⟩
  have hall : Set.range C.embedding = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hd.closure_eq]
    exact closure_minimal hsub C.embedding.isClosedEmbedding.isClosed_range
  have hh : IsHomeomorph C.embedding := isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨C.embedding.isEmbedding,Set.range_eq_univ.mp hall⟩
  have heq := hh.topologicalKrullDim_eq C.embedding
  have hdS := S.two_le_dimension
  rw [← heq,C.dimension] at hdS
  norm_num at hdS
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 195: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.LocalCurvePrincipal
section
namespace MaximalSeshadri.LocalCurve
noncomputable section
open IsLocalRing
theorem principal_of_principal_maximal {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R]
    (hm : (maximalIdeal R).IsPrincipal) : IsPrincipalIdealRing R := by
  classical
  obtain ⟨t,ht⟩ := hm
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]
    infer_instance
  have hex : ∃ n : ℕ, ¬ I ≤ maximalIdeal R ^ (n+1) := by
    by_contra! H
    apply hI
    apply le_antisymm
    · rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top]
      apply le_iInf
      rintro (_ | n)
      · simp
      · exact H n
    · exact bot_le
  let n := Nat.find hex
  have hle : I ≤ maximalIdeal R ^ n := by
    cases hn : n with
    | zero => simp
    | succ j =>
      have hj : j < Nat.find hex := by change j < n; omega
      exact not_not.mp (Nat.find_min hex hj)
  obtain ⟨a,ha,han⟩ := SetLike.not_le_iff_exists.mp (Nat.find_spec hex)
  have hat : t^n ∣ a := by
    have H := hle ha
    rw [ht,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at H
    exact H
  obtain ⟨b,hb⟩ := hat
  have hbu : IsUnit b := by
    by_contra h
    have hbmem : b ∈ maximalIdeal R := h
    apply han
    change a ∉ maximalIdeal R ^ (n+1) at han
    have htn : t^n ∈ maximalIdeal R^n := by
      exact Ideal.pow_mem_pow (by rw [ht]; exact Ideal.subset_span (by simp)) n
    rw [hb]
    exact Ideal.mul_mem_mul htn hbmem
  have he : I = maximalIdeal R^n := by
    apply le_antisymm hle
    rw [ht,Ideal.span_singleton_pow,Ideal.span_le,Set.singleton_subset_iff]
    obtain ⟨u,hu⟩ := hbu
    have H := I.mul_mem_left (↑(u⁻¹) : R) ha
    rw [hb,← hu] at H
    simpa [mul_left_comm,mul_comm,mul_assoc] using H
  rw [he,ht,Ideal.span_singleton_pow]
  infer_instance
end
end MaximalSeshadri.LocalCurve
end
end
section -- MOD 196: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.LocalBinaryPrime
section
namespace MaximalSeshadri.LocalCurve
noncomputable section
open IsLocalRing
theorem prime_principal_of_binary_maximal_of_not_mem {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R]
    (a b : R) (hm : maximalIdeal R = Ideal.span {a,b})
    (p : Ideal R) [hp : p.IsPrime] (ha : a ∉ p) : p.IsPrincipal := by
  classical
  let J : Ideal R := Ideal.span {a}
  have hJm : J ≤ maximalIdeal R := by
    rw [hm]
    exact Ideal.span_mono (by simp)
  have hJ : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hJm
  let : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  let q := Ideal.Quotient.mk J
  let : IsLocalRing (R ⧸ J) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have hmQ : maximalIdeal (R ⧸ J) = Ideal.span {q b} := by
    rw [← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective,hm,Ideal.map_span]
    have hqa : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simp only [Set.image_insert_eq,Set.image_singleton,hqa,Ideal.span_insert_zero]
  let : IsPrincipalIdealRing (R ⧸ J) := principal_of_principal_maximal ⟨q b,hmQ⟩
  obtain ⟨c₀,hc₀⟩ := (inferInstance : (p.map q).IsPrincipal)
  change p.map q = Ideal.span {c₀} at hc₀
  have hc₀mem : c₀ ∈ p.map q := by rw [hc₀]; exact Ideal.subset_span (by simp)
  obtain ⟨c,hcp,hc⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hc₀mem
  have hp_le : p ≤ Ideal.span {c} ⊔ J • p := by
    intro z hz
    have hzq : q z ∈ Ideal.span {c₀} := by
      rw [← hc₀]
      exact Ideal.mem_map_of_mem q hz
    obtain ⟨w₀,hw₀⟩ := Ideal.mem_span_singleton.mp hzq
    obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective w₀
    have hdiff : z-c*w ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (z-c*w) = 0
      rw [map_sub,map_mul,hc,hw,hw₀,sub_self]
    obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hdiff
    have hat : a*t ∈ p := ht ▸ p.sub_mem hz (p.mul_mem_right w hcp)
    have htp : t ∈ p := (hp.mem_or_mem hat).resolve_left ha
    have hleft : c*w ∈ Ideal.span {c} := Ideal.mem_span_singleton.mpr ⟨w,rfl⟩
    have hright : a*t ∈ J • p := by
      exact Submodule.smul_mem_smul (Ideal.subset_span (by simp)) htp
    have H := Submodule.add_mem_sup hleft hright
    have he : c*w+a*t = z := by linear_combination -ht
    exact he ▸ H
  have hple : p ≤ Ideal.span {c} :=
    Submodule.le_of_le_smul_of_le_jacobson_bot
      (IsNoetherian.noetherian p) (by rw [jacobson_eq_maximalIdeal _ bot_ne_top]; exact hJm) hp_le
  exact ⟨c,le_antisymm hple (Ideal.span_le.mpr (by simpa using hcp))⟩
theorem prime_principal_of_binary_maximal {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R]
    (a b : R) (hm : maximalIdeal R = Ideal.span {a,b})
    (p : Ideal R) [hp : p.IsPrime] (hne : p ≠ maximalIdeal R) : p.IsPrincipal := by
  by_cases ha : a ∈ p
  · have hb : b ∉ p := by
      intro hb
      apply hne
      apply le_antisymm (le_maximalIdeal hp.ne_top)
      rw [hm,Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
      exact ⟨ha,hb⟩
    exact prime_principal_of_binary_maximal_of_not_mem b a
      (hm.trans Ideal.span_pair_comm) p hb
  · exact prime_principal_of_binary_maximal_of_not_mem a b hm p ha
end
end MaximalSeshadri.LocalCurve
end
end
section -- MOD 197: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.SmoothCurvePrincipal
section
namespace MaximalSeshadri.LocalCurve
noncomputable section
open IsLocalRing MvPolynomial
open MaximalSeshadri.AlgebraicJets
local instance residueKernelIsPrime {Scalar CoordinateRing : Type}
    [Field Scalar] [CommRing CoordinateRing] [Algebra Scalar CoordinateRing]
    (residue : CoordinateRing →ₐ[Scalar] Scalar) : (RingHom.ker residue).IsPrime :=
  RingHom.ker_isPrime residue
theorem standard_smooth_binary_maximal {K S : Type} [Field K] [CommRing S] [Algebra K S]
    [Algebra.IsStandardSmoothOfRelativeDimension 2 K S] (ρ : S →ₐ[K] K) :
    ∃ a b : Localization.AtPrime (RingHom.ker ρ),
      maximalIdeal (Localization.AtPrime (RingHom.ker ρ)) = Ideal.span {a,b} := by
  obtain ⟨x,hx,he⟩ := exists_centered_etale_coordinates 2 ρ
  let φ := aeval (R := K) x
  let : Algebra (MvPolynomial (Fin 2) K) S := φ.toRingHom.toAlgebra
  let : IsScalarTower K (MvPolynomial (Fin 2) K) S :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let : Algebra.Etale (MvPolynomial (Fin 2) K) S := he
  let : Algebra.IsStandardSmooth K S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 2 (R := K) (S := S)
  let q := RingHom.ker ρ
  have hp : q.under (MvPolynomial (Fin 2) K) = idealOfVars (Fin 2) K := by
    rw [idealOfVars_eq_ker_constantCoeff]
    have hc : ρ.toRingHom.comp φ.toRingHom = constantCoeff := by
      apply ringHom_ext
      · intro c; simp [φ]
      · intro i; simpa [φ] using hx i
    change RingHom.ker (ρ.toRingHom.comp φ.toRingHom) = _
    rw [hc]
  have H := unramified_map_under_local (R := MvPolynomial (Fin 2) K) q
  rw [hp,IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q),
    Ideal.map_span,← Set.range_comp] at H
  have hr : Set.range ((algebraMap (MvPolynomial (Fin 2) K) (Localization.AtPrime q)) ∘ X) =
      {algebraMap (MvPolynomial (Fin 2) K) (Localization.AtPrime q) (X 0),
       algebraMap (MvPolynomial (Fin 2) K) (Localization.AtPrime q) (X 1)} := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · intro hz
      rcases hz with h | h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩
  rw [hr] at H
  exact ⟨_,_,H.symm⟩
theorem spread_principal_prime {S : Type*} [CommRing S] [IsNoetherianRing S]
    (I q : Ideal S) [I.IsPrime] [q.IsPrime]
    (hI : (I.map (algebraMap S (Localization.AtPrime q))).IsPrincipal) :
    ∃ c : S, c ∈ I ∧ ∃ s : S, s ∉ q ∧
      I.map (algebraMap S (Localization.Away s)) =
      Ideal.span {algebraMap S (Localization.Away s) c} := by
  obtain ⟨u,hu⟩ := hI
  have hum : u ∈ I.map (algebraMap S (Localization.AtPrime q)) := by
    rw [hu]; exact Ideal.subset_span (by simp)
  obtain ⟨⟨c,d⟩,hcd⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl
    (Localization.AtPrime q)).mp hum
  have he : I.map (algebraMap S (Localization.AtPrime q)) =
      (Ideal.span {c.val}).map (algebraMap S (Localization.AtPrime q)) := by
    rw [hu,Ideal.map_span,Set.image_singleton,← hcd,
      Ideal.span_singleton_mul_right_unit (IsLocalization.map_units (Localization.AtPrime q) d)]
  obtain ⟨s,hs,hseq⟩ := exists_away_map_eq_of_le I (Ideal.span {c.val}) q
    (Ideal.fg_of_isNoetherianRing I) (Ideal.span_le.mpr (by simp)) he
  exact ⟨c.val,c.property,s,hs,by simpa only [Ideal.map_span,Set.image_singleton] using hseq⟩
theorem standard_smooth_prime_principal_neighborhood {K S : Type} [Field K] [CommRing S]
    [Algebra K S] [Algebra.IsStandardSmoothOfRelativeDimension 2 K S]
    (ρ : S →ₐ[K] K) (I : Ideal S) [hI : I.IsPrime]
    (hle : I ≤ RingHom.ker ρ) (hne : I ≠ RingHom.ker ρ) :
    ∃ c : S, c ∈ I ∧ ∃ s : S, ρ s ≠ 0 ∧
      I.map (algebraMap S (Localization.Away s)) =
      Ideal.span {algebraMap S (Localization.Away s) c} := by
  let : Algebra.IsStandardSmooth K S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 2 (R := K) (S := S)
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing K S
  let q := RingHom.ker ρ
  have hdis : Disjoint (q.primeCompl : Set S) I :=
    Set.disjoint_left.mpr (fun _ hq hi => hq (hle hi))
  let : (I.map (algebraMap S (Localization.AtPrime q))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl (Localization.AtPrime q) I hI hdis
  obtain ⟨a,b,hm⟩ := standard_smooth_binary_maximal ρ
  have hneq : I.map (algebraMap S (Localization.AtPrime q)) ≠ maximalIdeal (Localization.AtPrime q) := by
    intro H
    apply hne
    have HH := congrArg (Ideal.comap (algebraMap S (Localization.AtPrime q))) H
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q)] at HH
    change (I.map _).under S = (q.map _).under S at HH
    rw [IsLocalization.under_map_of_isPrime_disjoint q.primeCompl (Localization.AtPrime q) hI hdis,
      IsLocalization.under_map_of_isPrime_disjoint q.primeCompl (Localization.AtPrime q)
        (inferInstance : q.IsPrime) (Set.disjoint_left.mpr (fun _ hx hy => hx hy))] at HH
    exact HH
  have hp := prime_principal_of_binary_maximal a b hm
    (I.map (algebraMap S (Localization.AtPrime q))) hneq
  obtain ⟨c,hc,s,hs,he⟩ := spread_principal_prime I q hp
  exact ⟨c,hc,s,hs,he⟩
end
end MaximalSeshadri.LocalCurve
end
end
section -- MOD 198: OAI.AlgebraicGeometry.Seshadri.Divisors.IntegralCurveCartier
section
namespace MaximalSeshadri.LocalCurve
noncomputable section
lemma rational_of_maximal {K R : Type} [Field K] [IsAlgClosed K]
    [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    (q : Ideal R) [q.IsMaximal] : ∃ ρ : R →ₐ[K] K, RingHom.ker ρ = q := by
  let : Field (R ⧸ q) := Ideal.Quotient.field q
  let : Module.Finite K (R ⧸ q) := finite_of_finite_type_of_isJacobsonRing K _
  let φ : (R ⧸ q) →ₐ[K] K := IsAlgClosed.lift
  let ρ := φ.comp (Ideal.Quotient.mkₐ K q)
  refine ⟨ρ, ?_⟩
  ext x
  change φ (Ideal.Quotient.mk q x) = 0 ↔ x ∈ q
  change φ.toRingHom (Ideal.Quotient.mk q x) = 0 ↔ x ∈ q
  rw [← map_zero φ.toRingHom, φ.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
end
end MaximalSeshadri.LocalCurve
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.ProjectiveBertini
lemma IntegralCurve.equation_at_support (S : Surface) (C : IntegralCurve S)
    (x : C.scheme) : ∃ U : S.scheme.affineOpens, C.embedding x ∈ U.1 ∧
      ∃ c : Γ(S.scheme,U.1), IsRegular c ∧ C.embedding.ker.ideal U = Ideal.span {c} := by
  obtain ⟨U,hxU,-,hstd⟩ := exists_standard_smooth_affine_inside S.structureMap 2
    ⊤ (C.embedding x) (by trivial)
  let := (openScalars S.structureMap U.1).toAlgebra
  let : Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ Γ(S.scheme,U.1) := hstd
  let : Algebra.IsStandardSmooth ℂ Γ(S.scheme,U.1) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 2
  let : Nonempty (C.embedding ⁻¹ᵁ U.1) := ⟨⟨x,hxU⟩⟩
  let : Nonempty U.1 := ⟨⟨_,hxU⟩⟩
  let I := C.embedding.ker.ideal U
  let : I.IsPrime := C.affine_ideal_prime S U inferInstance
  have : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
  have hxrange : C.embedding x ∈ Set.range U.2.fromSpec := by
    rw [U.2.range_fromSpec]; exact hxU
  obtain ⟨p,hp⟩ := hxrange
  have hIp : I ≤ p.asIdeal := by
    have hz : p ∈ PrimeSpectrum.zeroLocus I := by
      have hr : (C.embedding.ker.support : Set S.scheme) = Set.range C.embedding := by
        rw [Scheme.Hom.support_ker]
        exact C.embedding.isClosedEmbedding.isClosed_range.closure_eq
      have hh : C.embedding x ∈ (C.embedding.ker.support : Set S.scheme) ∩ U.1 :=
        ⟨hr ▸ Set.mem_range_self x,hxU⟩
      rw [C.embedding.ker.coe_support_inter U,← U.2.fromSpec_image_zeroLocus] at hh
      obtain ⟨p',hp',he⟩ := hh
      have ep : p' = p := U.2.fromSpec.isOpenEmbedding.injective (he.trans hp.symm)
      subst p'
      exact hp'
    exact hz
  obtain ⟨q,hq,hpq⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  let := hq
  obtain ⟨ρ,hρ⟩ := LocalCurve.rational_of_maximal (K := ℂ) q
  have hIq : I ≠ RingHom.ker ρ := by
    rw [hρ]
    intro he
    exact C.affine_ideal_not_maximal S U inferInstance (by change I.IsMaximal; rw [he]; exact hq)
  obtain ⟨c,hc,s,hs,he⟩ := LocalCurve.standard_smooth_prime_principal_neighborhood
    ρ I (hρ.symm ▸ hIp.trans hpq) hIq
  let V : S.scheme.affineOpens := ⟨S.scheme.basicOpen s,U.2.basicOpen s⟩
  have hxV : C.embedding x ∈ V.1 := by
    have hz : p ∈ PrimeSpectrum.basicOpen s := fun hh =>
      hs (show s ∈ RingHom.ker ρ from hρ.symm ▸ hpq hh)
    rw [← U.2.fromSpec_preimage_basicOpen] at hz
    change U.2.fromSpec p ∈ S.scheme.basicOpen s at hz
    rwa [hp] at hz
  let : Nonempty (C.embedding ⁻¹ᵁ V.1) := ⟨⟨x,hxV⟩⟩
  let : Nonempty V.1 := ⟨⟨_,hxV⟩⟩
  let : IsLocalization.Away s Γ(S.scheme,V.1) := U.2.isLocalization_basicOpen s
  let e := IsLocalization.algEquiv (Submonoid.powers s)
    (Localization.Away s) Γ(S.scheme,V.1)
  let c' : Γ(S.scheme,V.1) := algebraMap Γ(S.scheme,U.1) Γ(S.scheme,V.1) c
  have he' : C.embedding.ker.ideal V = Ideal.span {c'} := by
    have H := congrArg (Ideal.map e.toRingHom) he
    rw [Ideal.map_map,Ideal.map_span,Set.image_singleton] at H
    have comp : e.toRingHom.comp (algebraMap Γ(S.scheme,U.1) (Localization.Away s)) =
        algebraMap Γ(S.scheme,U.1) Γ(S.scheme,V.1) := by
      ext z; exact e.commutes z
    change I.map (e.toRingHom.comp (algebraMap Γ(S.scheme,U.1) (Localization.Away s))) =
      Ideal.span {e (algebraMap Γ(S.scheme,U.1) (Localization.Away s) c)} at H
    rw [comp,e.commutes] at H
    exact (C.embedding.ker.map_ideal_basicOpen U s).symm.trans H
  have hc' : c' ≠ 0 := by
    intro hz
    have H := C.affine_ideal_ne_bot S V inferInstance
    rw [he',hz,Ideal.span_singleton_zero] at H
    exact H rfl
  exact ⟨V,hxV,c',isRegular_iff_ne_zero.mpr hc',he'⟩
theorem IntegralCurve.invertible_ideal (S : Surface) (C : IntegralCurve S) :
    InvertiblePullbackIdeal C.embedding.ker (𝟙 S.scheme) := by
  apply InvertibleLocal.invertible_of_affine_equations
  intro x
  by_cases hx : x ∈ Set.range C.embedding
  · obtain ⟨z,rfl⟩ := hx
    exact C.equation_at_support S z
  · let W : S.scheme.Opens := ⟨(Set.range C.embedding)ᶜ,
      C.embedding.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    obtain ⟨U,hU,hxU,hUW⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ W from hx)
    have htop : C.embedding.ker.ideal ⟨U,hU⟩ = ⊤ := by
      apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
      rw [Set.eq_empty_iff_forall_notMem]
      intro p hp
      have hr : (C.embedding.ker.support : Set S.scheme) = Set.range C.embedding := by
        rw [Scheme.Hom.support_ker]
        exact C.embedding.isClosedEmbedding.isClosed_range.closure_eq
      have hz : hU.fromSpec p ∈ (C.embedding.ker.support : Set S.scheme) ∩ U := by
        rw [C.embedding.ker.coe_support_inter ⟨U,hU⟩,← hU.fromSpec_image_zeroLocus]
        exact ⟨p,hp,rfl⟩
      exact hUW hz.2 (hr ▸ hz.1)
    exact ⟨⟨U,hU⟩,hxU,1,isRegular_one,by rw [htop,Ideal.span_singleton_one]⟩
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 199: OAI.AlgebraicGeometry.Seshadri.Geometry.PrincipalSequence
section
namespace MaximalSeshadri.PrincipalSequence
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Geometry MaximalSeshadri.Frames
variable {X Y : Scheme.{0}}
lemma scalarEnd_eq_multiply (r : Γ(X,⊤)) : scalarEnd r = IdealModule.multiply r := rfl
lemma end_regular_of_mono (a : O X ⟶ O X) [Mono a] : IsLeftRegular (endValue a) := by
  have hinj : Function.Injective (a.val.app (op ⊤)) :=
    PresheafOfModules.injective_of_mono
      ((Scheme.Modules.toPresheafOfModules X).map a) (op ⊤)
  intro r s hrs
  apply hinj
  change a.app ⊤ r = a.app ⊤ s
  rw [end_apply a ⊤ r, end_apply a ⊤ s]
  change r * endValue a = s * endValue a
  simpa only [mul_comm] using hrs
theorem exact [IsAffine Y] (f : X ⟶ Y) [IsClosedImmersion f]
    (a : O Y ⟶ O Y) [Mono a]
    (h : f.ker.ideal ⟨⊤,isAffineOpen_top Y⟩ = Ideal.span {endValue a}) :
    ∃ hz : a ≫ IdealModule.structureMap f = 0,
      (ShortComplex.mk a (IdealModule.structureMap f) hz).ShortExact := by
  let r := endValue a
  have hr : f.appTop r = 0 := by
    apply f.ideal_ker_le ⟨⊤, isAffineOpen_top Y⟩
    rw [h]
    exact Ideal.subset_span (Set.mem_singleton r)
  have hreg : IsLeftRegular r := end_regular_of_mono a
  have hprincipal (U : Y.affineOpens) : f.ker.ideal U =
      Ideal.span {Y.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op r} := by
    rw [← f.ker.map_ideal (U := U) (V := ⟨⊤,isAffineOpen_top Y⟩) (by change U.1 ≤ ⊤; exact le_top), h]
    simp only [Ideal.map_span, Set.image_singleton]
    rfl
  have hi : IsIso (IdealModule.equationToIdeal f r hr) :=
    IdealModule.isIso_equationToIdeal f r hr hprincipal
      (IdealModule.restriction_regular r hreg)
  have he : a = IdealModule.multiply r := by
    rw [← scalarEnd_eq_multiply]
    apply endValue_injective
    simp [r]
  have hz : a ≫ IdealModule.structureMap f = 0 := by
    rw [he]
    exact IdealModule.multiply_structure_zero f r hr
  refine ⟨hz,?_⟩
  let S := ShortComplex.mk a (IdealModule.structureMap f) hz
  let T := ShortComplex.mk (IdealModule.inclusion f) (IdealModule.structureMap f)
    (kernel.condition (IdealModule.structureMap f))
  let equationIso := asIso (IdealModule.equationToIdeal f r hr)
  let e : S ≅ T := ShortComplex.isoMk equationIso
    (Iso.refl _) (Iso.refl _) (by
      change IdealModule.equationToIdeal f r hr ≫ IdealModule.inclusion f = a ≫ 𝟙 _
      rw [Category.comp_id]
      exact (IdealModule.equationToIdeal_inclusion f r hr).trans he.symm) (by
      change 𝟙 (IdealModule.unit Y) ≫ IdealModule.structureMap f =
        IdealModule.structureMap f ≫ 𝟙 _
      simp only [Category.id_comp, Category.comp_id])
  exact ShortComplex.shortExact_of_iso e.symm (IdealModule.closedSequence_exact f)
end
end MaximalSeshadri.PrincipalSequence
end
end
section -- MOD 200: OAI.AlgebraicGeometry.Seshadri.Divisors.CartierSequence
section
namespace MaximalSeshadri.CartierSequence
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MaximalSeshadri.Geometry MaximalSeshadri.Frames MaximalSeshadri.ProjectiveBertini
variable {X : Scheme.{0}}
lemma restriction_principal (p : X ⟶ Spec (CommRingCat.of ℂ))
    (I : X.IdealSheafData) (U : X.affineOpens) (r : Γ(U.1.toScheme,⊤))
    (hI : I.ideal U = Ideal.span {U.1.topIso.hom r}) :
    (I.subschemeι ∣_ U.1).ker.ideal ⟨⊤,isAffineOpen_top U.1.toScheme⟩ =
      Ideal.span {r} := by
  ext z
  rw [Scheme.Hom.ker_apply,RingHom.mem_ker]
  change (I.subschemeι ∣_ U.1).appTop z = 0 ↔ z ∈ Ideal.span {r}
  have hz : (I.subschemeι ∣_ U.1).appTop z = 0 ↔
      U.1.topIso.hom z ∈ I.ideal U := by
    rw [← structuralOpenChartMap_ker p I U]
    change (I.subschemeι ∣_ U.1).appTop z = 0 ↔
      (I.subschemeι ∣_ U.1).appTop (U.1.topIso.inv (U.1.topIso.hom z)) = 0
    rw [U.1.topIso.hom_inv_id_apply]
  rw [hz,hI,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨U.1.topIso.inv a,?_⟩
    have h := congrArg U.1.topIso.inv ha
    simpa only [map_mul,U.1.topIso.hom_inv_id_apply] using h
  · rintro ⟨a,ha⟩
    refine ⟨U.1.topIso.hom a,?_⟩
    simpa only [map_mul] using congrArg U.1.topIso.hom ha
theorem exact (p : X ⟶ Spec (CommRingCat.of ℂ))
    (M N : LineBundle X) (φ : M.sheaf ⟶ N.sheaf) [Mono φ]
    (I : X.IdealSheafData)
    (heq : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ e : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ d : N.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        I.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom))}) :
    ∃ hz : φ ≫ LineClosedUnit.map I.subschemeι N = 0,
      (ShortComplex.mk φ (LineClosedUnit.map I.subschemeι N) hz).ShortExact := by
  have local_exact (U : X.affineOpens)
      (e : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
      (d : N.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
      (hI : I.ideal U = Ideal.span {U.1.topIso.hom
        (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom))}) :=
    PrincipalSequence.exact (I.subschemeι ∣_ U.1)
      (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom)
      (restriction_principal p I U _ hI)
  have hz : φ ≫ LineClosedUnit.map I.subschemeι N = 0 := by
    apply ModuleLocal.eq_zero_of_local
    intro x
    obtain ⟨U,hx,e,d,hI⟩ := heq x
    obtain ⟨hzero,hex⟩ := local_exact U e d hI
    refine ⟨U.1,hx,?_⟩
    apply (cancel_epi e.inv).mp
    apply (cancel_mono (LineClosedUnit.frame I.subschemeι N U.1 d).hom).mp
    rw [Functor.map_comp,comp_zero,zero_comp]
    rw [Category.assoc,Category.assoc]
    rw [← d.hom_inv_id_assoc ((Scheme.Modules.restrictFunctor U.1.ι).map
      (LineClosedUnit.map I.subschemeι N))]
    simp only [Category.assoc]
    rw [LineClosedUnit.framed_map]
    exact (congrArg (fun morphism => e.inv ≫ morphism)
      (Category.assoc ((Scheme.Modules.restrictFunctor U.1.ι).map φ) d.hom
        (IdealModule.structureMap (I.subschemeι ∣_ U.1)))).symm.trans
          ((Category.assoc _ _ _).symm.trans hzero)
  refine ⟨hz,{ exact := ?_, epi_g := LineClosedUnit.epi _ _ }⟩
  apply ModuleLocal.exact_of_local
  intro x
  obtain ⟨U,hx,e,d,hI⟩ := heq x
  obtain ⟨hzero,hex⟩ := local_exact U e d hI
  refine ⟨U.1,hx,?_⟩
  let S := (ShortComplex.mk φ (LineClosedUnit.map I.subschemeι N) hz).map
    (Scheme.Modules.restrictFunctor U.1.ι)
  let T := ShortComplex.mk (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom)
    (IdealModule.structureMap (I.subschemeι ∣_ U.1)) hzero
  let ee : S ≅ T := ShortComplex.isoMk e d (LineClosedUnit.frame I.subschemeι N U.1 d)
    (by dsimp only [S, T]; exact e.hom_inv_id_assoc _) (by
      change d.hom ≫ IdealModule.structureMap (I.subschemeι ∣_ U.1) =
        (Scheme.Modules.restrictFunctor U.1.ι).map (LineClosedUnit.map I.subschemeι N) ≫ _
      exact (congrArg (fun morphism => d.hom ≫ morphism)
        (LineClosedUnit.framed_map I.subschemeι N U.1 d)).symm.trans
          (d.hom_inv_id_assoc _))
  exact ShortComplex.exact_of_iso ee.symm hex.exact
end
end MaximalSeshadri.CartierSequence
end
end
section -- MOD 201: OAI.AlgebraicGeometry.Seshadri.Intersection.SectionDimension
section
noncomputable section
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Geometry MaximalSeshadri.ProjectiveBertini MaximalSeshadri.Frames
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ τ : Type} [Field K] [Fintype σ] {X : Scheme}
lemma EtaleProjectiveChart.dimension_le [IsIntegral X]
    (g : X ⟶ Spec (CommRingCat.of K)) (h : X ⟶ Proj (PolyGrade K τ))
    (C : EtaleProjectiveChart g h) : ringKrullDim Γ(X,C.U.1) ≤ 2 := by
  let := C.finite
  let φ := MvPolynomial.eval₂Hom (openScalars g C.U.1)
    (fun k => -C.φ (chartCoordinate C.coord (C.a k).1))
  let : Algebra (MvPolynomial C.κ K) Γ(X,C.U.1) := φ.toAlgebra
  let : Algebra.Etale (MvPolynomial C.κ K) Γ(X,C.U.1) := C.etale
  have H := MaximalSeshadri.EtaleDimension.etale_polynomial_dimension_le K Γ(X,C.U.1) C.κ
  simpa only [C.card, Nat.cast_ofNat] using H
theorem sectionIdeal_dimension_le_one [IsIntegral X]
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    (h : X ⟶ Proj (PolyGrade K τ)) [IsClosedImmersion h]
    (hbase : h ≫ projectiveToSpec = g)
    (L : LineBundle X) (k : K →+* Γ(X,⊤)) (s : σ → (O X ⟶ L.sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (v : σ → K)
    (hv : sectionCombination k s v ≠ 0) :
    topologicalKrullDim (sectionIdeal k s hs v).subscheme ≤ 1 := by
  apply subscheme_dimension_le_of_affine_neighborhoods
  intro x
  let y := (sectionIdeal k s hs v).subschemeι x
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hs.ge (show y ∈ (⊤ : X.Opens) from trivial))
  obtain ⟨C,hy,hU⟩ := exists_etale_projective_neighborhood g h hbase
    (SectionOpens.isoOpen (s i)) y hi
  let := C.nonempty
  let e := sectionFrameOn (s i) C.U.1 hU
  let f := C.U.1.topIso.hom (coefficient e
    (restrictSection C.U.1.ι (sectionCombination k s v)))
  have hf : f ≠ 0 := (isRegular_iff_ne_zero).mp (L.section_coefficient_regular _ hv C.U e)
  refine ⟨C.U,hy,?_⟩
  rw [sectionIdeal_on_any_frame k s hs v C.U e]
  apply ENat.WithBot.add_le_add_one_right_iff.mp
  have H := (ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_iff_ne_zero.mpr hf)).trans (EtaleProjectiveChart.dimension_le g h C)
  exact H
theorem sectionIdeal_proper_closed_finite [IsIntegral X]
    (g : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 g]
    (h : X ⟶ Proj (PolyGrade K τ)) [IsClosedImmersion h]
    (hbase : h ≫ projectiveToSpec = g)
    (L : LineBundle X) (k : K →+* Γ(X,⊤)) (s : σ → (O X ⟶ L.sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤) (v : σ → K)
    (hv : sectionCombination k s v ≠ 0)
    [IsIntegral (sectionIdeal k s hs v).subscheme]
    [IsNoetherian (sectionIdeal k s hs v).subscheme]
    {Z : Set (sectionIdeal k s hs v).subscheme} (hZ : IsClosed Z) (hp : Z ≠ Set.univ) :
    Z.Finite :=
  proper_closed_finite_of_dimension_one
    (sectionIdeal_dimension_le_one g h hbase L k s hs v hv) hZ hp
end
end MaximalSeshadri.Projective
end
end
end
end
section -- MOD 202: OAI.AlgebraicGeometry.Seshadri.Geometry.SurfaceAffineCover
section
namespace MaximalSeshadri.Geometry
open TopologicalSpace Set
theorem exists_finite_test_set_of_dimension_one
    (X : Type*) [TopologicalSpace X] [T0Space X] [NoetherianSpace X]
    (hd : topologicalKrullDim X ≤ 1) :
    ∃ T : Set X, T.Finite ∧ ∀ U : Set X, IsOpen U → T ⊆ U → Uᶜ.Finite := by
  classical
  obtain ⟨F,hF,hFc,hFi,hFcover⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_univ : IsClosed (univ : Set X))
  let x (C : F) : X := (hFi C.1 C.2).nonempty.choose
  have hx (C : F) : x C ∈ C.1 := (hFi C.1 C.2).nonempty.choose_spec
  let : Finite F := hF.to_subtype
  refine ⟨Set.range x, Set.finite_range x, ?_⟩
  intro U hU hTU
  have hpiece (C : F) : (C.1 ∩ Uᶜ).Finite := by
    let : IrreducibleSpace C.1 := Subtype.irreducibleSpace (hFi C.1 C.2)
    have hdC : topologicalKrullDim C.1 ≤ 1 :=
      (topologicalKrullDim_subspace_le X C.1).trans hd
    have hz : ((Subtype.val : C.1 → X) ⁻¹' Uᶜ).Finite := by
      apply proper_closed_finite_of_dimension_one hdC
        (hU.isClosed_compl.preimage continuous_subtype_val)
      intro he
      have hm : (⟨x C,hx C⟩ : C.1) ∈ (Subtype.val : C.1 → X) ⁻¹' Uᶜ := by
        rw [he]; trivial
      exact hm (hTU (Set.mem_range_self C))
    have he : C.1 ∩ Uᶜ = Subtype.val '' ((Subtype.val : C.1 → X) ⁻¹' Uᶜ) := by
      ext y
      constructor
      · intro hy
        exact ⟨⟨y,hy.1⟩,hy.2,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y.2,hy⟩
    rw [he]
    exact hz.image _
  have he : Uᶜ = ⋃ C : F, C.1 ∩ Uᶜ := by
    ext y
    constructor
    · intro hy
      have hyF : y ∈ ⋃₀ F := hFcover ▸ Set.mem_univ y
      obtain ⟨C,hC,hyC⟩ := hyF
      exact Set.mem_iUnion.mpr ⟨⟨C,hC⟩,hyC,hy⟩
    · intro hy
      obtain ⟨C,hyC⟩ := Set.mem_iUnion.mp hy
      exact hyC.2
  rw [he]
  exact Set.finite_iUnion hpiece
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Geometry MaximalSeshadri.Frames
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [Field K] [Infinite K] [Fintype σ] {X : Scheme}
omit [Infinite K] in
lemma sectionIdeal_support_eq {M : X.Modules} (k : K →+* Γ(X,⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (v : σ → K) :
    ((sectionIdeal k s hs v).support : Set X) =
      (SectionOpens.isoOpen (sectionCombination k s v) : Set X)ᶜ := by
  rw [sectionIdeal, Scheme.IdealSheafData.support_comap]
  simp only [ambientHyperplane, Scheme.IdealSheafData.coe_support_vanishingIdeal,
    Closeds.coe_preimage, Opens.coe_compl]
  rw [← sectionsMorphism_hyperplane k s hs]
  rfl
theorem surface_three_sections [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 p]
    (L : LineBundle X) (s : σ → (O X ⟶ L.sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s hs)] :
    ∃ v : Fin 3 → (σ → K),
      (⨆ i, SectionOpens.isoOpen (sectionCombination (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s (v i))) = ⊤ := by
  classical
  let k : K →+* Γ(X,⊤) :=
    p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨v₀,hv₀⟩ := exists_section_avoiding k s hs (fun _ : Unit => x)
  have hne : sectionCombination k s v₀ ≠ 0 :=
    section_ne_zero_of_mem_isoOpen L _ x (hv₀ ())
  let I : X.IdealSheafData := sectionIdeal k s hs v₀
  let U₀ := SectionOpens.isoOpen (sectionCombination k s v₀)
  have hsupport : (I.support : Set X) = (U₀ : Set X)ᶜ := sectionIdeal_support_eq k s hs v₀
  have hbase : sectionsMorphism k s hs ≫ projectiveToSpec = p := by
    change _ ≫ projectiveBase = p
    rw [sectionsMorphism_over, toSpec_scalarMap]
  have hd : topologicalKrullDim I.subscheme ≤ 1 :=
    sectionIdeal_dimension_le_one p (sectionsMorphism k s hs) hbase L k s hs v₀ hne
  let : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  let : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
  let : IsNoetherian I.subscheme := {}
  obtain ⟨T,hT,hdetect⟩ := exists_finite_test_set_of_dimension_one I.subscheme hd
  let : Finite T := hT.to_subtype
  obtain ⟨v₁,hv₁⟩ := exists_section_avoiding k s hs (fun z : T => I.subschemeι z.1)
  let U₁ := SectionOpens.isoOpen (sectionCombination k s v₁)
  have hfin : ((I.subschemeι ⁻¹ᵁ U₁ : I.subscheme.Opens) : Set I.subscheme)ᶜ.Finite := by
    apply hdetect _ (I.subschemeι ⁻¹ᵁ U₁).isOpen
    intro z hz
    exact hv₁ ⟨z,hz⟩
  let Z : Set X := I.subschemeι '' (((I.subschemeι ⁻¹ᵁ U₁ : I.subscheme.Opens) : Set I.subscheme)ᶜ)
  have hZ : Z.Finite := hfin.image _
  let : Finite Z := hZ.to_subtype
  obtain ⟨v₂,hv₂⟩ := exists_section_avoiding k s hs ((↑) : Z → X)
  refine ⟨![v₀,v₁,v₂], top_unique ?_⟩
  intro y hy
  apply Opens.mem_iSup.mpr
  by_cases hy₀ : y ∈ U₀
  · exact ⟨0,hy₀⟩
  by_cases hy₁ : y ∈ U₁
  · exact ⟨1,hy₁⟩
  have hyI : y ∈ I.support := by
    change y ∈ (I.support : Set X)
    rw [hsupport]
    exact hy₀
  obtain ⟨z,hz⟩ := (I.range_subschemeι ▸ hyI : y ∈ Set.range I.subschemeι)
  have hyZ : y ∈ Z := ⟨z, by change I.subschemeι z ∉ U₁; rwa [hz], hz⟩
  exact ⟨2,hv₂ ⟨y,hyZ⟩⟩
theorem projective_surface_three_affine_opens [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 p]
    (L : LineBundle X) (s : σ → (O X ⟶ L.sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s hs)] :
    ∃ U : Fin 3 → X.Opens, (∀ i, IsAffineOpen (U i)) ∧ (⨆ i, U i) = ⊤ := by
  obtain ⟨v,hv⟩ := surface_three_sections p L s hs
  refine ⟨fun i => SectionOpens.isoOpen (sectionCombination (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s (v i)), ?_, hv⟩
  intro i
  dsimp only
  rw [← sectionsMorphism_hyperplane _ s hs]
  exact (Proj.isAffineOpen_basicOpen (PolyGrade K σ) _
    (linearEquation_homogeneous (v i)) (by decide)).preimage _
end
end MaximalSeshadri.Projective
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Projective MaximalSeshadri.Frames
theorem Surface.three_affine_opens (S : Surface) (A : LineBundle S.scheme)
    (hA : LineBundle.IsAmple S.scheme A) :
    ∃ U : Fin 3 → S.scheme.Opens, (∀ i, IsAffineOpen (U i)) ∧ (⨆ i, U i) = ⊤ := by
  obtain ⟨n,hn,σ,hσ,s,hs,hclosed⟩ := S.ample_embedding A hA
  exact @projective_surface_three_affine_opens ℂ σ _ _ hσ S.scheme _ _
    S.structureMap _ (A.pow n) s hs hclosed
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 203: OAI.AlgebraicGeometry.Seshadri.Cohomology.SurfaceCohomology
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
lemma Surface.isSeparated (S : Surface) : S.scheme.IsSeparated := by
  constructor
  have : IsSeparated (S.structureMap ≫ terminal.from (Spec (CommRingCat.of ℂ))) := inferInstance
  simpa using this
theorem Surface.cohomology_zero_above_two (S : Surface) (A : LineBundle S.scheme)
    (hA : A.IsAmple) (M : S.scheme.Modules) [M.IsQuasicoherent]
    (n : ℕ) (x : cohomology M (n+3)) : x = 0 := by
  let := S.isSeparated
  obtain ⟨U,hU,hcover⟩ := S.three_affine_opens A hA
  have he : n+3 = 2+n+1 := by omega
  revert x
  rw [he]
  exact FiniteCoverCohomology.cover_ext_zero 2 U hU hcover M n
theorem Surface.lineBundle_cohomology_zero_above_two (S : Surface)
    (A : LineBundle S.scheme) (hA : A.IsAmple) (L : LineBundle S.scheme)
    (n : ℕ) (x : cohomology L.sheaf (n+3)) : x = 0 := by
  let := L.quasicoherent
  exact S.cohomology_zero_above_two A hA L.sheaf n x
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 204: OAI.AlgebraicGeometry.Seshadri.Cohomology.LaurentPlane
section
namespace MaximalSeshadri.LaurentPlane
noncomputable section
public abbrev Ring (K : Type*) [CommRing K] := AddMonoidAlgebra K (ℤ × ℤ)
public def T {K : Type*} [CommRing K] (z : ℤ × ℤ) : Ring K :=
  AddMonoidAlgebra.single z 1
@[simp] lemma T_zero {K : Type*} [CommRing K] : T (K := K) 0 = 1 := rfl
lemma T_add {K : Type*} [CommRing K] (a b : ℤ × ℤ) :
    T (K := K) (a+b) = T a * T b := by
  simp [T, AddMonoidAlgebra.single_mul_single]
section Evaluation
variable {K R : Type*} [CommRing K] [CommRing R]
public def monomials (u v : Rˣ) : Multiplicative (ℤ × ℤ) →* R where
  toFun z := ↑(u ^ z.toAdd.1 * v ^ z.toAdd.2)
  map_one' := by simp
  map_mul' z w := by
    change ↑(u ^ (z.toAdd.1 + w.toAdd.1) * v ^ (z.toAdd.2 + w.toAdd.2)) =
      (↑(u ^ z.toAdd.1 * v ^ z.toAdd.2) : R) * ↑(u ^ w.toAdd.1 * v ^ w.toAdd.2)
    simp only [zpow_add, Units.val_mul]
    ring
public def eval (k : K →+* R) (u v : Rˣ) : Ring K →+* R :=
  AddMonoidAlgebra.liftNCRingHom k (monomials u v) (fun _ _ => .all _ _)
@[simp] lemma eval_T (k : K →+* R) (u v : Rˣ) (z : ℤ × ℤ) :
    eval k u v (T z) = ↑(u ^ z.1 * v ^ z.2) := by
  simp [eval, T, monomials, AddMonoidAlgebra.liftNCRingHom_single]
@[simp] lemma eval_algebraMap (k : K →+* R) (u v : Rˣ) (a : K) :
    eval k u v (algebraMap K (Ring K) a) = k a := by
  change eval k u v (AddMonoidAlgebra.single 0 a) = k a
  simp [eval, monomials, AddMonoidAlgebra.liftNCRingHom_single]
end Evaluation
theorem finite_of_clearing {P R N M : Type*} [CommRing P] [CommRing R]
    [AddCommGroup N] [AddCommGroup M] [Module P N] [Module R M]
    [Module.Finite P N] (e : P →+* R) (f : N →+ M)
    (hf : ∀ p n, f (p • n) = e p • f n)
    (hclear : ∀ m : M, ∃ r : R, ∃ n : N, m = r • f n) : Module.Finite R M := by
  classical
  obtain ⟨d,s,hs⟩ := Module.Finite.exists_fin (R := P) (M := N)
  let V := Submodule.span R (Set.range (fun i => f (s i)))
  have image (n : N) : f n ∈ V := by
    have hn : n ∈ Submodule.span P (Set.range s) := hs ▸ Submodule.mem_top
    induction hn using Submodule.span_induction with
    | mem n hn =>
      obtain ⟨i,rfl⟩ := hn
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero => simp
    | add n m hn hm ih ih' => simpa only [map_add] using V.add_mem ih ih'
    | smul p n hn ih => rw [hf]; exact V.smul_mem (e p) ih
  have hV : V = ⊤ := by
    apply top_unique
    intro m hm
    obtain ⟨r,n,rfl⟩ := hclear m
    exact V.smul_mem r (image n)
  exact Module.Finite.of_fg_top (hV ▸ Submodule.fg_span (Set.finite_range _))
variable {K M : Type*} [Field K] [AddCommGroup M]
  [Module K M] [Module (Ring K) M] [IsScalarTower K (Ring K) M]
theorem quotient_finite [Module.Finite (Ring K) M]
    (A B C : Submodule K M)
    (hA : ∀ z : ℤ × ℤ, 0 ≤ z.2 → ∀ x ∈ A, T (K := K) z • x ∈ A)
    (hB : ∀ z : ℤ × ℤ, 0 ≤ z.1 → ∀ x ∈ B, T (K := K) z • x ∈ B)
    (hC : ∀ z : ℤ × ℤ, z.1 + z.2 ≤ 0 → ∀ x ∈ C, T (K := K) z • x ∈ C)
    (locA : ∀ x : M, ∃ n : ℕ, T (K := K) (0,(n : ℤ)) • x ∈ A)
    (locB : ∀ x : M, ∃ n : ℕ, T (K := K) ((n : ℤ),0) • x ∈ B)
    (locC : ∀ x : M, ∃ n : ℕ, T (K := K) (0,-(n : ℤ)) • x ∈ C) :
    Module.Finite K (M ⧸ ((A ⊔ B) ⊔ C)) := by
  classical
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := Ring K) (M := M)
  choose a ha using fun i : Fin n => locA (s i)
  choose b hb using fun i : Fin n => locB (s i)
  choose c hc using fun i : Fin n => locC (s i)
  let Q := (A ⊔ B) ⊔ C
  let q := Q.mkQ
  let J := (i : Fin n) ×
    (↥(Finset.Icc (-(c i : ℤ) - a i) (b i : ℤ)) ×
     ↥(Finset.Icc (-(c i : ℤ) - b i) (a i : ℤ)))
  let g : J → M ⧸ Q := fun v => q (T (K := K) (v.2.1.val, v.2.2.val) • s v.1)
  let W := Submodule.span K (Set.range g)
  have monomial (i : Fin n) (z : ℤ × ℤ) : q (T (K := K) z • s i) ∈ W := by
    by_cases hzA : (a i : ℤ) ≤ z.2
    · have he : z = (z.1, z.2 - a i) + (0, (a i : ℤ)) := by ext <;> simp
      have hm : T (K := K) z • s i ∈ A := by
        rw [he, T_add, mul_smul]
        exact hA _ (by dsimp; omega) _ (ha i)
      have hq : q (T (K := K) z • s i) = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr
        ((show A ≤ Q from le_sup_of_le_left le_sup_left) hm)
      rw [hq]; exact W.zero_mem
    · by_cases hzB : (b i : ℤ) ≤ z.1
      · have he : z = (z.1 - b i, z.2) + ((b i : ℤ), 0) := by ext <;> simp
        have hm : T (K := K) z • s i ∈ B := by
          rw [he, T_add, mul_smul]
          exact hB _ (by dsimp; omega) _ (hb i)
        have hq : q (T (K := K) z • s i) = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr
          ((show B ≤ Q from le_sup_of_le_left le_sup_right) hm)
        rw [hq]; exact W.zero_mem
      · by_cases hzC : z.1 + z.2 ≤ -(c i : ℤ)
        · have he : z = (z.1, z.2 + c i) + (0, -(c i : ℤ)) := by ext <;> simp
          have hm : T (K := K) z • s i ∈ C := by
            rw [he, T_add, mul_smul]
            exact hC _ (by dsimp; omega) _ (hc i)
          have hq : q (T (K := K) z • s i) = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr
            ((show C ≤ Q from le_sup_right) hm)
          rw [hq]; exact W.zero_mem
        · exact Submodule.subset_span
            ⟨⟨i, ⟨⟨z.1, Finset.mem_Icc.mpr (by omega)⟩,
                   ⟨z.2, Finset.mem_Icc.mpr (by omega)⟩⟩⟩, rfl⟩
  have scalar_monomial (i : Fin n) (p : Ring K) : q (p • s i) ∈ W := by
    induction p using AddMonoidAlgebra.induction_on with
    | of z => exact monomial i z
    | add p p' hp hp' => simpa only [add_smul, map_add] using W.add_mem hp hp'
    | smul d p hp =>
      rw [smul_assoc, map_smul]
      exact W.smul_mem d hp
  have spans : W = ⊤ := by
    apply top_unique
    intro x hx
    clear hx
    obtain ⟨m, rfl⟩ := Q.mkQ_surjective x
    have hm : m ∈ Submodule.span (Ring K) (Set.range s) := hs ▸ Submodule.mem_top
    have hp : ∀ p : Ring K, q (p • m) ∈ W := by
      induction hm using Submodule.span_induction with
      | mem m hm => obtain ⟨i,rfl⟩ := hm; exact scalar_monomial i
      | zero => intro p; simp
      | add x y hx hy ihx ihy =>
        intro p
        simpa only [smul_add, map_add] using W.add_mem (ihx p) (ihy p)
      | smul a x hx ih => intro p; simpa only [smul_smul] using ih (p * a)
    change q m ∈ W
    simpa only [one_smul] using hp 1
  exact Module.Finite.of_fg_top (spans ▸ Submodule.fg_span (Set.finite_range g))
end
end MaximalSeshadri.LaurentPlane
end
end
section -- MOD 205: OAI.AlgebraicGeometry.Seshadri.Geometry.PlaneChartAlgebra
section
namespace MaximalSeshadri.LaurentPlane
noncomputable section
variable {K A R : Type*} [CommRing K] [CommRing A] [CommRing R]
lemma map_unit_zpow (f : A →+* R) (a : Aˣ) (n : ℤ) :
    f (a ^ n : Aˣ) = ((Units.map f a) ^ n : Rˣ) := by
  change (((Units.map f.toMonoidHom) (a ^ n) : Rˣ) : R) = _
  exact congrArg Units.val (map_zpow (Units.map f.toMonoidHom) a n)
lemma lift_cone_left (k : K →+* R) (u v : Rˣ) (f : A →+* R)
    (x : Aˣ) (y : A) (hx : Units.map f x = u) (hy : f y = v)
    (z : ℤ × ℤ) (hz : 0 ≤ z.2) :
    f (↑(x ^ z.1) * y ^ z.2.toNat) = eval k u v (T z) := by
  rw [map_mul, map_pow, map_unit_zpow, hx, hy, eval_T, Units.val_mul]
  have he : z.2 = (z.2.toNat : ℤ) := (Int.toNat_of_nonneg hz).symm
  rw [he, zpow_natCast, Units.val_pow_eq_pow_val]
  simp [max_eq_left hz]
lemma lift_cone_right (k : K →+* R) (u v : Rˣ) (f : A →+* R)
    (x : A) (y : Aˣ) (hx : f x = u) (hy : Units.map f y = v)
    (z : ℤ × ℤ) (hz : 0 ≤ z.1) :
    f (x ^ z.1.toNat * ↑(y ^ z.2)) = eval k u v (T z) := by
  rw [map_mul, map_pow, map_unit_zpow, hx, hy, eval_T, Units.val_mul]
  have he : z.1 = (z.1.toNat : ℤ) := (Int.toNat_of_nonneg hz).symm
  rw [he, zpow_natCast, Units.val_pow_eq_pow_val]
  simp [max_eq_left hz]
lemma lift_cone_top (k : K →+* R) (u v : Rˣ) (f : A →+* R)
    (x : Aˣ) (y : A) (hx : Units.map f x = u * v⁻¹) (hy : f y = ↑(v⁻¹))
    (z : ℤ × ℤ) (hz : z.1 + z.2 ≤ 0) :
    f (↑(x ^ z.1) * y ^ (-(z.1 + z.2)).toNat) = eval k u v (T z) := by
  rw [map_mul, map_pow, map_unit_zpow, hx, hy, eval_T]
  have hn : ((-(z.1 + z.2)).toNat : ℤ) = -(z.1 + z.2) :=
    Int.toNat_of_nonneg (by omega)
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hn, ← Units.val_mul]
  congr 1
  rw [mul_zpow, mul_assoc, ← zpow_add]
  have he : z.1 + -(z.1 + z.2) = -z.2 := by omega
  rw [he]
  simp
theorem finite_laurent_of_chart {P N M : Type*} [CommRing P]
    [AddCommGroup N] [AddCommGroup M] [Module P N] [Module R M]
    [Module.Finite P N] (k : K →+* R) (u v : Rˣ)
    (e : P →+* Ring K) (F : N →+ M)
    (hF : ∀ p n, F (p • n) = eval k u v (e p) • F n)
    (hclear : ∀ m : M, ∃ d : ℕ, ∃ n : N, (↑u * ↑v : R)^d • m = F n) :
    letI := Module.compHom M (eval k u v)
    Module.Finite (Ring K) M := by
  let := Module.compHom M (eval k u v)
  apply finite_of_clearing e F hF
  intro m
  obtain ⟨d,n,hn⟩ := hclear m
  refine ⟨T (-(d : ℤ),-(d : ℤ)),n,?_⟩
  change m = eval k u v (T (-(d : ℤ),-(d : ℤ))) • F n
  rw [eval_T, ← hn, ← mul_smul]
  have he : ↑(u ^ (-(d : ℤ)) * v ^ (-(d : ℤ))) * (↑u * ↑v : R)^d = 1 := by
    rw [← Units.val_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    suffices u ^ (-(d : ℤ)) * v ^ (-(d : ℤ)) * (u * v)^d = 1 by
      exact congrArg Units.val this
    rw [← mul_zpow, zpow_neg, zpow_natCast]
    exact inv_mul_cancel _
  rw [he, one_smul]
end
end MaximalSeshadri.LaurentPlane
end
end
section -- MOD 206: OAI.AlgebraicGeometry.Seshadri.Sheaves.PlaneModules
section
namespace MaximalSeshadri.Geometry.BaseSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.LaurentPlane
variable {K : Type} [CommRing K] {X Y : Scheme.{0}}
public abbrev laurentModule (k : K →+* Γ(Y,⊤)) (u v : Γ(Y,⊤)ˣ) (N : Y.Modules) :
    Module (LaurentPlane.Ring K) (Sections k N ⊤) :=
  Module.compHom (Sections k N ⊤) (LaurentPlane.eval k u v)
theorem laurentTower (k : K →+* Γ(Y,⊤)) (u v : Γ(Y,⊤)ˣ) (N : Y.Modules) :
    letI := laurentModule k u v N
    IsScalarTower K (LaurentPlane.Ring K) (Sections k N ⊤) := by
  let := laurentModule k u v N
  apply IsScalarTower.of_algebraMap_smul
  intro r m
  change LaurentPlane.eval k u v (algebraMap K (LaurentPlane.Ring K) r) •
    (m : OpenSections N ⊤) = k r • (m : OpenSections N ⊤)
  rw [LaurentPlane.eval_algebraMap]
theorem chartMap_clearing [IsAffine X]
    (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (M : X.Modules) [M.IsQuasicoherent] {N : Y.Modules} (e : M.restrict f ≅ N)
    (a : Γ(X,⊤)) (ha : f.opensRange = X.basicOpen a) (m : Sections kY N ⊤) :
    ∃ d : ℕ, f.appTop a ^ d • m ∈ (chartMap kX kY f hk M e).range := by
  let := Module.compHom (OpenSections N ⊤) f.appTop.hom
  let F := chartModuleMap M f e
  let : IsLocalizedModule.Away a F := chartModuleMap_localize M f e a ha
  obtain ⟨d,n,hn⟩ := (inferInstance : IsLocalizedModule.Away a F).surj _ _ m
  refine ⟨d,n,?_⟩
  change f.appTop (a^d) • (m : OpenSections N ⊤) = F n at hn
  change F n = f.appTop a ^ d • (m : OpenSections N ⊤)
  rw [map_pow] at hn
  exact hn.symm
theorem laurent_finite_of_affine [IsAffine X] {P : Type} [CommRing P]
    (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (L : LineBundle X) {N : Y.Modules} (d : L.sheaf.restrict f ≅ N)
    (a b : Γ(X,⊤)) (hopen : f.opensRange = X.basicOpen (a*b))
    (u v : Γ(Y,⊤)ˣ) (hu : f.appTop a = u) (hv : f.appTop b = v)
    (p : P →+* Γ(X,⊤)) (hp : p.Finite) (e : P →+* LaurentPlane.Ring K)
    (he : f.appTop.hom.comp p = (LaurentPlane.eval kY u v).comp e) :
    letI := laurentModule kY u v N
    Module.Finite (LaurentPlane.Ring K) (Sections kY N ⊤) := by
  let := laurentModule kY u v N
  let : Algebra P Γ(X,⊤) := p.toAlgebra
  let : Module.Finite P Γ(X,⊤) := hp
  let : Module P (Sections kX L.sheaf ⊤) := Module.compHom _ p
  let : Module.Finite Γ(X,⊤) (Sections kX L.sheaf ⊤) := L.affine_openSections_finite
  let : IsScalarTower P Γ(X,⊤) (Sections kX L.sheaf ⊤) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  let : Module.Finite P (Sections kX L.sheaf ⊤) := Module.Finite.trans Γ(X,⊤) _
  let F := chartMap kX kY f hk L.sheaf d
  apply LaurentPlane.finite_laurent_of_chart kY u v e F.toAddMonoidHom
  · intro q m
    change F (p q • m) = _
    rw [chartMap_smul]
    exact congrArg (fun c : Γ(Y,⊤) => c • F m) (RingHom.congr_fun he q)
  · intro m
    obtain ⟨n,z,hz⟩ := chartMap_clearing kX kY f hk L.sheaf d (a*b) hopen m
    refine ⟨n,z,?_⟩
    change (↑u * ↑v : Γ(Y,⊤))^n • m = chartMap kX kY f hk L.sheaf d z
    simpa only [map_mul,hu,hv] using hz.symm
lemma chartMap_monomial_mem
    (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (M : X.Modules) {N : Y.Modules} (e : M.restrict f ≅ N)
    (u v : Γ(Y,⊤)ˣ) (z : ℤ × ℤ)
    (h : ∃ a : Γ(X,⊤), f.appTop a = LaurentPlane.eval kY u v (T z)) :
    letI := laurentModule kY u v N
    ∀ m ∈ (chartMap kX kY f hk M e).range,
      T (K := K) z • m ∈ (chartMap kX kY f hk M e).range := by
  let := laurentModule kY u v N
  rintro m ⟨n,rfl⟩
  obtain ⟨a,ha⟩ := h
  refine ⟨a • n,?_⟩
  change chartMap kX kY f hk M e (a • n) =
    LaurentPlane.eval kY u v (T z) • chartMap kX kY f hk M e n
  rw [chartMap_smul,ha]
end
end MaximalSeshadri.Geometry.BaseSections
end
end
section -- MOD 207: OAI.AlgebraicGeometry.Seshadri.Cohomology.PlaneCechFinite
section
namespace MaximalSeshadri.Geometry.BaseSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.LaurentPlane
variable {K : Type} [Field K] {A B C W : Scheme.{0}}
theorem three_chart_quotient_finite [IsAffine A] [IsAffine B] [IsAffine C]
    (kA : K →+* Γ(A,⊤)) (kB : K →+* Γ(B,⊤))
    (kC : K →+* Γ(C,⊤)) (kW : K →+* Γ(W,⊤))
    (a : W ⟶ A) (b : W ⟶ B) (c : W ⟶ C)
    [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion c]
    (hka : a.appTop.hom.comp kA = kW) (hkb : b.appTop.hom.comp kB = kW)
    (hkc : c.appTop.hom.comp kC = kW)
    (LA : LineBundle A) (LB : LineBundle B) (LC : LineBundle C) (N : W.Modules)
    (ea : LA.sheaf.restrict a ≅ N) (eb : LB.sheaf.restrict b ≅ N)
    (ec : LC.sheaf.restrict c ≅ N)
    (u v : Γ(W,⊤)ˣ)
    (ax : Γ(A,⊤)ˣ) (ay : Γ(A,⊤)) (bx : Γ(B,⊤)) (by' : Γ(B,⊤)ˣ)
    (cx : Γ(C,⊤)ˣ) (cy : Γ(C,⊤))
    (hax : Units.map a.appTop.hom ax = u) (hay : a.appTop ay = v)
    (hbx : b.appTop bx = u) (hby : Units.map b.appTop.hom by' = v)
    (hcx : Units.map c.appTop.hom cx = u*v⁻¹) (hcy : c.appTop cy = ↑(v⁻¹))
    (ha : a.opensRange = A.basicOpen ay) (hb : b.opensRange = B.basicOpen bx)
    (hc : c.opensRange = C.basicOpen cy)
    (hfin : letI := laurentModule kW u v N
      Module.Finite (LaurentPlane.Ring K) (Sections kW N ⊤)) :
    Module.Finite K (Sections kW N ⊤ ⧸
      (((chartMap kA kW a hka LA.sheaf ea).range ⊔
        (chartMap kB kW b hkb LB.sheaf eb).range) ⊔
        (chartMap kC kW c hkc LC.sheaf ec).range)) := by
  let := laurentModule kW u v N
  let := laurentTower kW u v N
  let := hfin
  apply LaurentPlane.quotient_finite
  · intro z hz
    apply chartMap_monomial_mem kA kW a hka LA.sheaf ea u v z
    exact ⟨_,LaurentPlane.lift_cone_left kW u v a.appTop.hom ax ay hax hay z hz⟩
  · intro z hz
    apply chartMap_monomial_mem kB kW b hkb LB.sheaf eb u v z
    exact ⟨_,LaurentPlane.lift_cone_right kW u v b.appTop.hom bx by' hbx hby z hz⟩
  · intro z hz
    apply chartMap_monomial_mem kC kW c hkc LC.sheaf ec u v z
    exact ⟨_,LaurentPlane.lift_cone_top kW u v c.appTop.hom cx cy hcx hcy z hz⟩
  · intro m
    obtain ⟨n,hn⟩ := chartMap_clearing kA kW a hka LA.sheaf ea ay ha m
    refine ⟨n,?_⟩
    change LaurentPlane.eval kW u v (T (0,(n : ℤ))) • m ∈ _
    simpa only [eval_T, zpow_zero, one_mul, zpow_natCast, Units.val_pow_eq_pow_val, hay] using hn
  · intro m
    obtain ⟨n,hn⟩ := chartMap_clearing kB kW b hkb LB.sheaf eb bx hb m
    refine ⟨n,?_⟩
    change LaurentPlane.eval kW u v (T ((n : ℤ),0)) • m ∈ _
    simpa only [eval_T, zpow_zero, mul_one, zpow_natCast, Units.val_pow_eq_pow_val, hbx] using hn
  · intro m
    obtain ⟨n,hn⟩ := chartMap_clearing kC kW c hkc LC.sheaf ec cy hc m
    refine ⟨n,?_⟩
    change LaurentPlane.eval kW u v (T (0,-(n : ℤ))) • m ∈ _
    rw [eval_T]
    simp only [zpow_zero, one_mul, zpow_neg, zpow_natCast]
    rw [← inv_pow, Units.val_pow_eq_pow_val]
    simpa only [hcy] using hn
end
end MaximalSeshadri.Geometry.BaseSections
end
end
section -- MOD 208: OAI.AlgebraicGeometry.Seshadri.Cohomology.SurfaceCech
section
namespace MaximalSeshadri.ExtCokernel
noncomputable section
open CategoryTheory CategoryTheory.Abelian
universe w v u t
variable {K : Type t} [CommRing K] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear K C] [HasExt.{w} C] {S : ShortComplex C}
public def higherQuotientEquiv (hS : S.ShortExact) (M : C) (n : ℕ)
    (hvan : ∀ x : Ext S.X₂ M (n+1), x = 0) :
    (Ext S.X₁ M n ⧸ LinearMap.range
      ((Ext.mk₀ S.f).precompOfLinear K M (zero_add n))) ≃ₗ[K]
      Ext S.X₃ M (n+1) := by
  let d := hS.extClass.precompOfLinear K M (show 1+n=n+1 by omega)
  have hd : Function.Surjective d := by
    intro x
    obtain ⟨y,hy⟩ := Ext.contravariant_sequence_exact₃ hS M x (hvan _)
      (n₀ := n) (by omega)
    exact ⟨y,hy⟩
  have hk : LinearMap.range ((Ext.mk₀ S.f).precompOfLinear K M (zero_add n)) =
      d.ker := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact hS.extClass_comp_assoc (h := by omega) y
    · intro hx
      exact Ext.contravariant_sequence_exact₁ hS M x (by omega) hx
  exact (Submodule.quotEquivOfEq _ _ hk).trans (d.quotKerEquivOfSurjective hd)
end
end MaximalSeshadri.ExtCokernel
namespace MaximalSeshadri.ModuleMayerVietoris
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Abelian
open ModuleFlasque
universe u
variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
lemma freeOpenMap_comp {U V W : Opens X} (h : U ⟶ V) (g : V ⟶ W) :
    freeOpenMap R h ≫ freeOpenMap R g = freeOpenMap R (h ≫ g) := by
  exact ((freeOpenFunctor R).map_comp h g).symm
public def shortComplexMap {U V U' V' : Opens X} (hU : U ≤ U') (hV : V ≤ V') :
    shortComplex R U V ⟶ shortComplex R U' V' where
  τ₁ := freeOpenMap R (homOfLE (inf_le_inf hU hV))
  τ₂ := biprod.map (freeOpenMap R (homOfLE hU)) (freeOpenMap R (homOfLE hV))
  τ₃ := freeOpenMap R (homOfLE (sup_le_sup hU hV))
  comm₁₂ := by
    apply biprod.hom_ext
    · simp only [shortComplex, Category.assoc, biprod.map_fst, biprod.lift_fst_assoc,
        biprod.lift_fst, freeOpenMap_comp]
      rfl
    · simp only [shortComplex, Category.assoc, biprod.map_snd, biprod.lift_snd_assoc,
        biprod.lift_snd, Preadditive.neg_comp, Preadditive.comp_neg, freeOpenMap_comp]
      rfl
  comm₂₃ := by
    apply biprod.hom_ext'
    · simp only [shortComplex, biprod.inl_map_assoc, biprod.inl_desc_assoc,
        biprod.inl_desc, freeOpenMap_comp]
      rfl
    · simp only [shortComplex, biprod.inr_map_assoc, biprod.inr_desc_assoc,
        biprod.inr_desc, freeOpenMap_comp]
      rfl
end
end MaximalSeshadri.ModuleMayerVietoris
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Abelian
open ModuleFlasque ModuleMayerVietoris
variable {X : Scheme.{0}}
local instance surfaceCechLinear : Linear Γ(X,⊤) (SheafOfModules X.ringCatSheaf) :=
  sheafLinear X
local instance surfaceCechHasExt : HasExt.{1} (SheafOfModules X.ringCatSheaf) := schemeHasExt
local instance surfaceCechFreeHomGroup (target : X.Modules) (chart : X.Opens) :
    AddCommGroup ((freeOpen X.ringCatSheaf chart : X.Modules) ⟶ target) :=
  Preadditive.homGroup (C := X.Modules) _ _
local instance surfaceCechFreeHomModule (target : X.Modules) (chart : X.Opens) :
    Module Γ(X,⊤) ((freeOpen X.ringCatSheaf chart : X.Modules) ⟶ target) :=
  sheafHomModule X _ _
public def openBoundary (M : X.Modules) (U V : X.Opens) (n : ℕ) :
    Ext.{1} (C := X.Modules) (FiniteCoverCohomology.freeOpenModule (U ⊓ V)) M n →ₗ[Γ(X,⊤)]
      Ext.{1} (C := X.Modules) (FiniteCoverCohomology.freeOpenModule (U ⊔ V)) M (n+1) :=
  (shortComplex_shortExact (X := X.carrier) X.ringCatSheaf U V).extClass.precompOfLinear Γ(X,⊤) M
    (by omega)
lemma openBoundary_left (M : X.Modules) (U V : X.Opens) (n : ℕ)
    (x : Ext.{1} (C := X.Modules) (FiniteCoverCohomology.freeOpenModule U) M n) :
    openBoundary M U V n
      ((Ext.mk₀ (freeOpenMap (X := X.carrier) X.ringCatSheaf (homOfLE inf_le_left))).comp x
        (zero_add n)) = 0 := by
  let complex : ShortComplex X.Modules := shortComplex (X := X.carrier) X.ringCatSheaf U V
  let exactness : complex.ShortExact := shortComplex_shortExact (X := X.carrier) X.ringCatSheaf U V
  let projection : complex.X₂ ⟶ FiniteCoverCohomology.freeOpenModule U :=
    biprod.fst (X := FiniteCoverCohomology.freeOpenModule U)
      (Y := FiniteCoverCohomology.freeOpenModule V)
  let inclusion : complex.X₁ ⟶
      FiniteCoverCohomology.freeOpenModule U :=
    freeOpenMap (X := X.carrier) X.ringCatSheaf (homOfLE inf_le_left)
  have factor : complex.f ≫ projection = inclusion := by
    exact biprod.lift_fst (C := X.Modules)
      (X := FiniteCoverCohomology.freeOpenModule U)
      (Y := FiniteCoverCohomology.freeOpenModule V) _ _
  have boundaryZero := exactness.extClass_comp_assoc (C := X.Modules)
    (h := show 1 + n = n + 1 by omega)
    ((Ext.mk₀ (C := X.Modules) projection).comp x (zero_add n))
  rw [Ext.mk₀_comp_mk₀_assoc (C := X.Modules), factor] at boundaryZero
  exact boundaryZero
lemma openBoundary_right (M : X.Modules) (U V : X.Opens) (n : ℕ)
    (x : Ext.{1} (C := X.Modules) (FiniteCoverCohomology.freeOpenModule V) M n) :
    openBoundary M U V n
      ((Ext.mk₀ (freeOpenMap (X := X.carrier) X.ringCatSheaf (homOfLE inf_le_right))).comp x
        (zero_add n)) = 0 := by
  let complex : ShortComplex X.Modules := shortComplex (X := X.carrier) X.ringCatSheaf U V
  let exactness : complex.ShortExact := shortComplex_shortExact (X := X.carrier) X.ringCatSheaf U V
  let projection : complex.X₂ ⟶ FiniteCoverCohomology.freeOpenModule V :=
    -(biprod.snd (X := FiniteCoverCohomology.freeOpenModule U)
      (Y := FiniteCoverCohomology.freeOpenModule V))
  let inclusion : complex.X₁ ⟶
      FiniteCoverCohomology.freeOpenModule V :=
    freeOpenMap (X := X.carrier) X.ringCatSheaf (homOfLE inf_le_right)
  have factor : complex.f ≫ projection = inclusion := by
    exact (Preadditive.comp_neg _ _).trans
      ((congrArg Neg.neg (biprod.lift_snd (C := X.Modules)
        (X := FiniteCoverCohomology.freeOpenModule U)
        (Y := FiniteCoverCohomology.freeOpenModule V) _ _)).trans (neg_neg _))
  have boundaryZero := exactness.extClass_comp_assoc (C := X.Modules)
    (h := show 1 + n = n + 1 by omega)
    ((Ext.mk₀ (C := X.Modules) projection).comp x (zero_add n))
  rw [Ext.mk₀_comp_mk₀_assoc (C := X.Modules), factor] at boundaryZero
  exact boundaryZero
lemma openBoundary_natural (M : X.Modules) {U V U' V' : X.Opens}
    (hU : U ≤ U') (hV : V ≤ V') (n : ℕ)
    (x : Ext.{1} (C := X.Modules) (FiniteCoverCohomology.freeOpenModule (U' ⊓ V')) M n) :
    openBoundary M U V n
      ((Ext.mk₀ (freeOpenMap (X := X.carrier) X.ringCatSheaf (homOfLE (inf_le_inf hU hV)))).comp x
        (zero_add n)) =
      (Ext.mk₀ (freeOpenMap (X := X.carrier) X.ringCatSheaf (homOfLE (sup_le_sup hU hV)))).comp
        (openBoundary M U' V' n x) (zero_add (n+1)) := by
  let complex : ShortComplex X.Modules := shortComplex (X := X.carrier) X.ringCatSheaf U V
  let complex' : ShortComplex X.Modules := shortComplex (X := X.carrier) X.ringCatSheaf U' V'
  let exactness : complex.ShortExact := shortComplex_shortExact (X := X.carrier) X.ringCatSheaf U V
  let exactness' : complex'.ShortExact := shortComplex_shortExact (X := X.carrier) X.ringCatSheaf U' V'
  let morphism : complex ⟶ complex' := shortComplexMap (X := X.carrier) X.ringCatSheaf hU hV
  let extension : Ext.{1} (C := X.Modules) complex'.X₁ M n := x
  have naturality := exactness.extClass_naturality exactness' morphism
  change exactness.extClass.comp ((Ext.mk₀ (C := X.Modules) morphism.τ₁).comp extension (zero_add n))
      (show 1 + n = n + 1 by omega) =
    (Ext.mk₀ (C := X.Modules) morphism.τ₃).comp
      (exactness'.extClass.comp extension (show 1 + n = n + 1 by omega)) (zero_add (n+1))
  rw [← Ext.comp_assoc_of_second_deg_zero, naturality]
  exact Ext.comp_assoc _ _ _ (by omega) (by omega) (by omega)
public def tripleOpen (U V W : X.Opens) : X.Opens := (U ⊓ W) ⊓ (V ⊓ W)
public def overlapIso (U V W : X.Opens) :
    FiniteCoverCohomology.freeOpenModule ((U ⊓ W) ⊔ (V ⊓ W)) ≅
      FiniteCoverCohomology.freeOpenModule ((U ⊔ V) ⊓ W) :=
  (freeOpenFunctor (X := X.carrier) X.ringCatSheaf).mapIso (eqToIso (show ((U ⊓ W) ⊔ (V ⊓ W)) = ((U ⊔ V) ⊓ W) from
    (inf_sup_right U V W).symm))
public def tripleSectionBoundary (M : X.Modules) (U V W : X.Opens) :
    OpenSections M (tripleOpen U V W) →ₗ[Γ(X,⊤)]
      Ext.{1} (C := X.Modules) (FiniteCoverCohomology.freeOpenModule ((U ⊔ V) ⊔ W)) M 2 :=
  (openBoundary M (U ⊔ V) W 1).comp
    ((extSourceIso (overlapIso U V W) M 1).toLinearMap.comp
      ((openBoundary M (U ⊓ W) (V ⊓ W) 0).comp
        ((Ext.linearEquiv₀ (C := X.Modules) (R := Γ(X,⊤))
          (X := FiniteCoverCohomology.freeOpenModule (tripleOpen U V W)) (Y := M)).symm.toLinearMap.comp
          (freeOpenLinearEquiv M (tripleOpen U V W)).symm.toLinearMap)))
lemma openBoundary_surjective (M : X.Modules) (U V : X.Opens) (n : ℕ)
    (hU : ∀ x : Ext.{1} (C := X.Modules) (FiniteCoverCohomology.freeOpenModule U) M (n+1), x = 0)
    (hV : ∀ x : Ext.{1} (C := X.Modules) (FiniteCoverCohomology.freeOpenModule V) M (n+1), x = 0) :
    Function.Surjective (openBoundary M U V n) := by
  have hmid (y : Ext.{1} (C := X.Modules)
      (FiniteCoverCohomology.freeOpenModule U ⊞ FiniteCoverCohomology.freeOpenModule V)
      M (n+1)) : y = 0 := by
    apply (Ext.biprodAddEquiv (C := X.Modules)).injective
    apply Prod.ext
    · simpa only [map_zero, Ext.biprodAddEquiv_apply_fst, Prod.fst_zero] using
        hU ((Ext.mk₀ biprod.inl).comp y (zero_add _))
    · simpa only [map_zero, Ext.biprodAddEquiv_apply_snd, Prod.snd_zero] using
        hV ((Ext.mk₀ biprod.inr).comp y (zero_add _))
  intro x
  exact Ext.contravariant_sequence_exact₃
    (shortComplex_shortExact (X := X.carrier) X.ringCatSheaf U V) M x (hmid _) (n₀ := n) (by omega)
theorem tripleSectionBoundary_surjective [IsNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent] (U V W : X.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hUV : IsAffineOpen (U ⊓ V))
    (hUW : IsAffineOpen (U ⊓ W)) (hVW : IsAffineOpen (V ⊓ W)) :
    Function.Surjective (tripleSectionBoundary M U V W) := by
  apply Function.Surjective.comp
    (openBoundary_surjective M (U ⊔ V) W 1
        (ModuleMayerVietoris.union_ext_zero (X := X.carrier) X.ringCatSheaf U V M 1
        (FiniteCoverCohomology.affine_open_ext_zero U hU M 1)
        (FiniteCoverCohomology.affine_open_ext_zero V hV M 1)
        (FiniteCoverCohomology.affine_open_ext_zero (U ⊓ V) hUV M 0))
      (FiniteCoverCohomology.affine_open_ext_zero W hW M 1))
  apply Function.Surjective.comp (extSourceIso (overlapIso U V W) M 1).surjective
  apply Function.Surjective.comp
    (openBoundary_surjective M (U ⊓ W) (V ⊓ W) 0
      (FiniteCoverCohomology.affine_open_ext_zero (U ⊓ W) hUW M 0)
      (FiniteCoverCohomology.affine_open_ext_zero (V ⊓ W) hVW M 0))
  exact (Ext.linearEquiv₀ (C := X.Modules) (R := Γ(X,⊤))
    (X := FiniteCoverCohomology.freeOpenModule (tripleOpen U V W)) (Y := M)).symm.surjective.comp
      (freeOpenLinearEquiv M (tripleOpen U V W)).symm.surjective
public def openSectionExt (M : X.Modules) (U : X.Opens) :
    OpenSections M U ≃ₗ[Γ(X,⊤)]
      Ext.{1} (C := X.Modules) (FiniteCoverCohomology.freeOpenModule U) M 0 := by
  let sectionEquiv : (FiniteCoverCohomology.freeOpenModule U ⟶ M) ≃ₗ[Γ(X,⊤)]
      OpenSections M U := freeOpenLinearEquiv M U
  exact sectionEquiv.symm.trans (Ext.linearEquiv₀ (C := X.Modules)
    (X := FiniteCoverCohomology.freeOpenModule U) (Y := M)).symm
lemma openSectionExt_restrict (M : X.Modules) {U V : X.Opens} (h : U ≤ V)
    (x : OpenSections M V) :
    openSectionExt M U (openRestriction M h x) =
      (Ext.mk₀ (freeOpenMap (X := X.carrier) X.ringCatSheaf (homOfLE h))).comp
        (openSectionExt M V x) (zero_add 0) := by
  have he : (freeOpenLinearEquiv M U).symm (openRestriction M h x) =
      freeOpenMap (X := X.carrier) X.ringCatSheaf (homOfLE h) ≫ (freeOpenLinearEquiv M V).symm x := by
    apply (freeOpenLinearEquiv M U).injective
    rw [LinearEquiv.apply_symm_apply, freeOpenLinearEquiv_naturality,
      LinearEquiv.apply_symm_apply]
  exact (congrArg (Ext.mk₀ (C := X.Modules)) he).trans
    (Ext.mk₀_comp_mk₀ (C := X.Modules) _ _).symm
lemma tripleSectionBoundary_apply (M : X.Modules) (U V W : X.Opens)
    (x : OpenSections M (tripleOpen U V W)) :
    tripleSectionBoundary M U V W x =
      openBoundary M (U ⊔ V) W 1
        ((Ext.mk₀ (overlapIso U V W).inv).comp
          (openBoundary M (U ⊓ W) (V ⊓ W) 0 (openSectionExt M _ x)) (zero_add 1)) := rfl
lemma tripleSectionBoundary_left (M : X.Modules) (U V W : X.Opens)
    (x : OpenSections M (U ⊓ W)) :
    tripleSectionBoundary M U V W
      (openRestriction M (show tripleOpen U V W ≤ U ⊓ W from inf_le_left) x) = 0 := by
  have hx := openSectionExt_restrict M
    (show tripleOpen U V W ≤ U ⊓ W from inf_le_left) x
  have hb := openBoundary_left M (U ⊓ W) (V ⊓ W) 0
    (openSectionExt M (U ⊓ W) x)
  rw [tripleSectionBoundary_apply]
  have he := (congrArg (openBoundary M (U ⊓ W) (V ⊓ W) 0) hx).trans hb
  dsimp only [tripleOpen] at he
  let F := (openBoundary M (U ⊔ V) W 1).comp
    (extSourceIso (overlapIso U V W) M 1).toLinearMap
  exact (congrArg F he).trans F.map_zero
lemma tripleSectionBoundary_right (M : X.Modules) (U V W : X.Opens)
    (x : OpenSections M (V ⊓ W)) :
    tripleSectionBoundary M U V W
      (openRestriction M (show tripleOpen U V W ≤ V ⊓ W from inf_le_right) x) = 0 := by
  have hx := openSectionExt_restrict M
    (show tripleOpen U V W ≤ V ⊓ W from inf_le_right) x
  have hb := openBoundary_right M (U ⊓ W) (V ⊓ W) 0
    (openSectionExt M (V ⊓ W) x)
  rw [tripleSectionBoundary_apply]
  have he := (congrArg (openBoundary M (U ⊓ W) (V ⊓ W) 0) hx).trans hb
  dsimp only [tripleOpen] at he
  let F := (openBoundary M (U ⊔ V) W 1).comp
    (extSourceIso (overlapIso U V W) M 1).toLinearMap
  exact (congrArg F he).trans F.map_zero
lemma tripleSectionBoundary_top (M : X.Modules) (U V W : X.Opens)
    (x : OpenSections M (U ⊓ V)) :
    tripleSectionBoundary M U V W
      (openRestriction M (show tripleOpen U V W ≤ U ⊓ V from
        inf_le_inf inf_le_left inf_le_left) x) = 0 := by
  have hx := openSectionExt_restrict M
    (show tripleOpen U V W ≤ U ⊓ V from inf_le_inf inf_le_left inf_le_left) x
  have hn := openBoundary_natural M (show U ⊓ W ≤ U from inf_le_left)
    (show V ⊓ W ≤ V from inf_le_left) 0 (openSectionExt M (U ⊓ V) x)
  have he : (overlapIso U V W).inv ≫
      freeOpenMap (X := X.carrier) X.ringCatSheaf
        (homOfLE (sup_le_sup (show U ⊓ W ≤ U from inf_le_left)
          (show V ⊓ W ≤ V from inf_le_left))) =
      freeOpenMap (X := X.carrier) X.ringCatSheaf (homOfLE (show (U ⊔ V) ⊓ W ≤ U ⊔ V from
        inf_le_left)) := by
    change (freeOpenFunctor (X := X.carrier) X.ringCatSheaf).map _ ≫
      (freeOpenFunctor (X := X.carrier) X.ringCatSheaf).map _ = _
    rw [← Functor.map_comp]
    rfl
  dsimp only [tripleOpen] at hx
  rw [tripleSectionBoundary_apply]
  erw [hx, hn, Ext.mk₀_comp_mk₀_assoc, he]
  exact openBoundary_left M (U ⊔ V) W 1 (openBoundary M U V 0 (openSectionExt M _ x))
public def tripleChartImage (M : X.Modules) (U V W : X.Opens) :
    Submodule Γ(X,⊤) (OpenSections M (tripleOpen U V W)) :=
  ((openRestriction M (show tripleOpen U V W ≤ U ⊓ W from inf_le_left)).range ⊔
   (openRestriction M (show tripleOpen U V W ≤ V ⊓ W from inf_le_right)).range) ⊔
   (openRestriction M (show tripleOpen U V W ≤ U ⊓ V from
      inf_le_inf inf_le_left inf_le_left)).range
lemma tripleChartImage_le_ker (M : X.Modules) (U V W : X.Opens) :
    tripleChartImage M U V W ≤ (tripleSectionBoundary M U V W).ker := by
  refine sup_le (sup_le ?_ ?_) ?_
  · rintro _ ⟨x,rfl⟩
    exact tripleSectionBoundary_left M U V W x
  · rintro _ ⟨x,rfl⟩
    exact tripleSectionBoundary_right M U V W x
  · rintro _ ⟨x,rfl⟩
    exact tripleSectionBoundary_top M U V W x
public def tripleCokernelBoundary (M : X.Modules) (U V W : X.Opens) :
    (OpenSections M (tripleOpen U V W) ⧸ tripleChartImage M U V W) →ₗ[Γ(X,⊤)]
      Ext.{1} (C := X.Modules) (FiniteCoverCohomology.freeOpenModule ((U ⊔ V) ⊔ W)) M 2 :=
  (tripleChartImage M U V W).liftQ (tripleSectionBoundary M U V W)
    (tripleChartImage_le_ker M U V W)
theorem tripleCokernelBoundary_surjective [IsNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent] (U V W : X.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hUV : IsAffineOpen (U ⊓ V))
    (hUW : IsAffineOpen (U ⊓ W)) (hVW : IsAffineOpen (V ⊓ W)) :
    Function.Surjective (tripleCokernelBoundary M U V W) := by
  intro x
  obtain ⟨y,hy⟩ := tripleSectionBoundary_surjective M U V W hU hV hW hUV hUW hVW x
  exact ⟨(tripleChartImage M U V W).mkQ y,hy⟩
public def tripleCohomologyTwo (M : X.Modules) (U V W : X.Opens)
    (hc : (U ⊔ V) ⊔ W = ⊤) :
    (OpenSections M (tripleOpen U V W) ⧸ tripleChartImage M U V W) →ₗ[Γ(X,⊤)]
      cohomology M 2 := by
  let F := tripleCokernelBoundary M U V W
  let e : FiniteCoverCohomology.freeOpenModule ((U ⊔ V) ⊔ W) ≅ structureSheaf X :=
    (freeOpenFunctor (X := X.carrier) X.ringCatSheaf).mapIso (eqToIso hc) ≪≫
    FreeOpenUnit.freeTopIso X.ringCatSheaf
  exact (extSourceIso e M 2).toLinearMap.comp F
theorem tripleCohomologyTwo_surjective [IsNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent] (U V W : X.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hUV : IsAffineOpen (U ⊓ V))
    (hUW : IsAffineOpen (U ⊓ W)) (hVW : IsAffineOpen (V ⊓ W))
    (hc : (U ⊔ V) ⊔ W = ⊤) :
    Function.Surjective (tripleCohomologyTwo M U V W hc) := by
  let e : FiniteCoverCohomology.freeOpenModule ((U ⊔ V) ⊔ W) ≅ structureSheaf X :=
    (freeOpenFunctor (X := X.carrier) X.ringCatSheaf).mapIso (eqToIso hc) ≪≫
    FreeOpenUnit.freeTopIso X.ringCatSheaf
  intro x
  obtain ⟨y, hy⟩ := (extSourceIso e M 2).surjective x
  obtain ⟨z, hz⟩ :=
    tripleCokernelBoundary_surjective M U V W hU hV hW hUV hUW hVW y
  refine ⟨z, ?_⟩
  change extSourceIso e M 2 (tripleCokernelBoundary M U V W z) = x
  rw [hz]
  exact hy
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 209: OAI.AlgebraicGeometry.Seshadri.Cohomology.SurfaceBaseCech
section
namespace MaximalSeshadri.Geometry.BaseSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {K : Type} [Field K] {X : Scheme.{0}}
public def tripleBaseImage (k : K →+* Γ(X,⊤)) (M : X.Modules) (U V W : X.Opens) :
    Submodule K (Sections k M (tripleOpen U V W)) :=
  ((res k M (show tripleOpen U V W ≤ U ⊓ W from inf_le_left)).range ⊔
   (res k M (show tripleOpen U V W ≤ V ⊓ W from inf_le_right)).range) ⊔
   (res k M (show tripleOpen U V W ≤ U ⊓ V from
      inf_le_inf inf_le_left inf_le_left)).range
public def tripleBaseCohomologyTwo (k : K →+* Γ(X,⊤))
    (M : X.Modules) (U V W : X.Opens) (hc : (U ⊔ V) ⊔ W = ⊤) :
    letI := Module.compHom (cohomology M 2) k
    (Sections k M (tripleOpen U V W) ⧸ tripleBaseImage k M U V W) →ₗ[K]
      cohomology M 2 := by
  letI : Algebra K Γ(X,⊤) := k.toAlgebra
  letI := Module.compHom (cohomology M 2) k
  letI : IsScalarTower K Γ(X,⊤) (cohomology M 2) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  letI : Module K (OpenSections M (tripleOpen U V W)) := Module.compHom _ k
  letI : IsScalarTower K Γ(X,⊤) (OpenSections M (tripleOpen U V W)) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  have he : tripleBaseImage k M U V W = (tripleChartImage M U V W).restrictScalars K := by
    have hsup := Submodule.restrictScalars_sup K
      ((openRestriction M (show tripleOpen U V W ≤ U ⊓ W from inf_le_left)).range ⊔
       (openRestriction M (show tripleOpen U V W ≤ V ⊓ W from inf_le_right)).range)
      (openRestriction M (show tripleOpen U V W ≤ U ⊓ V from
        inf_le_inf inf_le_left inf_le_left)).range
    conv_rhs at hsup => rw [Submodule.restrictScalars_sup]
    exact hsup.symm
  let F := ((tripleCohomologyTwo M U V W hc).comp
    (tripleChartImage M U V W).mkQ).restrictScalars K
  refine (tripleBaseImage k M U V W).liftQ F ?_
  intro z hz
  have hz' : z ∈ tripleChartImage M U V W := by
    change z ∈ (tripleChartImage M U V W).restrictScalars K
    rw [← he]
    exact hz
  change tripleCohomologyTwo M U V W hc
    ((tripleChartImage M U V W).mkQ z) = 0
  rw [show (tripleChartImage M U V W).mkQ z = 0 from
    (Submodule.Quotient.mk_eq_zero _).mpr hz', map_zero]
lemma tripleBaseCohomologyTwo_surjective [IsNoetherian X] (k : K →+* Γ(X,⊤))
    (M : X.Modules) [M.IsQuasicoherent] (U V W : X.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hUV : IsAffineOpen (U ⊓ V)) (hUW : IsAffineOpen (U ⊓ W))
    (hVW : IsAffineOpen (V ⊓ W)) (hc : (U ⊔ V) ⊔ W = ⊤) :
    Function.Surjective (tripleBaseCohomologyTwo k M U V W hc) := by
  intro x
  obtain ⟨y,hy⟩ := tripleCohomologyTwo_surjective M U V W hU hV hW hUV hUW hVW hc x
  obtain ⟨z,rfl⟩ := (tripleChartImage M U V W).mkQ_surjective y
  refine ⟨(tripleBaseImage k M U V W).mkQ z, ?_⟩
  exact hy
end
end MaximalSeshadri.Geometry.BaseSections
end
end
section -- MOD 210: OAI.AlgebraicGeometry.Seshadri.Geometry.PlaneCoordinates
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Geometry MaximalSeshadri.Frames
variable {σ : Type} {X : Scheme.{0}} {M : X.Modules}
public def ratioOn (s : σ → (O X ⟶ M)) (i j : σ) (U : X.Opens)
    (hi : U ≤ SectionOpens.isoOpen (s i)) : Γ(U.toScheme,⊤) :=
  coefficient (sectionFrameOn (s i) U hi) (restrictSection U.ι (s j))
@[simp] lemma ratioOn_full (s : σ → (O X ⟶ M)) (i j : σ) :
    ratioOn s i j (SectionOpens.isoOpen (s i)) le_rfl =
      coefficient (sectionFrame (s i)) (restrictSection (SectionOpens.isoOpen (s i)).ι (s j)) := by
  rw [ratioOn, sectionFrameOn_coefficient, Scheme.homOfLE_rfl]
  rfl
@[simp] lemma ratioOn_self (s : σ → (O X ⟶ M)) (i : σ) (U : X.Opens)
    (hi : U ≤ SectionOpens.isoOpen (s i)) : ratioOn s i i U hi = 1 :=
  sectionFrameOn_normalized (s i) U hi
public def ratioUnitOn (s : σ → (O X ⟶ M)) (i j : σ) (U : X.Opens)
    (hi : U ≤ SectionOpens.isoOpen (s i)) (hj : U ≤ SectionOpens.isoOpen (s j)) :
    Γ(U.toScheme,⊤)ˣ :=
  frameChange (sectionFrameOn (s j) U hj) (sectionFrameOn (s i) U hi)
@[simp] lemma ratioUnitOn_val (s : σ → (O X ⟶ M)) (i j : σ) (U : X.Opens)
    (hi : U ≤ SectionOpens.isoOpen (s i)) (hj : U ≤ SectionOpens.isoOpen (s j)) :
    (ratioUnitOn s i j U hi hj : Γ(U.toScheme,⊤)) = ratioOn s i j U hi := by
  have h := coefficient_change (sectionFrameOn (s j) U hj)
    (sectionFrameOn (s i) U hi) (restrictSection U.ι (s j))
  dsimp only [ratioUnitOn, ratioOn]
  simpa only [sectionFrameOn_normalized, mul_one] using h.symm
lemma ratioOn_restrict (s : σ → (O X ⟶ M)) (i j : σ) {U W : X.Opens}
    (hi : U ≤ SectionOpens.isoOpen (s i)) (h : W ≤ U) :
    (X.homOfLE h).appTop (ratioOn s i j U hi) = ratioOn s i j W (h.trans hi) := by
  dsimp only [ratioOn]
  rw [sectionFrameOn_coefficient, sectionFrameOn_coefficient]
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Scheme.homOfLE_homOfLE]
lemma ratioUnitOn_restrict (s : σ → (O X ⟶ M)) (i j : σ) {U W : X.Opens}
    (hi : U ≤ SectionOpens.isoOpen (s i)) (hj : U ≤ SectionOpens.isoOpen (s j))
    (h : W ≤ U) :
    Units.map (X.homOfLE h).appTop.hom (ratioUnitOn s i j U hi hj) =
      ratioUnitOn s i j W (h.trans hi) (h.trans hj) := by
  apply Units.ext
  simp only [Units.coe_map, ratioUnitOn_val]
  exact ratioOn_restrict s i j hi h
lemma ratioOn_cocycle (s : σ → (O X ⟶ M)) (i j l : σ) (U : X.Opens)
    (hi : U ≤ SectionOpens.isoOpen (s i)) (hj : U ≤ SectionOpens.isoOpen (s j)) :
    ratioOn s i l U hi = ratioOn s i j U hi * ratioOn s j l U hj := by
  have h := coefficient_change (sectionFrameOn (s j) U hj)
    (sectionFrameOn (s i) U hi) (restrictSection U.ι (s l))
  rw [← ratioUnitOn_val s i j U hi hj]
  exact h
lemma ratioUnitOn_cocycle (s : σ → (O X ⟶ M)) (i j l : σ) (U : X.Opens)
    (hi : U ≤ SectionOpens.isoOpen (s i)) (hj : U ≤ SectionOpens.isoOpen (s j))
    (hl : U ≤ SectionOpens.isoOpen (s l)) :
    ratioUnitOn s i l U hi hl = ratioUnitOn s i j U hi hj * ratioUnitOn s j l U hj hl := by
  apply Units.ext
  simp only [Units.val_mul, ratioUnitOn_val]
  exact ratioOn_cocycle s i j l U hi hj
lemma ratioUnitOn_symm (s : σ → (O X ⟶ M)) (i j : σ) (U : X.Opens)
    (hi : U ≤ SectionOpens.isoOpen (s i)) (hj : U ≤ SectionOpens.isoOpen (s j)) :
    ratioUnitOn s j i U hj hi = (ratioUnitOn s i j U hi hj)⁻¹ := by
  change frameChange _ _ = (frameChange _ _)⁻¹
  rfl
lemma ratioOn_basicOpen (s : σ → (O X ⟶ M)) (i j : σ) (U : X.Opens)
    (hi : U ≤ SectionOpens.isoOpen (s i)) :
    U.ι ⁻¹ᵁ SectionOpens.isoOpen (s j) = U.toScheme.basicOpen (ratioOn s i j U hi) :=
  preimage_isoOpen (s j) U.ι (sectionFrameOn (s i) U hi)
end
end MaximalSeshadri.Projective
end
end
section -- MOD 211: OAI.AlgebraicGeometry.Seshadri.Sheaves.PlaneProjectionModule
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.LaurentPlane MaximalSeshadri.Geometry MaximalSeshadri.Geometry.BaseSections
variable {K : Type} [Field K] {X : Scheme.{0}} {M : X.Modules}
public abbrev planeTriple (s : Fin 3 → (O X ⟶ M)) : X.Opens :=
  tripleOpen (SectionOpens.isoOpen (s 1)) (SectionOpens.isoOpen (s 2))
    (SectionOpens.isoOpen (s 0))
lemma planeTriple_le (s : Fin 3 → (O X ⟶ M)) (i : Fin 3) :
    planeTriple s ≤ SectionOpens.isoOpen (s i) := by
  fin_cases i
  · exact inf_le_left.trans inf_le_right
  · exact inf_le_left.trans inf_le_left
  · exact inf_le_right.trans inf_le_left
public def planeX (s : Fin 3 → (O X ⟶ M)) : Γ((planeTriple s).toScheme,⊤)ˣ :=
  ratioUnitOn s 0 1 (planeTriple s) (planeTriple_le s 0) (planeTriple_le s 1)
public def planeY (s : Fin 3 → (O X ⟶ M)) : Γ((planeTriple s).toScheme,⊤)ˣ :=
  ratioUnitOn s 0 2 (planeTriple s) (planeTriple_le s 0) (planeTriple_le s 2)
lemma finite_plane_chart (k : K →+* Γ(X,⊤))
    (s : Fin 3 → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (i : Fin 3) :
    (MvPolynomial.eval₂Hom ((SectionOpens.isoOpen (s i)).ι.appTop.hom.comp k)
      (fun j : ChartVariables i => ratioOn s i j (SectionOpens.isoOpen (s i)) le_rfl)).Finite := by
  have he : (fun j : ChartVariables i => ratioOn s i j (SectionOpens.isoOpen (s i)) le_rfl) =
      (fun j : ChartVariables i => coefficient (sectionFrame (s i))
      (restrictSection (SectionOpens.isoOpen (s i)).ι (s j))) := by
    funext j
    exact ratioOn_full s i j
  rw [he]
  exact (finite_sectionsMorphism_chart k s hs i).2
theorem finite_plane_laurent (k : K →+* Γ(X,⊤))
    (s : Fin 3 → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (L : LineBundle X) :
    let W := planeTriple s
    letI := laurentModule (W.ι.appTop.hom.comp k) (planeX s) (planeY s) (L.sheaf.restrict W.ι)
    Module.Finite (LaurentPlane.Ring K)
      (Sections (W.ι.appTop.hom.comp k) (L.sheaf.restrict W.ι) ⊤) := by
  let U := SectionOpens.isoOpen (s 0)
  let W := planeTriple s
  let kU := U.ι.appTop.hom.comp k
  let kW := W.ι.appTop.hom.comp k
  let a := ratioOn s 0 1 U le_rfl
  let b := ratioOn s 0 2 U le_rfl
  let f := X.homOfLE (planeTriple_le s 0)
  let p : MvPolynomial (ChartVariables (0 : Fin 3)) K →+* Γ(U.toScheme,⊤) :=
    MvPolynomial.eval₂Hom kU (fun j => ratioOn s 0 j U le_rfl)
  obtain ⟨hU,hp⟩ := finite_sectionsMorphism_chart k s hs (0 : Fin 3)
  have : IsAffine U.toScheme := hU
  have hp' : p.Finite := finite_plane_chart k s hs 0
  have ho : f.opensRange = U.toScheme.basicOpen (a*b) := by
    rw [Scheme.opensRange_homOfLE]
    change U.ι ⁻¹ᵁ ((SectionOpens.isoOpen (s 1) ⊓ U) ⊓
      (SectionOpens.isoOpen (s 2) ⊓ U)) = _
    simp only [Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, inf_top_eq]
    rw [ratioOn_basicOpen s 0 1 U le_rfl, ratioOn_basicOpen s 0 2 U le_rfl]
    exact (Scheme.basicOpen_mul _ _ _).symm
  have ha : f.appTop a = (planeX s : Γ(W.toScheme,⊤)) := by
    rw [planeX, ratioUnitOn_val]
    exact ratioOn_restrict s 0 1 le_rfl (planeTriple_le s 0)
  have hb : f.appTop b = (planeY s : Γ(W.toScheme,⊤)) := by
    rw [planeY, ratioUnitOn_val]
    exact ratioOn_restrict s 0 2 le_rfl (planeTriple_le s 0)
  let e : MvPolynomial (ChartVariables (0 : Fin 3)) K →+* LaurentPlane.Ring K :=
    MvPolynomial.eval₂Hom (algebraMap K _) (fun j => T (if j.val = 1 then (1,0) else (0,1)))
  apply laurent_finite_of_affine kU kW f (nestedBase k (planeTriple_le s 0))
    (L.restrict U.ι) (nestedRestriction L.sheaf (planeTriple_le s 0)) a b ho
    (planeX s) (planeY s) ha hb p hp' e
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, p, e, MvPolynomial.eval₂Hom_C, eval_algebraMap]
    exact RingHom.congr_fun (nestedBase k (planeTriple_le s 0)) r
  · intro j
    simp only [RingHom.comp_apply, p, e, MvPolynomial.eval₂Hom_X']
    have hj : j.val = 1 ∨ j.val = 2 := by
      have h := j.property
      have h' := j.val.isLt
      omega
    rcases hj with hj | hj
    · simp only [hj, ↓reduceIte, eval_T, zpow_one, zpow_zero, mul_one]
      exact ha
    · simp only [hj, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, eval_T,
        zpow_zero, zpow_one, one_mul]
      exact hb
end
end MaximalSeshadri.Projective
end
end
section -- MOD 212: OAI.AlgebraicGeometry.Seshadri.Cohomology.PlanePairs
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Geometry MaximalSeshadri.Geometry.BaseSections
variable {K : Type} [Field K] {X : Scheme.{0}} {M : X.Modules}
lemma pairRestriction_basic (s : Fin 3 → (O X ⟶ M)) (i j : Fin 3)
    (U W : X.Opens) (hi : U ≤ SectionOpens.isoOpen (s i)) (h : W ≤ U)
    (he : W = U ⊓ SectionOpens.isoOpen (s j)) :
    (X.homOfLE h).opensRange = U.toScheme.basicOpen (ratioOn s i j U hi) := by
  rw [Scheme.opensRange_homOfLE,he,Scheme.Hom.preimage_inf,
    Scheme.Opens.ι_preimage_self,top_inf_eq]
  exact ratioOn_basicOpen s i j U hi
lemma planeThird_unit (s : Fin 3 → (O X ⟶ M)) :
    ratioUnitOn s 2 1 (planeTriple s) (planeTriple_le s 2) (planeTriple_le s 1) =
      planeX s * (planeY s)⁻¹ := by
  have h := ratioUnitOn_cocycle s 0 2 1 (planeTriple s)
    (planeTriple_le s 0) (planeTriple_le s 2) (planeTriple_le s 1)
  change planeX s = planeY s * _ at h
  calc
    _ = (planeY s)⁻¹ * planeX s := by rw [h, ← mul_assoc, inv_mul_cancel, one_mul]
    _ = _ := mul_comm _ _
theorem finite_plane_cokernel [X.IsSeparated] (k : K →+* Γ(X,⊤))
    (s : Fin 3 → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (L : LineBundle X) :
    Module.Finite K (Sections k L.sheaf (planeTriple s) ⧸
      tripleBaseImage k L.sheaf (SectionOpens.isoOpen (s 1))
        (SectionOpens.isoOpen (s 2)) (SectionOpens.isoOpen (s 0))) := by
  let U := SectionOpens.isoOpen (s 1)
  let V := SectionOpens.isoOpen (s 2)
  let Z := SectionOpens.isoOpen (s 0)
  let A := U ⊓ Z
  let B := V ⊓ Z
  let C := U ⊓ V
  let W := planeTriple s
  have hU : IsAffineOpen U := (finite_sectionsMorphism_chart k s hs 1).1
  have hV : IsAffineOpen V := (finite_sectionsMorphism_chart k s hs 2).1
  have hZ : IsAffineOpen Z := (finite_sectionsMorphism_chart k s hs 0).1
  let : IsAffine A.toScheme := hU.inf hZ
  let : IsAffine B.toScheme := hV.inf hZ
  let : IsAffine C.toScheme := hU.inf hV
  have hA : W ≤ A := inf_le_left
  have hB : W ≤ B := inf_le_right
  have hC : W ≤ C := inf_le_inf inf_le_left inf_le_left
  let a := X.homOfLE hA
  let b := X.homOfLE hB
  let c := X.homOfLE hC
  let kA := A.ι.appTop.hom.comp k
  let kB := B.ι.appTop.hom.comp k
  let kC := C.ι.appTop.hom.comp k
  let kW := W.ι.appTop.hom.comp k
  let ea := nestedRestriction L.sheaf hA
  let eb := nestedRestriction L.sheaf hB
  let ec := nestedRestriction L.sheaf hC
  let F := chartMap kA kW a (nestedBase k hA) (L.restrict A.ι).sheaf ea
  let G := chartMap kB kW b (nestedBase k hB) (L.restrict B.ι).sheaf eb
  let H := chartMap kC kW c (nestedBase k hC) (L.restrict C.ι).sheaf ec
  let ax := ratioUnitOn s 0 1 A inf_le_right inf_le_left
  let ay := ratioOn s 0 2 A inf_le_right
  let bx := ratioOn s 0 1 B inf_le_right
  let by' := ratioUnitOn s 0 2 B inf_le_right inf_le_left
  let cx := ratioUnitOn s 2 1 C inf_le_right inf_le_left
  let cy := ratioOn s 2 0 C inf_le_right
  have ha : a.opensRange = A.toScheme.basicOpen ay := by
    apply pairRestriction_basic s 0 2 A W inf_le_right hA
    dsimp only [W,planeTriple,tripleOpen,A,U,V,Z]
    simp only [inf_assoc,inf_left_comm,inf_comm,inf_left_idem]
  have hb : b.opensRange = B.toScheme.basicOpen bx := by
    apply pairRestriction_basic s 0 1 B W inf_le_right hB
    dsimp only [W,planeTriple,tripleOpen,B,U,V,Z]
    simp only [inf_assoc,inf_left_comm,inf_comm,inf_left_idem]
  have hc : c.opensRange = C.toScheme.basicOpen cy := by
    apply pairRestriction_basic s 2 0 C W inf_le_right hC
    dsimp only [W,planeTriple,tripleOpen,C,U,V,Z]
    simp only [inf_assoc,inf_left_comm,inf_comm,inf_left_idem]
  have hax : Units.map a.appTop.hom ax = planeX s :=
    ratioUnitOn_restrict s 0 1 inf_le_right inf_le_left hA
  have hay : a.appTop ay = (planeY s : Γ(W.toScheme,⊤)) := by
    rw [planeY,ratioUnitOn_val]
    exact ratioOn_restrict s 0 2 inf_le_right hA
  have hbx : b.appTop bx = (planeX s : Γ(W.toScheme,⊤)) := by
    rw [planeX,ratioUnitOn_val]
    exact ratioOn_restrict s 0 1 inf_le_right hB
  have hby : Units.map b.appTop.hom by' = planeY s :=
    ratioUnitOn_restrict s 0 2 inf_le_right inf_le_left hB
  have hcx : Units.map c.appTop.hom cx = planeX s * (planeY s)⁻¹ := by
    rw [show Units.map c.appTop.hom cx = ratioUnitOn s 2 1 W
      (planeTriple_le s 2) (planeTriple_le s 1) from
      ratioUnitOn_restrict s 2 1 inf_le_right inf_le_left hC]
    exact planeThird_unit s
  have hcy : c.appTop cy = (↑((planeY s)⁻¹) : Γ(W.toScheme,⊤)) := by
    rw [show c.appTop cy = ratioOn s 2 0 W (planeTriple_le s 2) from
      ratioOn_restrict s 2 0 inf_le_right hC]
    rw [← ratioUnitOn_val s 2 0 W (planeTriple_le s 2) (planeTriple_le s 0),
      ratioUnitOn_symm]
    rfl
  let : Module.Finite K (Sections kW (L.sheaf.restrict W.ι) ⊤ ⧸
      ((F.range ⊔ G.range) ⊔ H.range)) :=
    three_chart_quotient_finite kA kB kC kW a b c (nestedBase k hA)
      (nestedBase k hB) (nestedBase k hC) (L.restrict A.ι) (L.restrict B.ι)
      (L.restrict C.ι) (L.sheaf.restrict W.ι) ea eb ec (planeX s) (planeY s)
      ax ay bx by' cx cy hax hay hbx hby hcx hcy ha hb hc (finite_plane_laurent k s hs L)
  let E := chartTop k L.sheaf W
  have he : ((F.range ⊔ G.range) ⊔ H.range).map E.toLinearMap =
      tripleBaseImage k L.sheaf U V Z := by
    rw [Submodule.map_sup,Submodule.map_sup]
    exact congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·)
      (chartMap_range_coherent k L.sheaf hA) (chartMap_range_coherent k L.sheaf hB))
      (chartMap_range_coherent k L.sheaf hC)
  let q := Submodule.Quotient.equiv ((F.range ⊔ G.range) ⊔ H.range)
    (tripleBaseImage k L.sheaf U V Z) E he
  exact Module.Finite.of_surjective q.toLinearMap q.surjective
end
end MaximalSeshadri.Projective
end
end
section -- MOD 213: OAI.AlgebraicGeometry.Seshadri.Cohomology.PlaneCechLinear
section
namespace MaximalSeshadri.PlaneCech
noncomputable section
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
public def cycles (A B C : Submodule K M) : Submodule K (A × B × C) :=
  LinearMap.ker
    ({ toFun := fun x => (x.1 : M) + (x.2.1 : M) + (x.2.2 : M)
       map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
       map_smul' := by intros; simp only [Prod.smul_fst, Prod.smul_snd,
        Submodule.coe_smul_of_tower, smul_add, RingHom.id_apply] } :
        (A × B × C) →ₗ[K] M)
public def edgeAB (A B C : Submodule K M) : ↥(A ⊓ B) →ₗ[K] cycles A B C where
  toFun x := ⟨(⟨x,x.property.1⟩,⟨-x,B.neg_mem x.property.2⟩,0), by
    change (x : M) + -(x : M) + 0 = 0; simp⟩
  map_add' := by intros; ext <;> simp; all_goals abel
  map_smul' := by intros; ext <;> simp
public def edgeAC (A B C : Submodule K M) : ↥(A ⊓ C) →ₗ[K] cycles A B C where
  toFun x := ⟨(⟨x,x.property.1⟩,0,⟨-x,C.neg_mem x.property.2⟩), by
    change (x : M) + 0 + -(x : M) = 0; simp⟩
  map_add' := by intros; ext <;> simp; all_goals abel
  map_smul' := by intros; ext <;> simp
public def edgeBC (A B C : Submodule K M) : ↥(B ⊓ C) →ₗ[K] cycles A B C where
  toFun x := ⟨(0,⟨x,x.property.1⟩,⟨-x,C.neg_mem x.property.2⟩), by
    change 0 + (x : M) + -(x : M) = 0; simp⟩
  map_add' := by intros; ext <;> simp; all_goals abel
  map_smul' := by intros; ext <;> simp
public def boundaries (A B C : Submodule K M)
    (N₀ : Submodule K ↥(A ⊓ B)) (N₁ : Submodule K ↥(A ⊓ C))
    (N₂ : Submodule K ↥(B ⊓ C)) : Submodule K (cycles A B C) :=
  N₀.map (edgeAB A B C) ⊔ N₁.map (edgeAC A B C) ⊔ N₂.map (edgeBC A B C)
public def fullBoundaries (A B C : Submodule K M) : Submodule K (cycles A B C) :=
  (edgeAB A B C).range ⊔ (edgeAC A B C).range ⊔ (edgeBC A B C).range
theorem fullBoundaries_eq_top (A B C : Submodule K M)
    (h : A ⊓ (B ⊔ C) ≤ (A ⊓ B) ⊔ (A ⊓ C)) :
    fullBoundaries A B C = ⊤ := by
  apply top_unique
  rintro ⟨⟨a,b,c⟩,hx⟩ _
  have he : (a : M) + (b : M) + (c : M) = 0 := by exact hx
  have ha : (a : M) ∈ A ⊓ (B ⊔ C) := by
    refine ⟨a.property,?_⟩
    have haa : (a : M) = -(b : M) + -(c : M) := by
      calc
        _ = (a : M) + b + c - b - c := by abel
        _ = _ := by rw [he]; abel
    rw [haa]
    exact Submodule.add_mem_sup (B.neg_mem b.property) (C.neg_mem c.property)
  obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp (h ha)
  have hb : (b : M) + u ∈ B ⊓ C := by
    refine ⟨B.add_mem b.property hu.2,?_⟩
    have heq : (b : M) + u = -((c : M) + v) := by
      apply eq_neg_iff_add_eq_zero.mpr
      calc
        _ = (a : M) + b + c := by rw [← huv]; abel
        _ = 0 := he
    rw [heq]
    exact C.neg_mem (C.add_mem c.property hv.2)
  have heq : (⟨⟨a,b,c⟩,hx⟩ : cycles A B C) =
      edgeAB A B C ⟨u,hu⟩ + edgeAC A B C ⟨v,hv⟩ +
        edgeBC A B C ⟨(b : M)+u,hb⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change (a : M) = u + v + 0
      simpa using huv.symm
    apply Prod.ext
    · apply Subtype.ext; change (b : M) = -u + 0 + ((b : M)+u); abel
    · apply Subtype.ext
      change (c : M) = 0 + -v + -((b : M)+u)
      calc
        _ = -(v + (b : M) + u) := by
          apply eq_neg_iff_add_eq_zero.mpr
          calc
            _ = (a : M) + b + c := by rw [← huv]; abel
            _ = 0 := he
        _ = _ := by abel
  rw [heq]
  exact (fullBoundaries A B C).add_mem
    ((fullBoundaries A B C).add_mem
      ((show (edgeAB A B C).range ≤ fullBoundaries A B C from
        le_sup_of_le_left le_sup_left) ⟨_,rfl⟩)
      ((show (edgeAC A B C).range ≤ fullBoundaries A B C from
        le_sup_of_le_left le_sup_right) ⟨_,rfl⟩))
    ((show (edgeBC A B C).range ≤ fullBoundaries A B C from le_sup_right) ⟨_,rfl⟩)
end
end MaximalSeshadri.PlaneCech
end
end
section -- MOD 214: OAI.AlgebraicGeometry.Seshadri.Cohomology.PlaneFreeCech
section
namespace MaximalSeshadri.PlaneCech
noncomputable section
variable {K : Type*} [Field K]
lemma supported_distrib {ι V : Type*} [AddCommGroup V] [Module K V]
    (S T U : Set ι) :
    Finsupp.supported V K S ⊓ (Finsupp.supported V K T ⊔ Finsupp.supported V K U) =
      (Finsupp.supported V K S ⊓ Finsupp.supported V K T) ⊔
        (Finsupp.supported V K S ⊓ Finsupp.supported V K U) := by
  rw [← Finsupp.supported_union, ← Finsupp.supported_inter,
    Set.inter_union_distrib_left, Finsupp.supported_union,
    Finsupp.supported_inter, Finsupp.supported_inter]
lemma pi_inf_sup_distrib {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (A B C : ∀ i, Submodule K (V i))
    (h : ∀ i, A i ⊓ (B i ⊔ C i) ≤ (A i ⊓ B i) ⊔ (A i ⊓ C i)) :
    Submodule.pi Set.univ A ⊓ (Submodule.pi Set.univ B ⊔ Submodule.pi Set.univ C) ≤
      (Submodule.pi Set.univ A ⊓ Submodule.pi Set.univ B) ⊔
        (Submodule.pi Set.univ A ⊓ Submodule.pi Set.univ C) := by
  classical
  rintro m ⟨hm,hBC⟩
  obtain ⟨b,hb,c,hc,hbc⟩ := Submodule.mem_sup.mp hBC
  have hm' (i : ι) : m i ∈ (A i ⊓ B i) ⊔ (A i ⊓ C i) := by
    apply h i
    refine ⟨hm i (Set.mem_univ i),?_⟩
    rw [← hbc]
    exact Submodule.add_mem_sup (hb i (Set.mem_univ i)) (hc i (Set.mem_univ i))
  choose x hx y hy hxy using fun i => Submodule.mem_sup.mp (hm' i)
  apply Submodule.mem_sup.mpr
  refine ⟨x,⟨?_,?_⟩,y,⟨?_,?_⟩,?_⟩
  · exact fun i _ => (hx i).1
  · exact fun i _ => (hx i).2
  · exact fun i _ => (hy i).1
  · exact fun i _ => (hy i).2
  · exact funext hxy
public def laurentSupported (S : Set (ℤ × ℤ)) : Submodule K (LaurentPlane.Ring K) :=
  (Finsupp.supported K K S).comap (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
lemma laurentSupported_distrib (S T U : Set (ℤ × ℤ)) :
    laurentSupported (K := K) S ⊓ (laurentSupported T ⊔ laurentSupported U) =
      (laurentSupported S ⊓ laurentSupported T) ⊔
        (laurentSupported S ⊓ laurentSupported U) := by
  let e : LaurentPlane.Ring K ≃ₗ[K] (ℤ × ℤ →₀ K) := AddMonoidAlgebra.coeffLinearEquiv K
  have hsup (P Q : Submodule K (ℤ × ℤ →₀ K)) :
      (P ⊔ Q).comap e.toLinearMap = P.comap e.toLinearMap ⊔ Q.comap e.toLinearMap := by
    simp only [Submodule.comap_equiv_eq_map_symm, Submodule.map_sup]
  change (Finsupp.supported K K S).comap e.toLinearMap ⊓
      ((Finsupp.supported K K T).comap e.toLinearMap ⊔
        (Finsupp.supported K K U).comap e.toLinearMap) = _
  rw [← hsup, ← Submodule.comap_inf, supported_distrib, hsup,
    Submodule.comap_inf, Submodule.comap_inf]
  rfl
public def coneA : Set (ℤ × ℤ) := {z | 0 ≤ z.2}
public def coneB : Set (ℤ × ℤ) := {z | 0 ≤ z.1}
public def coneC (d : ℤ) : Set (ℤ × ℤ) := {z | z.1 + z.2 ≤ d}
public def freeA (ι : Type*) : Submodule K (ι → LaurentPlane.Ring K) :=
  Submodule.pi Set.univ (fun _ => laurentSupported coneA)
public def freeB (ι : Type*) : Submodule K (ι → LaurentPlane.Ring K) :=
  Submodule.pi Set.univ (fun _ => laurentSupported coneB)
public def freeC (ι : Type*) (d : ℤ) : Submodule K (ι → LaurentPlane.Ring K) :=
  Submodule.pi Set.univ (fun _ => laurentSupported (coneC d))
theorem free_H1_zero (ι : Type*) (d : ℤ) :
    fullBoundaries (freeA (K := K) ι) (freeB ι) (freeC ι d) = ⊤ := by
  apply fullBoundaries_eq_top
  apply pi_inf_sup_distrib
  intro i
  exact le_of_eq (laurentSupported_distrib coneA coneB (coneC d))
lemma triangle_finite (d : ℤ) : (coneA ∩ coneB ∩ coneC d).Finite := by
  apply (Set.finite_Icc (0,0) (d,d)).subset
  rintro ⟨a,b⟩ ⟨⟨ha,hb⟩,hc⟩
  change 0 ≤ b at ha
  change 0 ≤ a at hb
  change a+b ≤ d at hc
  exact ⟨⟨hb,ha⟩,⟨by omega,by omega⟩⟩
theorem free_H0_finite (ι : Type*) [Finite ι] (d : ℤ) :
    Module.Finite K ↥((freeA (K := K) ι ⊓ freeB ι) ⊓ freeC ι d) := by
  let := Fintype.ofFinite ι
  let Q := Finsupp.supported K K (coneA ∩ coneB ∩ coneC d)
  let : Finite ↥(coneA ∩ coneB ∩ coneC d) := (triangle_finite d).to_subtype
  let : Module.Finite K Q := Module.Finite.equiv
    (Finsupp.supportedEquivFinsupp (M := K) (R := K) (coneA ∩ coneB ∩ coneC d)).symm
  let F : ↥((freeA (K := K) ι ⊓ freeB ι) ⊓ freeC ι d) →ₗ[K] (ι → Q) :=
    { toFun := fun m i => ⟨(m.1 i).coeff, by
        change _ ∈ Finsupp.supported K K (coneA ∩ coneB ∩ coneC d)
        rw [Finsupp.supported_inter,Finsupp.supported_inter]
        exact ⟨⟨m.2.1.1 i (Set.mem_univ i),m.2.1.2 i (Set.mem_univ i)⟩,
          m.2.2 i (Set.mem_univ i)⟩⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let : Module.Finite K (ι → Q) := inferInstance
  let : IsNoetherian K (ι → Q) := isNoetherian_of_isNoetherianRing_of_finite K (ι → Q)
  apply Module.Finite.of_injective F
  intro m n h
  apply Subtype.ext
  exact funext fun i => (AddMonoidAlgebra.coeffLinearEquiv K).injective
    (congrArg Subtype.val (congrFun h i))
end
end MaximalSeshadri.PlaneCech
end
end
section -- MOD 215: OAI.AlgebraicGeometry.Seshadri.Cohomology.ToricPresentation
section
namespace MaximalSeshadri.PlaneCech
noncomputable section
open LaurentPlane
variable {K M : Type*} [Field K] [AddCommGroup M]
  [Module K M] [Module (LaurentPlane.Ring K) M]
public def weight : Fin 3 → ℤ × ℤ := ![(0,0),(1,0),(0,1)]
public def vertexCone : Fin 3 → Set (ℤ × ℤ) :=
  ![coneA ∩ coneB,coneA ∩ coneC 0,coneB ∩ coneC 0]
lemma direction_mem (i j : Fin 3) (n : ℕ) : n • (weight j - weight i) ∈ vertexCone i := by
  fin_cases i <;> fin_cases j <;> simp [weight,vertexCone,coneA,coneB,coneC]
lemma vertexCone_add (i : Fin 3) {z w : ℤ × ℤ}
    (hz : z ∈ vertexCone i) (hw : w ∈ vertexCone i) : z+w ∈ vertexCone i := by
  fin_cases i <;> simp [vertexCone,coneA,coneB,coneC] at * <;> omega
lemma clearing_monotone (V : Fin 3 → Submodule K M)
    (stable : ∀ i z, z ∈ vertexCone i → ∀ x ∈ V i, T (K := K) z • x ∈ V i)
    (i j : Fin 3) (x : M) {n d : ℕ} (hd : d ≤ n)
    (hx : T (K := K) (d • (weight j-weight i)) • x ∈ V i) :
    T (K := K) (n • (weight j-weight i)) • x ∈ V i := by
  have he : n • (weight j-weight i) = (n-d) • (weight j-weight i) + d • (weight j-weight i) := by
    rw [← add_nsmul,Nat.sub_add_cancel hd]
  rw [he,T_add,mul_smul]
  exact stable i _ (direction_mem i j (n-d)) _ hx
theorem exists_standard_generators (V : Fin 3 → Submodule K M)
    (stable : ∀ i z, z ∈ vertexCone i → ∀ x ∈ V i, T (K := K) z • x ∈ V i)
    {ι : Fin 3 → Type*} [∀ i, Fintype (ι i)] (g : ∀ i, ι i → M)
    (hg : ∀ i a, g i a ∈ V i)
    (clear : ∀ i j (x : M), x ∈ V j →
      ∃ d : ℕ, T (K := K) (d • (weight j-weight i)) • x ∈ V i) :
    ∃ n : ℕ, ∀ (j : Fin 3) (a : ι j) (i : Fin 3),
      T (K := K) (-(n • weight i)) • (T (K := K) (n • weight j) • g j a) ∈ V i := by
  classical
  choose d hd using fun (i j : Fin 3) (a : ι j) => clear i j (g j a) (hg j a)
  let n := Finset.univ.sup (fun p : (Fin 3) × (Σ j, ι j) => d p.1 p.2.1 p.2.2)
  refine ⟨n,?_⟩
  intro j a i
  have hle : d i j a ≤ n := Finset.le_sup (f := fun p : (Fin 3) × (Σ j, ι j) => d p.1 p.2.1 p.2.2)
    (Finset.mem_univ (i,⟨j,a⟩))
  have he : -(n • weight i) + n • weight j = n • (weight j-weight i) := by
    rw [nsmul_sub]; abel
  rw [← mul_smul,← T_add,he]
  exact clearing_monotone V stable i j (g j a) hle (hd i j a)
public def StandardGenerator (V : Fin 3 → Submodule K M) (n : ℕ) (e : M) : Prop :=
  ∀ i, T (K := K) (-(n • weight i)) • e ∈ V i
lemma standard_at_zero (V : Fin 3 → Submodule K M) (n : ℕ) (e : M)
    (he : StandardGenerator V n e) : e ∈ V 0 := by
  simpa [weight, show T (K := K) (0,0) = 1 from T_zero] using he 0
lemma standard_at_one (V : Fin 3 → Submodule K M) (n : ℕ) (e : M)
    (he : StandardGenerator V n e) : T (K := K) (-(n : ℤ),0) • e ∈ V 1 := by
  simpa [weight] using he 1
lemma standard_at_two (V : Fin 3 → Submodule K M) (n : ℕ) (e : M)
    (he : StandardGenerator V n e) : T (K := K) (0,-(n : ℤ)) • e ∈ V 2 := by
  simpa [weight] using he 2
lemma standard_vertex_zero (V : Fin 3 → Submodule K M)
    (stable : ∀ i z, z ∈ vertexCone i → ∀ x ∈ V i, T (K := K) z • x ∈ V i)
    (n : ℕ) (e : M) (he : StandardGenerator V n e) (z : ℤ × ℤ)
    (hz : z ∈ coneA ∩ coneB) : T (K := K) z • e ∈ V 0 :=
  stable 0 z hz e (standard_at_zero V n e he)
lemma standard_vertex_one (V : Fin 3 → Submodule K M)
    (stable : ∀ i z, z ∈ vertexCone i → ∀ x ∈ V i, T (K := K) z • x ∈ V i)
    (n : ℕ) (e : M) (he : StandardGenerator V n e) (z : ℤ × ℤ)
    (hz : z ∈ coneA ∩ coneC (-(n : ℤ))) : T (K := K) z • e ∈ V 1 := by
  have h : z + ((n : ℤ),0) ∈ vertexCone 1 := by
    simp [vertexCone,coneA,coneB,coneC] at hz ⊢
    omega
  have heq : z + ((n : ℤ),0) + (-(n : ℤ),0) = z := by ext <;> simp
  have hm := stable 1 _ h _ (standard_at_one V n e he)
  rw [← mul_smul,← T_add,heq] at hm
  exact hm
lemma standard_vertex_two (V : Fin 3 → Submodule K M)
    (stable : ∀ i z, z ∈ vertexCone i → ∀ x ∈ V i, T (K := K) z • x ∈ V i)
    (n : ℕ) (e : M) (he : StandardGenerator V n e) (z : ℤ × ℤ)
    (hz : z ∈ coneB ∩ coneC (-(n : ℤ))) : T (K := K) z • e ∈ V 2 := by
  have h : z + (0,(n : ℤ)) ∈ vertexCone 2 := by
    simp [vertexCone,coneA,coneB,coneC] at hz ⊢
    omega
  have heq : z + (0,(n : ℤ)) + (0,-(n : ℤ)) = z := by ext <;> simp
  have hm := stable 2 _ h _ (standard_at_two V n e he)
  rw [← mul_smul,← T_add,heq] at hm
  exact hm
end
end MaximalSeshadri.PlaneCech
end
end
section -- MOD 216: OAI.AlgebraicGeometry.Seshadri.Cohomology.ToricCoordinates
section
namespace MaximalSeshadri.LaurentPlane
variable {K : Type*} [CommRing K]
lemma T_nsmul (n : ℕ) (z : ℤ × ℤ) : T (K := K) (n • z) = (T z)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,T_add,ih,pow_succ]
end MaximalSeshadri.LaurentPlane
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Geometry MaximalSeshadri.Geometry.BaseSections MaximalSeshadri.Frames
open MaximalSeshadri.LaurentPlane MaximalSeshadri.PlaneCech
variable {K : Type} [Field K] {X : Scheme.{0}} {M : X.Modules}
lemma ratioUnitOn_self (s : Fin 3 → (O X ⟶ M)) (i : Fin 3) (U : X.Opens)
    (hi : U ≤ SectionOpens.isoOpen (s i)) : ratioUnitOn s i i U hi hi = 1 := by
  have h := ratioUnitOn_cocycle s i i i U hi hi hi
  exact mul_left_cancel (show ratioUnitOn s i i U hi hi * ratioUnitOn s i i U hi hi =
    ratioUnitOn s i i U hi hi * 1 by rw [← h,mul_one])
lemma plane_weight_unit (s : Fin 3 → (O X ⟶ M)) (i : Fin 3) :
    ratioUnitOn s 0 i (planeTriple s) (planeTriple_le s 0) (planeTriple_le s i) =
      (planeX s) ^ (weight i).1 * (planeY s) ^ (weight i).2 := by
  fin_cases i
  · simpa [weight] using ratioUnitOn_self s 0 (planeTriple s) (planeTriple_le s 0)
  · simp [weight,planeX]
  · simp [weight,planeY]
lemma plane_ratio_weight (k : K →+* Γ(X,⊤)) (s : Fin 3 → (O X ⟶ M)) (i j : Fin 3) :
    ratioOn s i j (planeTriple s) (planeTriple_le s i) =
      LaurentPlane.eval ((planeTriple s).ι.appTop.hom.comp k) (planeX s) (planeY s)
        (T (weight j - weight i)) := by
  rw [← ratioUnitOn_val s i j _ (planeTriple_le s i) (planeTriple_le s j),eval_T]
  congr 1
  have h := ratioUnitOn_cocycle s 0 i j (planeTriple s) (planeTriple_le s 0)
    (planeTriple_le s i) (planeTriple_le s j)
  have he : ratioUnitOn s i j (planeTriple s) (planeTriple_le s i) (planeTriple_le s j) =
      (ratioUnitOn s 0 i (planeTriple s) (planeTriple_le s 0) (planeTriple_le s i))⁻¹ *
        ratioUnitOn s 0 j (planeTriple s) (planeTriple_le s 0) (planeTriple_le s j) := by
    rw [h]; simp
  rw [he,plane_weight_unit,plane_weight_unit]
  simp only [Prod.fst_sub,Prod.snd_sub,zpow_sub,mul_inv_rev]
  ac_rfl
lemma plane_ratio_weight_restrict (k : K →+* Γ(X,⊤)) (s : Fin 3 → (O X ⟶ M))
    (i j : Fin 3) (U : X.Opens) (hi : U ≤ SectionOpens.isoOpen (s i)) (hW : planeTriple s ≤ U) :
    (X.homOfLE hW).appTop (ratioOn s i j U hi) =
      LaurentPlane.eval ((planeTriple s).ι.appTop.hom.comp k) (planeX s) (planeY s)
        (T (weight j-weight i)) := by
  rw [ratioOn_restrict]
  exact plane_ratio_weight k s i j
lemma plane_vertex_lift (k : K →+* Γ(X,⊤)) (s : Fin 3 → (O X ⟶ M)) (i : Fin 3)
    (z : ℤ × ℤ) (hz : z ∈ vertexCone i) :
    ∃ a : Γ((SectionOpens.isoOpen (s i)).toScheme,⊤),
      (X.homOfLE (planeTriple_le s i)).appTop a =
      LaurentPlane.eval ((planeTriple s).ι.appTop.hom.comp k) (planeX s) (planeY s) (T z) := by
  let E := LaurentPlane.eval ((planeTriple s).ι.appTop.hom.comp k) (planeX s) (planeY s)
  have lift (j l : Fin 3) (n m : ℕ) (he : n • (weight j-weight i) + m • (weight l-weight i) = z) :
      ∃ a : Γ((SectionOpens.isoOpen (s i)).toScheme,⊤),
        (X.homOfLE (planeTriple_le s i)).appTop a = E (T z) := by
    refine ⟨ratioOn s i j _ le_rfl ^ n * ratioOn s i l _ le_rfl ^ m,?_⟩
    rw [map_mul,map_pow,map_pow,plane_ratio_weight_restrict k s i j _ le_rfl _,
      plane_ratio_weight_restrict k s i l _ le_rfl _,← map_pow,← map_pow,
      ← T_nsmul,← T_nsmul,← map_mul,← T_add,he]
  fin_cases i
  · apply lift 1 2 z.1.toNat z.2.toNat
    have ha : 0 ≤ z.1 := hz.2
    have hb : 0 ≤ z.2 := hz.1
    ext <;> simp [weight,Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb]
  · apply lift 0 2 (-(z.1+z.2)).toNat z.2.toNat
    have ha : 0 ≤ -(z.1+z.2) := by have := hz.2; change z.1+z.2 ≤ 0 at this; omega
    have hb : 0 ≤ z.2 := hz.1
    ext <;> simp [weight,Int.toNat_of_nonneg hb]
    omega
  · apply lift 0 1 (-(z.1+z.2)).toNat z.1.toNat
    have ha : 0 ≤ -(z.1+z.2) := by have := hz.2; change z.1+z.2 ≤ 0 at this; omega
    have hb : 0 ≤ z.1 := hz.1
    ext <;> simp [weight,Int.toNat_of_nonneg hb]
    omega
end
end MaximalSeshadri.Projective
end
end
section -- MOD 217: OAI.AlgebraicGeometry.Seshadri.Cohomology.ToricSpan
section
namespace MaximalSeshadri.PlaneCech
noncomputable section
open LaurentPlane
variable {K M : Type*} [Field K] [AddCommGroup M]
  [Module K M] [Module (LaurentPlane.Ring K) M] [IsScalarTower K (LaurentPlane.Ring K) M]
public def monomialSpan {ι : Type*} (S : Set (ℤ × ℤ)) (g : ι → M) : Submodule K M :=
  Submodule.span K {v | ∃ i z, z ∈ S ∧ v = T (K := K) z • g i}
lemma shift_span_mem {ι : Type*} (S U : Set (ℤ × ℤ)) (g : ι → M)
    (z : ℤ × ℤ) (hz : ∀ w ∈ S, z+w ∈ U) (x : M) (hx : x ∈ monomialSpan (K := K) S g) :
    T (K := K) z • x ∈ monomialSpan (K := K) U g := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,w,hw,rfl⟩ := hx
    rw [← mul_smul,← T_add]
    exact Submodule.subset_span ⟨i,z+w,hz w hw,rfl⟩
  | zero => simp
  | add x y hx hy ih ih' => simpa only [smul_add] using (monomialSpan (K := K) U g).add_mem ih ih'
  | smul a x hx ih =>
    rw [smul_comm]
    exact (monomialSpan (K := K) U g).smul_mem a ih
omit [IsScalarTower K (LaurentPlane.Ring K) M] in
lemma monomialSpan_le {ι : Type*} (S : Set (ℤ × ℤ)) (g : ι → M)
    (V : Submodule K M) (hg : ∀ i, g i ∈ V)
    (h : ∀ z ∈ S, ∀ x ∈ V, T (K := K) z • x ∈ V) : monomialSpan (K := K) S g ≤ V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,z,hz,rfl⟩
  exact h z hz _ (hg i)
omit [IsScalarTower K (LaurentPlane.Ring K) M] in
lemma generator_mem_span {ι : Type*} (S : Set (ℤ × ℤ)) (hS : (0 : ℤ × ℤ) ∈ S)
    (g : ι → M) (i : ι) : g i ∈ monomialSpan (K := K) S g := by
  exact Submodule.subset_span ⟨i,0,hS,by simp⟩
theorem finite_monomial_generators {σ N : Type*} [AddCommGroup N] [Module K N]
    [Module (MvPolynomial σ K) N] [IsScalarTower K (MvPolynomial σ K) N]
    [Module.Finite (MvPolynomial σ K) N]
    (i : Fin 3) (v : σ → Fin 3) (F : N →ₗ[K] M)
    (stable : ∀ z ∈ vertexCone i, ∀ x ∈ F.range, T (K := K) z • x ∈ F.range)
    (hvars : ∀ j n, F ((MvPolynomial.X j : MvPolynomial σ K) • n) = T (K := K) (weight (v j)-weight i) • F n) :
    ∃ d : ℕ, ∃ g : Fin d → M, (∀ a, g a ∈ F.range) ∧
      F.range = monomialSpan (K := K) (vertexCone i) g := by
  obtain ⟨d,g,hg⟩ := Module.Finite.exists_fin (R := MvPolynomial σ K) (M := N)
  let W := monomialSpan (K := K) (vertexCone i) (fun a => F (g a))
  have hzero : (0 : ℤ × ℤ) ∈ vertexCone i := by simpa using direction_mem i i 0
  have hstable : ∀ j x, x ∈ W → T (K := K) (weight (v j)-weight i) • x ∈ W := by
    intro j x hx
    apply shift_span_mem _ _ _ _ _ x hx
    intro w hw
    exact vertexCone_add i (by simpa using direction_mem i (v j) 1) hw
  have hpoly (p : MvPolynomial σ K) (n : N) (hn : F n ∈ W) : F (p • n) ∈ W := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq,IsScalarTower.algebraMap_smul,map_smul]
      exact W.smul_mem a hn
    | add p q hp hq => simpa only [add_smul,map_add] using W.add_mem hp hq
    | mul_X p j hp =>
      rw [mul_comm,mul_smul,hvars]
      exact hstable j _ hp
  refine ⟨d,fun a => F (g a),fun a => ⟨g a,rfl⟩,le_antisymm ?_ ?_⟩
  · rintro _ ⟨n,rfl⟩
    have hn : n ∈ Submodule.span (MvPolynomial σ K) (Set.range g) := hg ▸ Submodule.mem_top
    induction hn using Submodule.span_induction with
    | mem n hn =>
      obtain ⟨a,rfl⟩ := hn
      exact generator_mem_span _ hzero _ a
    | zero => simp
    | add n m hn hm ih ih' => simpa only [map_add] using W.add_mem ih ih'
    | smul p n hn ih => exact hpoly p n ih
  · exact monomialSpan_le _ _ F.range (fun a => ⟨g a,rfl⟩) stable
theorem localized_span {ι : Type*} (S U : Set (ℤ × ℤ)) (g : ι → M)
    (A : Submodule K M) (hg : ∀ a, g a ∈ A)
    (stable : ∀ z ∈ U, ∀ x ∈ A, T (K := K) z • x ∈ A)
    (clear : ∀ x ∈ A, ∃ z : ℤ × ℤ,
      T (K := K) z • x ∈ monomialSpan (K := K) S g ∧ ∀ w ∈ S, -z+w ∈ U) :
    A = monomialSpan (K := K) U g := by
  apply le_antisymm
  · intro x hx
    obtain ⟨z,hz,hshift⟩ := clear x hx
    have hm := shift_span_mem S U g (-z) hshift _ hz
    rw [← mul_smul,← T_add,neg_add_cancel,T_zero,one_smul] at hm
    exact hm
  · exact monomialSpan_le U g A hg stable
end
end MaximalSeshadri.PlaneCech
end
end
section -- MOD 218: OAI.AlgebraicGeometry.Seshadri.Geometry.NestedChart
section
namespace MaximalSeshadri.Geometry.BaseSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {K : Type} [Field K] {X : Scheme.{0}}
public abbrev chartRes (k : K →+* Γ(X,⊤)) (M : X.Modules) {U W : X.Opens} (h : W ≤ U) :=
  chartMap (U.ι.appTop.hom.comp k) (W.ι.appTop.hom.comp k) (X.homOfLE h)
    (nestedBase k h) (M.restrict U.ι) (nestedRestriction M h)
lemma chartRes_comp (k : K →+* Γ(X,⊤)) (M : X.Modules) {U V W : X.Opens}
    (h : W ≤ V) (g : V ≤ U)
    (m : Sections (U.ι.appTop.hom.comp k) (M.restrict U.ι) ⊤) :
    chartRes k M h (chartRes k M g m) = chartRes k M (h.trans g) m := by
  apply (chartTop k M W).injective
  rw [chartTop_nested,chartTop_nested,chartTop_nested,res_comp]
lemma chartRes_injective [IsIntegral X] (k : K →+* Γ(X,⊤))
    (L : LineBundle X) {U W : X.Opens} (h : W ≤ U) [Nonempty W] :
    Function.Injective (chartRes k L.sheaf h) := by
  intro x y hxy
  apply (chartTop k L.sheaf U).injective
  apply L.restriction_injective (homOfLE h)
  change res k L.sheaf h (chartTop k L.sheaf U x) = res k L.sheaf h (chartTop k L.sheaf U y)
  rw [← chartTop_nested,← chartTop_nested,hxy]
lemma chartRes_range_le (k : K →+* Γ(X,⊤)) (M : X.Modules) {U V W : X.Opens}
    (h : W ≤ V) (g : V ≤ U) :
    (chartRes k M (h.trans g)).range ≤ (chartRes k M h).range := by
  rintro _ ⟨m,rfl⟩
  exact ⟨chartRes k M g m,chartRes_comp k M h g m⟩
theorem chartRes_cross_clearing (k : K →+* Γ(X,⊤)) (M : X.Modules) [M.IsQuasicoherent]
    (U V W : X.Opens) [IsAffine U.toScheme] (hU : W ≤ U) (hV : W ≤ V)
    (a : Γ(U.toScheme,⊤))
    (ha : (X.homOfLE (show U ⊓ V ≤ U from inf_le_left)).opensRange = U.toScheme.basicOpen a)
    (m : Sections (W.ι.appTop.hom.comp k) (M.restrict W.ι) ⊤)
    (hm : m ∈ (chartRes k M hV).range) :
    ∃ n : ℕ, (X.homOfLE hU).appTop a ^ n • m ∈ (chartRes k M hU).range := by
  obtain ⟨v,rfl⟩ := hm
  let P := U ⊓ V
  have hP : W ≤ P := le_inf hU hV
  let f := X.homOfLE (show P ≤ U from inf_le_left)
  let g := X.homOfLE (show P ≤ V from inf_le_right)
  let w := chartRes k M (show P ≤ V from inf_le_right) v
  obtain ⟨n,u,hu⟩ := chartMap_clearing (U.ι.appTop.hom.comp k) (P.ι.appTop.hom.comp k)
    f (nestedBase k inf_le_left) (M.restrict U.ι) (nestedRestriction M inf_le_left) a ha w
  refine ⟨n,u,?_⟩
  have he := congrArg (chartRes k M hP) hu
  rw [chartRes_comp,chartMap_smul,map_pow,chartRes_comp] at he
  have har : (X.homOfLE hP).appTop (f.appTop a) = (X.homOfLE hU).appTop a := by
    rw [← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop]
    rw [show X.homOfLE hP ≫ f = X.homOfLE hU from Scheme.homOfLE_homOfLE X hP inf_le_left]
  simpa only [har] using he
end
end MaximalSeshadri.Geometry.BaseSections
end
end
section -- MOD 219: OAI.AlgebraicGeometry.Seshadri.Cohomology.PlaneVertex
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Geometry MaximalSeshadri.Geometry.BaseSections MaximalSeshadri.Frames
open MaximalSeshadri.LaurentPlane MaximalSeshadri.PlaneCech
variable {K : Type} [Field K] {X : Scheme.{0}} {M : X.Modules}
public abbrev planeVertex (k : K →+* Γ(X,⊤)) (s : Fin 3 → (O X ⟶ M)) (L : LineBundle X) (i : Fin 3) :=
  (chartRes k L.sheaf (planeTriple_le s i)).range
lemma planeVertex_stable (k : K →+* Γ(X,⊤)) (s : Fin 3 → (O X ⟶ M)) (L : LineBundle X) :
    letI := laurentModule ((planeTriple s).ι.appTop.hom.comp k) (planeX s) (planeY s)
      (L.sheaf.restrict (planeTriple s).ι)
    ∀ i z, z ∈ vertexCone i → ∀ x ∈ planeVertex k s L i, T (K := K) z • x ∈ planeVertex k s L i := by
  let := laurentModule ((planeTriple s).ι.appTop.hom.comp k) (planeX s) (planeY s)
    (L.sheaf.restrict (planeTriple s).ι)
  intro i z hz
  apply chartMap_monomial_mem _ _ _ _ _ _ (planeX s) (planeY s) z
  exact plane_vertex_lift k s i z hz
lemma planeVertex_cross_clearing (k : K →+* Γ(X,⊤))
    (s : Fin 3 → (O X ⟶ M)) (haff : ∀ i, IsAffineOpen (SectionOpens.isoOpen (s i)))
    (L : LineBundle X) :
    letI := laurentModule ((planeTriple s).ι.appTop.hom.comp k) (planeX s) (planeY s)
      (L.sheaf.restrict (planeTriple s).ι)
    ∀ i j x, x ∈ planeVertex k s L j →
      ∃ d : ℕ, T (K := K) (d • (weight j-weight i)) • x ∈ planeVertex k s L i := by
  let := laurentModule ((planeTriple s).ι.appTop.hom.comp k) (planeX s) (planeY s)
    (L.sheaf.restrict (planeTriple s).ι)
  intro i j x hx
  let U := SectionOpens.isoOpen (s i)
  let V := SectionOpens.isoOpen (s j)
  let : IsAffine U.toScheme := haff i
  have hbasic : (X.homOfLE (show U ⊓ V ≤ U from inf_le_left)).opensRange =
      U.toScheme.basicOpen (ratioOn s i j U le_rfl) :=
    pairRestriction_basic s i j U (U ⊓ V) le_rfl inf_le_left rfl
  obtain ⟨d,hd⟩ := chartRes_cross_clearing k L.sheaf U V (planeTriple s)
    (planeTriple_le s i) (planeTriple_le s j) (ratioOn s i j U le_rfl) hbasic x hx
  refine ⟨d,?_⟩
  rw [plane_ratio_weight_restrict k s i j U le_rfl (planeTriple_le s i),← map_pow,← T_nsmul] at hd
  exact hd
lemma planeVertex_finite_generators (k : K →+* Γ(X,⊤))
    (s : Fin 3 → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (L : LineBundle X) (i : Fin 3) :
    letI := laurentModule ((planeTriple s).ι.appTop.hom.comp k) (planeX s) (planeY s)
      (L.sheaf.restrict (planeTriple s).ι)
    ∃ d : ℕ, ∃ g : Fin d → Sections ((planeTriple s).ι.appTop.hom.comp k)
      (L.sheaf.restrict (planeTriple s).ι) ⊤,
      (∀ a, g a ∈ planeVertex k s L i) ∧
      planeVertex k s L i = monomialSpan (K := K) (vertexCone i) g := by
  let U := SectionOpens.isoOpen (s i)
  let W := planeTriple s
  let kU := U.ι.appTop.hom.comp k
  let := laurentModule (W.ι.appTop.hom.comp k) (planeX s) (planeY s) (L.sheaf.restrict W.ι)
  let := laurentTower (W.ι.appTop.hom.comp k) (planeX s) (planeY s) (L.sheaf.restrict W.ι)
  let P := MvPolynomial (ChartVariables i) K
  let p : P →+* Γ(U.toScheme,⊤) := MvPolynomial.eval₂Hom kU (fun j => ratioOn s i j U le_rfl)
  let : IsAffine U.toScheme := (finite_sectionsMorphism_chart k s hs i).1
  let : Algebra P Γ(U.toScheme,⊤) := p.toAlgebra
  let : Module.Finite P Γ(U.toScheme,⊤) := finite_plane_chart k s hs i
  let : Module P (Sections kU (L.sheaf.restrict U.ι) ⊤) := Module.compHom _ p
  let : Module.Finite Γ(U.toScheme,⊤) (Sections kU (L.sheaf.restrict U.ι) ⊤) :=
    (L.restrict U.ι).affine_openSections_finite
  let : IsScalarTower P Γ(U.toScheme,⊤) (Sections kU (L.sheaf.restrict U.ι) ⊤) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  let : Module.Finite P (Sections kU (L.sheaf.restrict U.ι) ⊤) := Module.Finite.trans Γ(U.toScheme,⊤) _
  let : IsScalarTower K P (Sections kU (L.sheaf.restrict U.ι) ⊤) := by
    apply IsScalarTower.of_algebraMap_smul
    intro r m
    change p (algebraMap K P r) • (m : OpenSections (L.sheaf.restrict U.ι) ⊤) = kU r • m
    change p (MvPolynomial.C r) • (m : OpenSections (L.sheaf.restrict U.ι) ⊤) = kU r • m
    rw [show p (MvPolynomial.C r) = kU r from MvPolynomial.eval₂Hom_C _ _ _]
  apply finite_monomial_generators i (fun j : ChartVariables i => j.val)
    (chartRes k L.sheaf (planeTriple_le s i)) (planeVertex_stable k s L i)
  intro j n
  change chartRes k L.sheaf (planeTriple_le s i) (p (MvPolynomial.X j) • n) = _
  rw [chartMap_smul]
  rw [show p (MvPolynomial.X j) = ratioOn s i j U le_rfl from MvPolynomial.eval₂Hom_X' _ _ _,
    plane_ratio_weight_restrict k s i j U le_rfl (planeTriple_le s i)]
  rfl
end
end MaximalSeshadri.Projective
end
end
section -- MOD 220: OAI.AlgebraicGeometry.Seshadri.Cohomology.CechPresentation
section
namespace MaximalSeshadri.PlaneCech
noncomputable section
variable {K M P : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup P] [Module K P]
public def cycleMap (f : P →ₗ[K] M) (A B C : Submodule K P) (D E F : Submodule K M)
    (hA : ∀ x ∈ A, f x ∈ D) (hB : ∀ x ∈ B, f x ∈ E)
    (hC : ∀ x ∈ C, f x ∈ F) : cycles A B C →ₗ[K] cycles D E F where
  toFun x := ⟨(⟨f x.1.1,hA _ x.1.1.2⟩,⟨f x.1.2.1,hB _ x.1.2.1.2⟩,
      ⟨f x.1.2.2,hC _ x.1.2.2.2⟩),by
    change f (x.1.1 : P) + f (x.1.2.1 : P) + f (x.1.2.2 : P) = 0
    rw [← map_add,← map_add]
    rw [show (x.1.1 : P) + (x.1.2.1 : P) + (x.1.2.2 : P) = 0 from x.2, map_zero]⟩
  map_add' := by intros; ext <;> simp
  map_smul' := by intros; ext <;> simp
theorem finite_quotient_of_kernel_le {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (f : V →ₗ[K] W) (B : Submodule K V) (h : LinearMap.ker f ≤ B) :
    Module.Finite K (V ⧸ B) := by
  let : Module.Finite K (V ⧸ LinearMap.ker f) := Module.Finite.equiv f.quotKerEquivRange.symm
  let q : (V ⧸ LinearMap.ker f) →ₗ[K] (V ⧸ B) :=
    Submodule.mapQ (LinearMap.ker f) B LinearMap.id h
  apply Module.Finite.of_surjective q
  intro x
  obtain ⟨v,rfl⟩ := B.mkQ_surjective x
  exact ⟨(LinearMap.ker f).mkQ v,rfl⟩
theorem finite_H1_of_presentation
    (f : P →ₗ[K] M) (A B C : Submodule K P) (D E F : Submodule K M)
    (hA : ∀ x ∈ A, f x ∈ D) (hB : ∀ x ∈ B, f x ∈ E)
    (hC : ∀ x ∈ C, f x ∈ F)
    (sA : A →ₗ[K] D) (sB : B →ₗ[K] E) (sC : C →ₗ[K] F)
    (eA : ∀ x, (sA x : M) = f x) (eB : ∀ x, (sB x : M) = f x)
    (eC : ∀ x, (sC x : M) = f x)
    (surA : Function.Surjective sA) (surB : Function.Surjective sB)
    (surC : Function.Surjective sC)
    (Q : Submodule K (cycles D E F))
    (hQ : (fullBoundaries A B C).map (cycleMap f A B C D E F hA hB hC) ≤ Q)
    (acyclic : fullBoundaries A B C = ⊤)
    (hfinite : Module.Finite K ((LinearMap.ker f) ⧸
      (((A.comap (LinearMap.ker f).subtype) ⊔ (B.comap (LinearMap.ker f).subtype)) ⊔
        (C.comap (LinearMap.ker f).subtype)))) :
    Module.Finite K ((cycles D E F) ⧸ Q) := by
  obtain ⟨lA,hlA⟩ := sA.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surA)
  obtain ⟨lB,hlB⟩ := sB.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surB)
  obtain ⟨lC,hlC⟩ := sC.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surC)
  have eltA (x : D) : f (lA x) = x := (eA _).symm.trans (congrArg Subtype.val (LinearMap.congr_fun hlA x))
  have eltB (x : E) : f (lB x) = x := (eB _).symm.trans (congrArg Subtype.val (LinearMap.congr_fun hlB x))
  have eltC (x : F) : f (lC x) = x := (eC _).symm.trans (congrArg Subtype.val (LinearMap.congr_fun hlC x))
  let g : cycles D E F →ₗ[K] LinearMap.ker f :=
    { toFun := fun x => ⟨(lA x.1.1 : P) + (lB x.1.2.1 : P) + (lC x.1.2.2 : P),by
        change f _ = 0
        rw [map_add,map_add,eltA,eltB,eltC]
        exact x.2⟩
      map_add' := by intros; ext; simp; abel
      map_smul' := by intros; ext; simp [smul_add] }
  let R := ((A.comap (LinearMap.ker f).subtype) ⊔ (B.comap (LinearMap.ker f).subtype)) ⊔
    (C.comap (LinearMap.ker f).subtype)
  let := hfinite
  apply finite_quotient_of_kernel_le (R.mkQ.comp g) Q
  intro x hx
  have hxR : g x ∈ R := (Submodule.Quotient.mk_eq_zero R).mp hx
  obtain ⟨ab,hab,c,hc,habc⟩ := Submodule.mem_sup.mp hxR
  obtain ⟨a,ha,b,hb,hab'⟩ := Submodule.mem_sup.mp hab
  have heq : (a : P) + (b : P) + (c : P) =
      (lA x.1.1 : P) + (lB x.1.2.1 : P) + (lC x.1.2.2 : P) := by
    change _ = (g x : P)
    rw [← habc,← hab']; rfl
  let y : cycles A B C := ⟨(⟨(lA x.1.1 : P)-a,A.sub_mem (lA _).2 ha⟩,
    ⟨(lB x.1.2.1 : P)-b,B.sub_mem (lB _).2 hb⟩,
    ⟨(lC x.1.2.2 : P)-c,C.sub_mem (lC _).2 hc⟩),by
    change ((lA x.1.1 : P) - a) + ((lB x.1.2.1 : P) - b) + ((lC x.1.2.2 : P) - c) = 0
    calc
      _ = ((lA x.1.1 : P)+(lB x.1.2.1 : P)+(lC x.1.2.2 : P)) - (a+b+c : P) := by abel
      _ = 0 := by rw [heq]; simp⟩
  have hy : cycleMap f A B C D E F hA hB hC y = x := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change f ((lA x.1.1 : P)-a) = (x.1.1 : M)
      rw [map_sub,eltA,show f a = 0 from a.2,sub_zero]
    apply Prod.ext
    · apply Subtype.ext
      change f ((lB x.1.2.1 : P)-b) = (x.1.2.1 : M)
      rw [map_sub,eltB,show f b = 0 from b.2,sub_zero]
    · apply Subtype.ext
      change f ((lC x.1.2.2 : P)-c) = (x.1.2.2 : M)
      rw [map_sub,eltC,show f c = 0 from c.2,sub_zero]
  exact hQ (Submodule.mem_map.mpr ⟨y,acyclic ▸ Submodule.mem_top,hy⟩)
end
end MaximalSeshadri.PlaneCech
end
end
section -- MOD 221: OAI.AlgebraicGeometry.Seshadri.Cohomology.CechH0
section
namespace MaximalSeshadri.PlaneCech
noncomputable section
variable {K M P : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup P] [Module K P]
public def s_p221_presentationConnectingMap
    (projection : P →ₗ[K] M) (sourceA sourceB sourceC : Submodule K P)
    (target : Submodule K M)
    (liftAB : target →ₗ[K] ↥(sourceA ⊓ sourceB))
    (liftAC : target →ₗ[K] ↥(sourceA ⊓ sourceC))
    (liftBC : target →ₗ[K] ↥(sourceB ⊓ sourceC))
    (mapAB : ∀ sectionValue, projection (liftAB sectionValue) = sectionValue)
    (mapAC : ∀ sectionValue, projection (liftAC sectionValue) = sectionValue)
    (mapBC : ∀ sectionValue, projection (liftBC sectionValue) = sectionValue) :
    target →ₗ[K] cycles (sourceA.comap projection.ker.subtype)
      (sourceB.comap projection.ker.subtype) (sourceC.comap projection.ker.subtype) where
  toFun sectionValue :=
    ⟨(⟨⟨(liftAB sectionValue : P) - liftAC sectionValue, by
          change projection _ = 0
          rw [map_sub, mapAB, mapAC, sub_self]⟩,
        sourceA.sub_mem (liftAB sectionValue).2.1 (liftAC sectionValue).2.1⟩,
      ⟨⟨(liftBC sectionValue : P) - liftAB sectionValue, by
          change projection _ = 0
          rw [map_sub, mapBC, mapAB, sub_self]⟩,
        sourceB.sub_mem (liftBC sectionValue).2.1 (liftAB sectionValue).2.2⟩,
      ⟨⟨(liftAC sectionValue : P) - liftBC sectionValue, by
          change projection _ = 0
          rw [map_sub, mapAC, mapBC, sub_self]⟩,
        sourceC.sub_mem (liftAC sectionValue).2.2 (liftBC sectionValue).2.2⟩), by
      apply Subtype.ext
      change ((liftAB sectionValue : P) - liftAC sectionValue) +
        ((liftBC sectionValue : P) - liftAB sectionValue) +
        ((liftAC sectionValue : P) - liftBC sectionValue) = 0
      abel⟩
  map_add' := by intros; ext <;> simp <;> abel
  map_smul' := by intros; ext <;> simp [smul_sub]
theorem s_p221_presentationConnectingMap_exact
    (projection : P →ₗ[K] M) (sourceA sourceB sourceC : Submodule K P)
    (target : Submodule K M)
    (liftAB : target →ₗ[K] ↥(sourceA ⊓ sourceB))
    (liftAC : target →ₗ[K] ↥(sourceA ⊓ sourceC))
    (liftBC : target →ₗ[K] ↥(sourceB ⊓ sourceC))
    (mapAB : ∀ sectionValue, projection (liftAB sectionValue) = sectionValue)
    (mapAC : ∀ sectionValue, projection (liftAC sectionValue) = sectionValue)
    (mapBC : ∀ sectionValue, projection (liftBC sectionValue) = sectionValue)
    (sectionValue : target)
    (boundary : s_p221_presentationConnectingMap projection sourceA sourceB sourceC target
      liftAB liftAC liftBC mapAB mapAC mapBC sectionValue ∈
        fullBoundaries (sourceA.comap projection.ker.subtype)
          (sourceB.comap projection.ker.subtype) (sourceC.comap projection.ker.subtype)) :
    ∃ liftValue : ↥((sourceA ⊓ sourceB) ⊓ sourceC),
      projection liftValue = sectionValue := by
  let kernelA := sourceA.comap projection.ker.subtype
  let kernelB := sourceB.comap projection.ker.subtype
  let kernelC := sourceC.comap projection.ker.subtype
  obtain ⟨sumAB, hsumAB, valueC, hvalueC, sum_eq⟩ := Submodule.mem_sup.mp boundary
  obtain ⟨valueA, hvalueA, valueB, hvalueB, sumAB_eq⟩ := Submodule.mem_sup.mp hsumAB
  obtain ⟨boundaryAB, rfl⟩ := hvalueA
  obtain ⟨boundaryAC, rfl⟩ := hvalueB
  obtain ⟨boundaryBC, rfl⟩ := hvalueC
  have cycle_eq : edgeAB kernelA kernelB kernelC boundaryAB +
      edgeAC kernelA kernelB kernelC boundaryAC + edgeBC kernelA kernelB kernelC boundaryBC =
      s_p221_presentationConnectingMap projection sourceA sourceB sourceC target
        liftAB liftAC liftBC mapAB mapAC mapBC sectionValue := by
    rw [sumAB_eq]
    exact sum_eq
  have component_eq : -(boundaryAB.val.val : P) + boundaryBC.val.val =
      (liftBC sectionValue : P) - liftAB sectionValue := by
    have equality := congrArg (fun cycle : cycles kernelA kernelB kernelC =>
      (cycle.val.2.1.val.val : P)) cycle_eq
    change -(boundaryAB.val.val : P) + 0 + boundaryBC.val.val =
      (liftBC sectionValue : P) - liftAB sectionValue at equality
    simpa only [add_zero] using equality
  have lift_eq : (liftAB sectionValue : P) - boundaryAB.val.val =
      (liftBC sectionValue : P) - boundaryBC.val.val := by
    calc
      _ = (liftBC sectionValue : P) - ((liftBC sectionValue : P) -
        liftAB sectionValue) - boundaryAB.val.val := by abel
      _ = _ := by rw [← component_eq]; abel
  have lift_mem : (liftAB sectionValue : P) - boundaryAB.val.val ∈
      (sourceA ⊓ sourceB) ⊓ sourceC := by
    refine ⟨⟨sourceA.sub_mem (liftAB sectionValue).2.1 boundaryAB.2.1,
      sourceB.sub_mem (liftAB sectionValue).2.2 boundaryAB.2.2⟩, ?_⟩
    rw [lift_eq]
    exact sourceC.sub_mem (liftBC sectionValue).2.2 boundaryBC.2.2
  refine ⟨⟨(liftAB sectionValue : P) - boundaryAB.val.val, lift_mem⟩, ?_⟩
  change projection ((liftAB sectionValue : P) - boundaryAB.val.val) = (sectionValue : M)
  rw [map_sub, mapAB, show projection (boundaryAB.val.val : P) = 0 from boundaryAB.val.2,
    sub_zero]
theorem s_p221_exists_presentationLift
    (projection : P →ₗ[K] M) (source : Submodule K P) (target common : Submodule K M)
    (map_mem : ∀ value ∈ source, projection value ∈ target)
    (surjective : ∀ value ∈ target, ∃ liftValue ∈ source, projection liftValue = value)
    (common_le : common ≤ target) :
    ∃ liftMap : common →ₗ[K] source, ∀ value, projection (liftMap value) = value := by
  let restricted : source →ₗ[K] target :=
    (projection.domRestrict source).codRestrict target (fun value => map_mem value value.2)
  have restricted_surjective : Function.Surjective restricted := by
    rintro ⟨value, value_mem⟩
    obtain ⟨liftValue, lift_mem, lift_eq⟩ := surjective value value_mem
    exact ⟨⟨liftValue, lift_mem⟩, Subtype.ext lift_eq⟩
  obtain ⟨inverse, inverse_eq⟩ := restricted.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr restricted_surjective)
  refine ⟨inverse.comp (Submodule.inclusion common_le), fun value => ?_⟩
  exact congrArg Subtype.val
    (LinearMap.congr_fun inverse_eq ⟨value, common_le value.2⟩)
theorem s_p221_finite_of_boundary_lift
    {source target middle : Type*}
    [AddCommGroup source] [Module K source] [Module.Finite K source]
    [AddCommGroup target] [Module K target] [AddCommGroup middle] [Module K middle]
    (boundary : Submodule K middle) [Module.Finite K (middle ⧸ boundary)]
    (connecting : target →ₗ[K] middle) (globalMap : source →ₗ[K] target)
    (exactness : ∀ sectionValue, connecting sectionValue ∈ boundary →
      sectionValue ∈ globalMap.range) : Module.Finite K target := by
  let : Module.Finite K (target ⧸ globalMap.range) := by
    apply finite_quotient_of_kernel_le (boundary.mkQ.comp connecting) globalMap.range
    intro sectionValue kernel_mem
    exact exactness sectionValue ((Submodule.Quotient.mk_eq_zero boundary).mp kernel_mem)
  exact Module.Finite.of_submodule_quotient globalMap.range
theorem s_p221_finite_presentationTarget
    (projection : P →ₗ[K] M) (sourceA sourceB sourceC : Submodule K P)
    (target : Submodule K M)
    (liftAB : target →ₗ[K] ↥(sourceA ⊓ sourceB))
    (liftAC : target →ₗ[K] ↥(sourceA ⊓ sourceC))
    (liftBC : target →ₗ[K] ↥(sourceB ⊓ sourceC))
    (mapAB : ∀ sectionValue, projection (liftAB sectionValue) = sectionValue)
    (mapAC : ∀ sectionValue, projection (liftAC sectionValue) = sectionValue)
    (mapBC : ∀ sectionValue, projection (liftBC sectionValue) = sectionValue)
    (globalMap : ↥((sourceA ⊓ sourceB) ⊓ sourceC) →ₗ[K] target)
    (globalMap_eq : ∀ sectionValue, (globalMap sectionValue : M) = projection sectionValue)
    [Module.Finite K ↥((sourceA ⊓ sourceB) ⊓ sourceC)]
    [Module.Finite K (@HasQuotient.Quotient _ _
      (Submodule.hasQuotient (R := K) (M := cycles (sourceA.comap projection.ker.subtype)
        (sourceB.comap projection.ker.subtype) (sourceC.comap projection.ker.subtype)))
      (fullBoundaries (sourceA.comap projection.ker.subtype)
        (sourceB.comap projection.ker.subtype) (sourceC.comap projection.ker.subtype)))] :
    Module.Finite K target := by
  let kernelA := sourceA.comap projection.ker.subtype
  let kernelB := sourceB.comap projection.ker.subtype
  let kernelC := sourceC.comap projection.ker.subtype
  let connecting : target →ₗ[K] cycles kernelA kernelB kernelC :=
    s_p221_presentationConnectingMap projection sourceA sourceB sourceC target
      liftAB liftAC liftBC mapAB mapAC mapBC
  let boundary := fullBoundaries kernelA kernelB kernelC
  apply s_p221_finite_of_boundary_lift (source := ↥((sourceA ⊓ sourceB) ⊓ sourceC))
    (target := target) (middle := cycles kernelA kernelB kernelC) boundary connecting globalMap
  intro sectionValue boundary_mem
  obtain ⟨liftValue, lift_eq⟩ := s_p221_presentationConnectingMap_exact
    projection sourceA sourceB sourceC target liftAB liftAC liftBC
      mapAB mapAC mapBC sectionValue boundary_mem
  exact ⟨liftValue, Subtype.ext ((globalMap_eq liftValue).trans lift_eq)⟩
theorem finite_H0_of_presentation
    (f : P →ₗ[K] M) (A B C : Submodule K P) (V : Fin 3 → Submodule K M)
    (h0 : ∀ x ∈ A ⊓ B, f x ∈ V 0) (h1 : ∀ x ∈ A ⊓ C, f x ∈ V 1)
    (h2 : ∀ x ∈ B ⊓ C, f x ∈ V 2)
    (sur0 : ∀ x ∈ V 0, ∃ y ∈ A ⊓ B, f y = x)
    (sur1 : ∀ x ∈ V 1, ∃ y ∈ A ⊓ C, f y = x)
    (sur2 : ∀ x ∈ V 2, ∃ y ∈ B ⊓ C, f y = x)
    [Module.Finite K ↥((A ⊓ B) ⊓ C)]
    [Module.Finite K (@HasQuotient.Quotient _ _
      (Submodule.hasQuotient (R := K) (M := cycles (A.comap f.ker.subtype)
        (B.comap f.ker.subtype) (C.comap f.ker.subtype)))
      (fullBoundaries (K := K) (A.comap f.ker.subtype)
        (B.comap f.ker.subtype) (C.comap f.ker.subtype)))] :
    Module.Finite K ↥((V 0 ⊓ V 1) ⊓ V 2) := by
  let Z := (V 0 ⊓ V 1) ⊓ V 2
  obtain ⟨l0, e0⟩ := s_p221_exists_presentationLift f (A ⊓ B) (V 0) Z h0 sur0
    (inf_le_left.trans inf_le_left)
  obtain ⟨l1, e1⟩ := s_p221_exists_presentationLift f (A ⊓ C) (V 1) Z h1 sur1
    (inf_le_left.trans inf_le_right)
  obtain ⟨l2, e2⟩ := s_p221_exists_presentationLift f (B ⊓ C) (V 2) Z h2 sur2 inf_le_right
  let f0 : ↥((A ⊓ B) ⊓ C) →ₗ[K] Z :=
    (f.domRestrict _).codRestrict Z (fun x =>
      ⟨⟨h0 x x.2.1,h1 x ⟨x.2.1.1,x.2.2⟩⟩,h2 x ⟨x.2.1.2,x.2.2⟩⟩)
  exact s_p221_finite_presentationTarget f A B C Z l0 l1 l2 e0 e1 e2 f0 (fun _ => rfl)
end
end MaximalSeshadri.PlaneCech
end
end
section -- MOD 222: OAI.AlgebraicGeometry.Seshadri.Cohomology.LaurentSupport
section
namespace MaximalSeshadri.PlaneCech
noncomputable section
open LaurentPlane
variable {K : Type*} [Field K]
lemma laurentSupported_eq_span (S : Set (ℤ × ℤ)) :
    laurentSupported (K := K) S = Submodule.span K (T '' S) := by
  rw [laurentSupported,Submodule.comap_equiv_eq_map_symm,
    Finsupp.supported_eq_span_single,Submodule.map_span,Set.image_image]
  rfl
lemma supported_monomial_mul (S U : Set (ℤ × ℤ)) (z : ℤ × ℤ)
    (h : ∀ w ∈ S, z+w ∈ U) (r : LaurentPlane.Ring K) (hr : r ∈ laurentSupported S) :
    T z * r ∈ laurentSupported U := by
  rw [laurentSupported_eq_span] at hr ⊢
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨w,hw,rfl⟩ := hr
    rw [← T_add]
    exact Submodule.subset_span ⟨z+w,h w hw,rfl⟩
  | zero => simp
  | add r s hr hs ih ih' => simpa only [mul_add] using (Submodule.span K (T '' U)).add_mem ih ih'
  | smul a r hr ih => simpa only [mul_smul_comm] using (Submodule.span K (T '' U)).smul_mem a ih
lemma supported_of_support (r : LaurentPlane.Ring K) (S : Set (ℤ × ℤ))
    (h : ∀ w ∈ r.coeff.support, w ∈ S) : r ∈ laurentSupported S := by
  exact (Finsupp.mem_supported K r.coeff).mpr h
lemma support_bound {ι : Type*} [Fintype ι] (m : ι → LaurentPlane.Ring K) :
    ∃ n : ℕ, ∀ i w, w ∈ (m i).coeff.support →
      -(n : ℤ) ≤ w.1 ∧ w.1 ≤ n ∧ -(n : ℤ) ≤ w.2 ∧ w.2 ≤ n := by
  classical
  let n := Finset.univ.sup (fun i => (m i).coeff.support.sup (fun w => w.1.natAbs+w.2.natAbs))
  refine ⟨n,?_⟩
  intro i w hw
  have hn : w.1.natAbs+w.2.natAbs ≤ n :=
    (Finset.le_sup (f := fun w : ℤ × ℤ => w.1.natAbs+w.2.natAbs) hw).trans
      (Finset.le_sup (f := fun i => (m i).coeff.support.sup (fun w => w.1.natAbs+w.2.natAbs))
        (Finset.mem_univ i))
  have ha := Int.natCast_natAbs w.1
  have hb := Int.natCast_natAbs w.2
  have ha' : w.1 ≤ (w.1.natAbs : ℤ) := Int.le_natAbs
  have hb' : w.2 ≤ (w.2.natAbs : ℤ) := Int.le_natAbs
  have haa : -w.1 ≤ (w.1.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -w.1))
  have hbb : -w.2 ≤ (w.2.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -w.2))
  omega
lemma freeA_stable {ι : Type*} (z : ℤ × ℤ) (hz : 0 ≤ z.2)
    (m : ι → LaurentPlane.Ring K) (hm : m ∈ freeA ι) : T (K := K) z • m ∈ freeA ι := by
  intro i hi
  exact supported_monomial_mul coneA coneA z (by intro w hw; change 0 ≤ z.2+w.2; exact add_nonneg hz hw)
    (m i) (hm i hi)
lemma freeB_stable {ι : Type*} (z : ℤ × ℤ) (hz : 0 ≤ z.1)
    (m : ι → LaurentPlane.Ring K) (hm : m ∈ freeB ι) : T (K := K) z • m ∈ freeB ι := by
  intro i hi
  exact supported_monomial_mul coneB coneB z (by intro w hw; change 0 ≤ z.1+w.1; exact add_nonneg hz hw)
    (m i) (hm i hi)
lemma freeC_stable {ι : Type*} (d : ℤ) (z : ℤ × ℤ) (hz : z.1+z.2 ≤ 0)
    (m : ι → LaurentPlane.Ring K) (hm : m ∈ freeC ι d) : T (K := K) z • m ∈ freeC ι d := by
  intro i hi
  apply supported_monomial_mul (coneC d) (coneC d) z _ (m i) (hm i hi)
  intro w hw
  change w.1+w.2 ≤ d at hw
  change z.1+w.1+(z.2+w.2) ≤ d
  omega
lemma freeA_clearing {ι : Type*} [Fintype ι] (m : ι → LaurentPlane.Ring K) :
    ∃ n : ℕ, T (K := K) (0,(n : ℤ)) • m ∈ freeA ι := by
  obtain ⟨n,hn⟩ := support_bound m
  refine ⟨n,fun i hi => ?_⟩
  apply supported_monomial_mul ((m i).coeff.support : Set (ℤ × ℤ)) coneA (0,(n : ℤ)) _ (m i)
    (supported_of_support (m i) _ (fun w hw => hw))
  intro w hw
  change 0 ≤ (n : ℤ)+w.2
  have := (hn i w hw).2.2.1
  omega
lemma freeB_clearing {ι : Type*} [Fintype ι] (m : ι → LaurentPlane.Ring K) :
    ∃ n : ℕ, T (K := K) ((n : ℤ),0) • m ∈ freeB ι := by
  obtain ⟨n,hn⟩ := support_bound m
  refine ⟨n,fun i hi => ?_⟩
  apply supported_monomial_mul ((m i).coeff.support : Set (ℤ × ℤ)) coneB ((n : ℤ),0) _ (m i)
    (supported_of_support (m i) _ (fun w hw => hw))
  intro w hw
  change 0 ≤ (n : ℤ)+w.1
  have := (hn i w hw).1
  omega
lemma freeC_clearing {ι : Type*} [Fintype ι] (d : ℤ) (m : ι → LaurentPlane.Ring K) :
    ∃ n : ℕ, T (K := K) (0,-(n : ℤ)) • m ∈ freeC ι d := by
  obtain ⟨n,hn⟩ := support_bound m
  refine ⟨2*n+(-d).toNat,fun i hi => ?_⟩
  apply supported_monomial_mul ((m i).coeff.support : Set (ℤ × ℤ)) (coneC d)
    (0,-((2*n+(-d).toNat : ℕ) : ℤ)) _ (m i)
    (supported_of_support (m i) _ (fun w hw => hw))
  intro w hw
  change 0+w.1+(-((2*n+(-d).toNat : ℕ) : ℤ)+w.2) ≤ d
  have := (hn i w hw).2.1
  have := (hn i w hw).2.2.2
  omega
theorem laurent_noetherian : IsNoetherianRing (LaurentPlane.Ring K) := by
  let : Algebra.FiniteType K (LaurentPlane.Ring K) := inferInstance
  exact Algebra.FiniteType.isNoetherianRing K _
theorem submodule_top_finite {ι : Type*} [Fintype ι]
    (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K)) (d : ℤ) :
    Module.Finite K (N ⧸
      (((freeA ι).comap (N.subtype.restrictScalars K) ⊔
        (freeB ι).comap (N.subtype.restrictScalars K)) ⊔
        (freeC ι d).comap (N.subtype.restrictScalars K))) := by
  let : IsNoetherianRing (LaurentPlane.Ring K) := laurent_noetherian
  let : Module.Finite (LaurentPlane.Ring K) N := inferInstance
  apply LaurentPlane.quotient_finite (K := K) (M := N)
  · intro z hz x hx
    change (x : ι → LaurentPlane.Ring K) ∈ freeA ι at hx
    change T (K := K) z • (x : ι → LaurentPlane.Ring K) ∈ freeA ι
    exact freeA_stable (K := K) (ι := ι) z hz (x : ι → LaurentPlane.Ring K) hx
  · intro z hz x hx
    change (x : ι → LaurentPlane.Ring K) ∈ freeB ι at hx
    change T (K := K) z • (x : ι → LaurentPlane.Ring K) ∈ freeB ι
    exact freeB_stable (K := K) (ι := ι) z hz (x : ι → LaurentPlane.Ring K) hx
  · intro z hz x hx
    change (x : ι → LaurentPlane.Ring K) ∈ freeC ι d at hx
    change T (K := K) z • (x : ι → LaurentPlane.Ring K) ∈ freeC ι d
    exact freeC_stable (K := K) (ι := ι) d z hz (x : ι → LaurentPlane.Ring K) hx
  · intro x
    exact freeA_clearing (x : ι → LaurentPlane.Ring K)
  · intro x
    exact freeB_clearing (x : ι → LaurentPlane.Ring K)
  · intro x
    exact freeC_clearing d (x : ι → LaurentPlane.Ring K)
end
end MaximalSeshadri.PlaneCech
end
end
section -- MOD 223: OAI.AlgebraicGeometry.Seshadri.Cohomology.ToricFreeMap
section
namespace MaximalSeshadri.PlaneCech
noncomputable section
open LaurentPlane
variable {K M : Type*} [Field K] [AddCommGroup M]
  [Module K M] [Module (LaurentPlane.Ring K) M] [IsScalarTower K (LaurentPlane.Ring K) M]
lemma smul_supported_mem (V : Submodule K M) (S : Set (ℤ × ℤ)) (e : M)
    (h : ∀ z ∈ S, T (K := K) z • e ∈ V)
    (r : LaurentPlane.Ring K) (hr : r ∈ laurentSupported S) : r • e ∈ V := by
  rw [laurentSupported_eq_span] at hr
  induction hr using Submodule.span_induction with
  | mem r hr => obtain ⟨z,hz,rfl⟩ := hr; exact h z hz
  | zero => simp
  | add r s hr hs ih ih' => simpa only [add_smul] using V.add_mem ih ih'
  | smul a r hr ih => simpa only [smul_assoc] using V.smul_mem a ih
public def freeMap {ι : Type*} [Fintype ι] (e : ι → M) :
    (ι → LaurentPlane.Ring K) →ₗ[LaurentPlane.Ring K] M where
  toFun m := ∑ i, m i • e i
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum,smul_smul]
lemma freeMap_supported {ι : Type*} [Fintype ι] (e : ι → M) (S : Set (ℤ × ℤ))
    (V : Submodule K M) (he : ∀ i z, z ∈ S → T (K := K) z • e i ∈ V)
    (m : ι → LaurentPlane.Ring K)
    (hm : ∀ i, m i ∈ laurentSupported S) : freeMap e m ∈ V := by
  apply Submodule.sum_mem
  intro i hi
  exact smul_supported_mem V S (e i) (he i) (m i) (hm i)
omit [Module K M] [IsScalarTower K (LaurentPlane.Ring K) M] in
lemma freeMap_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → M) (i : ι) (r : LaurentPlane.Ring K) :
    freeMap e (Pi.single i r) = r • e i := by
  simp [freeMap,Pi.single_apply]
lemma single_monomial_mem {ι : Type*} [DecidableEq ι] (S : Set (ℤ × ℤ))
    (i : ι) (z : ℤ × ℤ) (hz : z ∈ S) :
    Pi.single i (T (K := K) z) ∈ Submodule.pi Set.univ (fun _ => laurentSupported S) := by
  intro j hj
  by_cases h : j=i
  · subst j
    simp only [Pi.single_eq_same]
    rw [laurentSupported_eq_span]
    exact Submodule.subset_span ⟨z,hz,rfl⟩
  · simp [Pi.single_eq_of_ne h]
theorem freeMap_supported_range {ι : Type*} [Fintype ι] (e : ι → M)
    (S : Set (ℤ × ℤ)) :
    (Submodule.pi Set.univ (fun _ : ι => laurentSupported (K := K) S)).map
      ((freeMap e).restrictScalars K) =
    Submodule.span K {v | ∃ i z, z ∈ S ∧ v = T (K := K) z • e i} := by
  classical
  apply le_antisymm
  · rintro _ ⟨m,hm,rfl⟩
    apply freeMap_supported e S
    · intro i z hz
      exact Submodule.subset_span ⟨i,z,hz,rfl⟩
    · exact fun i => hm i (Set.mem_univ i)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,z,hz,rfl⟩
    exact Submodule.mem_map.mpr ⟨Pi.single i (T (K := K) z),single_monomial_mem S i z hz,
      freeMap_single e i (T z)⟩
end
end MaximalSeshadri.PlaneCech
end
end
section -- MOD 224: OAI.AlgebraicGeometry.Seshadri.Geometry.FreePresentation
section
namespace MaximalSeshadri.PlaneCech
noncomputable section
open LaurentPlane
variable {K M P : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup P] [Module K P]
lemma cycleMap_fullBoundaries_le
    (f : P →ₗ[K] M) (A B C : Submodule K P) (D E F : Submodule K M)
    (hA : ∀ x ∈ A, f x ∈ D) (hB : ∀ x ∈ B, f x ∈ E)
    (hC : ∀ x ∈ C, f x ∈ F) (Q : Submodule K (cycles D E F))
    (hAB : ∀ x : ↥(A ⊓ B), edgeAB D E F ⟨f x,⟨hA _ x.2.1,hB _ x.2.2⟩⟩ ∈ Q)
    (hAC : ∀ x : ↥(A ⊓ C), edgeAC D E F ⟨f x,⟨hA _ x.2.1,hC _ x.2.2⟩⟩ ∈ Q)
    (hBC : ∀ x : ↥(B ⊓ C), edgeBC D E F ⟨f x,⟨hB _ x.2.1,hC _ x.2.2⟩⟩ ∈ Q) :
    (fullBoundaries A B C).map (cycleMap f A B C D E F hA hB hC) ≤ Q := by
  rw [fullBoundaries,Submodule.map_sup,Submodule.map_sup]
  apply sup_le
  · apply sup_le
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      convert hAB x using 1
      ext <;> simp [cycleMap,edgeAB]
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      convert hAC x using 1
      ext <;> simp [cycleMap,edgeAC]
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    convert hBC x using 1
    ext <;> simp [cycleMap,edgeBC]
theorem finite_H1_of_free_presentation {ι : Type*} [Fintype ι]
    [Module (LaurentPlane.Ring K) M] [IsScalarTower K (LaurentPlane.Ring K) M]
    (f : (ι → LaurentPlane.Ring K) →ₗ[LaurentPlane.Ring K] M) (d : ℤ)
    (D E F : Submodule K M)
    (hA : ∀ x ∈ freeA ι, f x ∈ D) (hB : ∀ x ∈ freeB ι, f x ∈ E)
    (hC : ∀ x ∈ freeC ι d, f x ∈ F)
    (surA : ∀ x ∈ D, ∃ y ∈ freeA ι, f y = x)
    (surB : ∀ x ∈ E, ∃ y ∈ freeB ι, f y = x)
    (surC : ∀ x ∈ F, ∃ y ∈ freeC ι d, f y = x)
    (Q : Submodule K (cycles D E F))
    (hQ : (fullBoundaries (freeA ι) (freeB ι) (freeC ι d)).map
      (cycleMap (f.restrictScalars K) (freeA ι) (freeB ι) (freeC ι d) D E F hA hB hC) ≤ Q) :
    Module.Finite K ((cycles D E F) ⧸ Q) := by
  let sA : freeA (K := K) ι →ₗ[K] D :=
    ((f.restrictScalars K).domRestrict (freeA ι)).codRestrict D (fun x => hA x x.2)
  let sB : freeB (K := K) ι →ₗ[K] E :=
    ((f.restrictScalars K).domRestrict (freeB ι)).codRestrict E (fun x => hB x x.2)
  let sC : freeC (K := K) ι d →ₗ[K] F :=
    ((f.restrictScalars K).domRestrict (freeC ι d)).codRestrict F (fun x => hC x x.2)
  apply finite_H1_of_presentation (f.restrictScalars K) (freeA ι) (freeB ι) (freeC ι d)
    D E F hA hB hC sA sB sC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _ _ Q hQ
    (free_H1_zero ι d)
  · exact submodule_top_finite (LinearMap.ker f) d
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy,he⟩ := surA x hx
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy,he⟩ := surB x hx
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy,he⟩ := surC x hx
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩
end
end MaximalSeshadri.PlaneCech
end
end
section -- MOD 225: OAI.AlgebraicGeometry.Seshadri.Cohomology.ToricH1
section
namespace MaximalSeshadri.PlaneCech
noncomputable section
open LaurentPlane
variable {K M : Type*} [Field K] [AddCommGroup M]
  [Module K M]
lemma laurentSupported_inter (S U : Set (ℤ × ℤ)) :
    laurentSupported (K := K) (S ∩ U) = laurentSupported S ⊓ laurentSupported U := by
  simp only [laurentSupported,Finsupp.supported_inter,Submodule.comap_inf]
public def vertexBoundaries (A B C : Submodule K M) (V : Fin 3 → Submodule K M) :
    Submodule K (cycles A B C) :=
  boundaries A B C ((V 0).comap (A ⊓ B).subtype)
    ((V 1).comap (A ⊓ C).subtype) ((V 2).comap (B ⊓ C).subtype)
lemma edgeAB_mem_vertexBoundaries (A B C : Submodule K M) (V : Fin 3 → Submodule K M)
    (x : ↥(A ⊓ B)) (hx : (x : M) ∈ V 0) : edgeAB A B C x ∈ vertexBoundaries A B C V := by
  apply Submodule.mem_sup_left
  apply Submodule.mem_sup_left
  exact Submodule.mem_map.mpr ⟨x,hx,rfl⟩
lemma edgeAC_mem_vertexBoundaries (A B C : Submodule K M) (V : Fin 3 → Submodule K M)
    (x : ↥(A ⊓ C)) (hx : (x : M) ∈ V 1) : edgeAC A B C x ∈ vertexBoundaries A B C V := by
  apply Submodule.mem_sup_left
  apply Submodule.mem_sup_right
  exact Submodule.mem_map.mpr ⟨x,hx,rfl⟩
lemma edgeBC_mem_vertexBoundaries (A B C : Submodule K M) (V : Fin 3 → Submodule K M)
    (x : ↥(B ⊓ C)) (hx : (x : M) ∈ V 2) : edgeBC A B C x ∈ vertexBoundaries A B C V := by
  apply Submodule.mem_sup_right
  exact Submodule.mem_map.mpr ⟨x,hx,rfl⟩
variable [Module (LaurentPlane.Ring K) M] [IsScalarTower K (LaurentPlane.Ring K) M]
lemma freeMap_vertex_relations {ι : Type*} [Fintype ι]
    (V : Fin 3 → Submodule K M)
    (stable : ∀ i z, z ∈ vertexCone i → ∀ x ∈ V i, T (K := K) z • x ∈ V i)
    (n : ℕ) (e : ι → M) (he : ∀ a, StandardGenerator V n (e a))
    (A B C : Submodule K M)
    (hA : ∀ x ∈ freeA ι, freeMap e x ∈ A)
    (hB : ∀ x ∈ freeB ι, freeMap e x ∈ B)
    (hC : ∀ x ∈ freeC ι (-(n : ℤ)), freeMap e x ∈ C) :
    (fullBoundaries (freeA ι) (freeB ι) (freeC ι (-(n : ℤ)))).map
      (cycleMap ((freeMap e).restrictScalars K) (freeA ι) (freeB ι) (freeC ι (-(n : ℤ)))
        A B C hA hB hC) ≤ vertexBoundaries A B C V := by
  apply cycleMap_fullBoundaries_le
  · intro x
    apply edgeAB_mem_vertexBoundaries
    apply freeMap_supported e (coneA ∩ coneB)
    · exact fun a z hz => standard_vertex_zero V stable n (e a) (he a) z hz
    · intro a
      rw [laurentSupported_inter]
      exact ⟨x.2.1 a (Set.mem_univ a),x.2.2 a (Set.mem_univ a)⟩
  · intro x
    apply edgeAC_mem_vertexBoundaries
    apply freeMap_supported e (coneA ∩ coneC (-(n : ℤ)))
    · exact fun a z hz => standard_vertex_one V stable n (e a) (he a) z hz
    · intro a
      rw [laurentSupported_inter]
      exact ⟨x.2.1 a (Set.mem_univ a),x.2.2 a (Set.mem_univ a)⟩
  · intro x
    apply edgeBC_mem_vertexBoundaries
    apply freeMap_supported e (coneB ∩ coneC (-(n : ℤ)))
    · exact fun a z hz => standard_vertex_two V stable n (e a) (he a) z hz
    · intro a
      rw [laurentSupported_inter]
      exact ⟨x.2.1 a (Set.mem_univ a),x.2.2 a (Set.mem_univ a)⟩
theorem toric_H1_finite (V : Fin 3 → Submodule K M)
    (stable : ∀ i z, z ∈ vertexCone i → ∀ x ∈ V i, T (K := K) z • x ∈ V i)
    {ι : Fin 3 → Type*} [∀ i, Fintype (ι i)] (g : ∀ i, ι i → M)
    (hg : ∀ i a, g i a ∈ V i)
    (clear : ∀ i j (x : M), x ∈ V j →
      ∃ d : ℕ, T (K := K) (d • (weight j-weight i)) • x ∈ V i)
    (A B C : Submodule K M)
    (hA : ∀ z ∈ coneA, ∀ x ∈ A, T (K := K) z • x ∈ A)
    (hB : ∀ z ∈ coneB, ∀ x ∈ B, T (K := K) z • x ∈ B)
    (hC : ∀ z ∈ coneC 0, ∀ x ∈ C, T (K := K) z • x ∈ C)
    (incA : V 0 ≤ A) (incB : V 0 ≤ B) (incC : V 1 ≤ C)
    (genA : A = monomialSpan (K := K) coneA (g 0)) (genB : B = monomialSpan (K := K) coneB (g 0))
    (genC : C = monomialSpan (K := K) (coneC 0) (g 1)) :
    Module.Finite K ((cycles A B C) ⧸ vertexBoundaries A B C V) := by
  classical
  obtain ⟨n,hn⟩ := exists_standard_generators V stable g hg clear
  let e : (Σ i, ι i) → M := fun a => T (K := K) (n • weight a.1) • g a.1 a.2
  have he (a : Σ i, ι i) : StandardGenerator V n (e a) := hn a.1 a.2
  have fA : ∀ x ∈ freeA (K := K) (Σ i, ι i), freeMap e x ∈ A := by
    intro x hx
    apply freeMap_supported e coneA A
    · intro a z hz
      exact hA z hz _ (incA (standard_at_zero V n (e a) (he a)))
    · exact fun a => hx a (Set.mem_univ a)
  have fB : ∀ x ∈ freeB (K := K) (Σ i, ι i), freeMap e x ∈ B := by
    intro x hx
    apply freeMap_supported e coneB B
    · intro a z hz
      exact hB z hz _ (incB (standard_at_zero V n (e a) (he a)))
    · exact fun a => hx a (Set.mem_univ a)
  have fC : ∀ x ∈ freeC (K := K) (Σ i, ι i) (-(n : ℤ)), freeMap e x ∈ C := by
    intro x hx
    apply freeMap_supported e (coneC (-(n : ℤ))) C
    · intro a z hz
      have hz' : z+((n : ℤ),0) ∈ coneC 0 := by
        change z.1+(n : ℤ)+(z.2+0) ≤ 0
        change z.1+z.2 ≤ -(n : ℤ) at hz
        omega
      have hm := hC _ hz' _ (incC (standard_at_one V n (e a) (he a)))
      rw [← mul_smul,← T_add,show z + ((n : ℤ),0) + (-(n : ℤ),0) = z by ext <;> simp] at hm
      exact hm
    · exact fun a => hx a (Set.mem_univ a)
  have e0 (a : ι 0) : e ⟨0,a⟩ = g 0 a := by
    have h : n • weight 0 = (0,0) := by ext <;> simp [weight]
    simp only [e,h]
    rw [show T (K := K) (0,0) = 1 from rfl,one_smul]
  have e1 (a : ι 1) : e ⟨1,a⟩ = T (K := K) ((n : ℤ),0) • g 1 a := by
    have h : n • weight 1 = ((n : ℤ),0) := by ext <;> simp [weight]
    simp only [e,h]
  apply finite_H1_of_free_presentation (freeMap e) (-(n : ℤ)) A B C fA fB fC _ _ _
    (vertexBoundaries A B C V) (freeMap_vertex_relations V stable n e he A B C fA fB fC)
  · intro x hx
    have hs : A ≤ (freeA (K := K) (Σ i, ι i)).map ((freeMap e).restrictScalars K) := by
      rw [genA]
      apply Submodule.span_le.mpr
      rintro _ ⟨a,z,hz,rfl⟩
      refine ⟨Pi.single ⟨0,a⟩ (T z),single_monomial_mem coneA _ _ hz,?_⟩
      rw [LinearMap.restrictScalars_apply,freeMap_single,e0]
    exact Submodule.mem_map.mp (hs hx)
  · intro x hx
    have hs : B ≤ (freeB (K := K) (Σ i, ι i)).map ((freeMap e).restrictScalars K) := by
      rw [genB]
      apply Submodule.span_le.mpr
      rintro _ ⟨a,z,hz,rfl⟩
      refine ⟨Pi.single ⟨0,a⟩ (T z),single_monomial_mem coneB _ _ hz,?_⟩
      rw [LinearMap.restrictScalars_apply,freeMap_single,e0]
    exact Submodule.mem_map.mp (hs hx)
  · intro x hx
    have hs : C ≤ (freeC (K := K) (Σ i, ι i) (-(n : ℤ))).map ((freeMap e).restrictScalars K) := by
      rw [genC]
      apply Submodule.span_le.mpr
      rintro _ ⟨a,z,hz,rfl⟩
      have hz' : z + (-(n : ℤ),0) ∈ coneC (-(n : ℤ)) := by
        change z.1+ -(n : ℤ)+(z.2+0) ≤ -(n : ℤ)
        change z.1+z.2 ≤ 0 at hz
        omega
      refine ⟨Pi.single ⟨1,a⟩ (T (z+(-(n : ℤ),0))),single_monomial_mem _ _ _ hz',?_⟩
      rw [LinearMap.restrictScalars_apply,freeMap_single,e1,← mul_smul,← T_add,
        show z + (-(n : ℤ),0) + ((n : ℤ),0) = z by ext <;> simp]
    exact Submodule.mem_map.mp (hs hx)
end
end MaximalSeshadri.PlaneCech
end
end
section -- MOD 226: OAI.AlgebraicGeometry.Seshadri.Cohomology.ToricPolynomial
section
namespace MaximalSeshadri.PlaneCech
noncomputable section
open LaurentPlane
variable {K : Type*} [Field K]
public def vertexPolynomial (i : Fin 3) : MvPolynomial (Fin 3) K →ₐ[K] LaurentPlane.Ring K :=
  MvPolynomial.aeval (fun j => T (weight j-weight i))
lemma vertexPolynomial_X (i j : Fin 3) :
    vertexPolynomial (K := K) i (MvPolynomial.X j) = T (weight j-weight i) := by
  simp [vertexPolynomial]
lemma vertexPolynomial_monomial (i : Fin 3) (z : ℤ × ℤ) (hz : z ∈ vertexCone i) :
    ∃ p : MvPolynomial (Fin 3) K, vertexPolynomial i p = T z := by
  have lift (j l : Fin 3) (n m : ℕ) (he : n • (weight j-weight i) + m • (weight l-weight i) = z) :
      ∃ p : MvPolynomial (Fin 3) K, vertexPolynomial i p = T z := by
    refine ⟨MvPolynomial.X j ^ n * MvPolynomial.X l ^ m,?_⟩
    rw [map_mul,map_pow,map_pow,vertexPolynomial_X,vertexPolynomial_X,← T_nsmul,← T_nsmul,← T_add,he]
  fin_cases i
  · apply lift 1 2 z.1.toNat z.2.toNat
    have ha : 0 ≤ z.1 := hz.2
    have hb : 0 ≤ z.2 := hz.1
    ext <;> simp [weight,Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb]
  · apply lift 0 2 (-(z.1+z.2)).toNat z.2.toNat
    have ha : 0 ≤ -(z.1+z.2) := by have := hz.2; change z.1+z.2 ≤ 0 at this; omega
    have hb : 0 ≤ z.2 := hz.1
    ext <;> simp [weight,Int.toNat_of_nonneg hb]
    omega
  · apply lift 0 1 (-(z.1+z.2)).toNat z.1.toNat
    have ha : 0 ≤ -(z.1+z.2) := by have := hz.2; change z.1+z.2 ≤ 0 at this; omega
    have hb : 0 ≤ z.1 := hz.1
    ext <;> simp [weight,Int.toNat_of_nonneg hb]
    omega
variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (LaurentPlane.Ring K) M] [IsScalarTower K (LaurentPlane.Ring K) M]
public abbrev vertexModule (i : Fin 3) : Module (MvPolynomial (Fin 3) K) M :=
  Module.compHom M (vertexPolynomial i).toRingHom
lemma vertexModule_tower (i : Fin 3) :
    letI := vertexModule (K := K) (M := M) i
    IsScalarTower K (MvPolynomial (Fin 3) K) M := by
  let := vertexModule (K := K) (M := M) i
  apply IsScalarTower.of_algebraMap_smul
  intro a m
  change vertexPolynomial i (algebraMap K (MvPolynomial (Fin 3) K) a) • m = a • m
  rw [AlgHom.commutes,IsScalarTower.algebraMap_smul]
public def vertexSubmodule (i : Fin 3) (V : Submodule K M)
    (stable : ∀ z ∈ vertexCone i, ∀ x ∈ V, T (K := K) z • x ∈ V) :
    letI := vertexModule (K := K) (M := M) i
    Submodule (MvPolynomial (Fin 3) K) M := by
  letI := vertexModule (K := K) (M := M) i
  refine { V.toAddSubgroup with smul_mem' := ?_ }
  intro p m hm
  change vertexPolynomial i p • m ∈ V
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq,AlgHom.commutes,IsScalarTower.algebraMap_smul]
    exact V.smul_mem a hm
  | add p q hp hq => simpa only [map_add,add_smul] using V.add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul,vertexPolynomial_X,mul_comm,mul_smul]
    exact stable _ (by simpa using direction_mem i j 1) _ hp
lemma vertexSubmodule_finite (i : Fin 3) (V : Submodule K M)
    (stable : ∀ z ∈ vertexCone i, ∀ x ∈ V, T (K := K) z • x ∈ V)
    {ι : Type*} [Finite ι] (g : ι → M) (hg : ∀ a, g a ∈ V)
    (hgen : V = monomialSpan (K := K) (vertexCone i) g) :
    letI := vertexModule (K := K) (M := M) i
    Module.Finite (MvPolynomial (Fin 3) K) (vertexSubmodule i V stable) := by
  let := vertexModule (K := K) (M := M) i
  let := vertexModule_tower (K := K) (M := M) i
  let W := vertexSubmodule i V stable
  let H := Submodule.span (MvPolynomial (Fin 3) K) (Set.range g)
  have he : W = H := by
    apply le_antisymm
    · intro x hx
      change x ∈ V at hx
      rw [hgen] at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a,z,hz,rfl⟩ := hx
        obtain ⟨p,hp⟩ := vertexPolynomial_monomial (K := K) i z hz
        have hh := H.smul_mem p (Submodule.subset_span (Set.mem_range_self a))
        change vertexPolynomial i p • g a ∈ H at hh
        rwa [hp] at hh
      | zero => exact H.zero_mem
      | add x y hx hy ih ih' => exact H.add_mem ih ih'
      | smul a x hx ih => exact (H.restrictScalars K).smul_mem a ih
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact hg a
  change Module.Finite (MvPolynomial (Fin 3) K) W
  rw [he]
  exact Module.Finite.span_of_finite _ (Set.finite_range g)
end
end MaximalSeshadri.PlaneCech
end
end
section -- MOD 227: OAI.AlgebraicGeometry.Seshadri.Cohomology.FreeVertices
section
namespace MaximalSeshadri.PlaneCech
noncomputable section
open LaurentPlane
variable {K : Type*} [Field K]
public def twistCone (d : ℤ) (i : Fin 3) : Set (ℤ × ℤ) :=
  {z | z - d • weight i ∈ vertexCone i}
public def freeVertex (ι : Type*) (d : ℤ) (i : Fin 3) : Submodule K (ι → LaurentPlane.Ring K) :=
  Submodule.pi Set.univ (fun _ => laurentSupported (twistCone d i))
lemma freeVertex_zero (ι : Type*) (d : ℤ) : freeVertex (K := K) ι d 0 = freeA ι ⊓ freeB ι := by
  have he : twistCone d 0 = coneA ∩ coneB := by
    ext z
    simp [twistCone,weight,vertexCone,coneA,coneB]
  ext m
  simp only [freeVertex,freeA,freeB,he,laurentSupported_inter,Submodule.mem_inf,Submodule.mem_pi]
  aesop
lemma freeVertex_one (ι : Type*) (d : ℤ) : freeVertex (K := K) ι d 1 = freeA ι ⊓ freeC ι d := by
  have he : twistCone d 1 = coneA ∩ coneC d := by
    ext z
    simp [twistCone,weight,vertexCone,coneA,coneC]
    omega
  ext m
  simp only [freeVertex,freeA,freeC,he,laurentSupported_inter,Submodule.mem_inf,Submodule.mem_pi]
  aesop
lemma freeVertex_two (ι : Type*) (d : ℤ) : freeVertex (K := K) ι d 2 = freeB ι ⊓ freeC ι d := by
  have he : twistCone d 2 = coneB ∩ coneC d := by
    ext z
    simp [twistCone,weight,vertexCone,coneB,coneC]
    omega
  ext m
  simp only [freeVertex,freeB,freeC,he,laurentSupported_inter,Submodule.mem_inf,Submodule.mem_pi]
  aesop
lemma freeVertex_stable {ι : Type*} (d : ℤ) (i : Fin 3) (z : ℤ × ℤ) (hz : z ∈ vertexCone i)
    (m : ι → LaurentPlane.Ring K) (hm : m ∈ freeVertex ι d i) :
    T (K := K) z • m ∈ freeVertex ι d i := by
  intro a ha
  apply supported_monomial_mul (twistCone d i) (twistCone d i) z _ (m a) (hm a ha)
  intro w hw
  change z+w-d • weight i ∈ vertexCone i
  rw [add_sub_assoc]
  exact vertexCone_add i hz hw
lemma freeVertex_monomial_generators {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℤ) (i : Fin 3) :
    freeVertex (K := K) ι d i = monomialSpan (K := K) (vertexCone i)
      (fun a : ι => Pi.single a (T (d • weight i))) := by
  let g : ι → (ι → LaurentPlane.Ring K) := fun a => Pi.single a (T (d • weight i))
  have singleton (a : ι) (z : ℤ × ℤ) : T (K := K) z • g a = Pi.single a (T (z+d • weight i)) := by
    ext b
    by_cases hb : b=a
    · subst b
      simp only [Pi.smul_apply,g,Pi.single_eq_same,smul_eq_mul,← T_add]
    · simp [g,Pi.single_eq_of_ne hb]
  apply le_antisymm
  · intro m hm
    let V := monomialSpan (K := K) (vertexCone i) g
    have hc (a : ι) : (m a) • ((Pi.single a (1 : LaurentPlane.Ring K) : ι → LaurentPlane.Ring K)) ∈ V := by
      apply smul_supported_mem V (twistCone d i) _ _ (m a) (hm a (Set.mem_univ a))
      intro z hz
      have hh : T (K := K) (z-d • weight i) • g a = T (K := K) z • (Pi.single a (1 : LaurentPlane.Ring K) : ι → LaurentPlane.Ring K) := by
        rw [singleton,sub_add_cancel]
        ext b
        by_cases hb : b=a
        · subst b; simp
        · simp [Pi.single_eq_of_ne hb]
      rw [← hh]
      exact Submodule.subset_span ⟨a,z-d • weight i,hz,rfl⟩
    have he : ∑ a, (m a) • (Pi.single a (1 : LaurentPlane.Ring K) : ι → LaurentPlane.Ring K) = m := by
      ext b
      simp [Pi.single_apply]
    rw [← he]
    exact V.sum_mem (fun a _ => hc a)
  · apply monomialSpan_le
    · intro a
      apply single_monomial_mem
      change d • weight i - d • weight i ∈ vertexCone i
      simpa using direction_mem i i 0
    · exact freeVertex_stable d i
lemma freeVertex_finite {ι : Type*} [Fintype ι] (d : ℤ) (i : Fin 3) :
    letI := vertexModule (K := K) (M := ι → LaurentPlane.Ring K) i
    Module.Finite (MvPolynomial (Fin 3) K)
      (vertexSubmodule i (freeVertex (K := K) ι d i) (freeVertex_stable d i)) := by
  classical
  apply vertexSubmodule_finite i (freeVertex ι d i) (freeVertex_stable d i)
    (fun index : ι => Pi.single index (T (d • weight i)))
  · intro a
    apply single_monomial_mem
    change d • weight i - d • weight i ∈ vertexCone i
    simpa using direction_mem i i 0
  · exact freeVertex_monomial_generators d i
end
end MaximalSeshadri.PlaneCech
end
end
section -- MOD 228: OAI.AlgebraicGeometry.Seshadri.Cohomology.KernelVertices
section
namespace MaximalSeshadri.PlaneCech
noncomputable section
open LaurentPlane
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
public abbrev kernelVertex (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K)) (d : ℤ) (i : Fin 3) :
    Submodule K N := (freeVertex ι d i).comap (N.subtype.restrictScalars K)
omit [Fintype ι] in
lemma kernelVertex_stable (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K)) (d : ℤ)
    (i : Fin 3) (z : ℤ × ℤ) (hz : z ∈ vertexCone i) (x : N) (hx : x ∈ kernelVertex N d i) :
    T (K := K) z • x ∈ kernelVertex N d i := by
  change T (K := K) z • (x : ι → LaurentPlane.Ring K) ∈ freeVertex ι d i
  exact freeVertex_stable d i z hz (x : ι → LaurentPlane.Ring K) hx
lemma kernelVertex_finite (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K)) (d : ℤ) (i : Fin 3) :
    letI := vertexModule (K := K) (M := N) i
    Module.Finite (MvPolynomial (Fin 3) K)
      (vertexSubmodule i (kernelVertex N d i) (kernelVertex_stable N d i)) := by
  let := vertexModule (K := K) (M := N) i
  let := vertexModule (K := K) (M := ι → LaurentPlane.Ring K) i
  let W := vertexSubmodule i (freeVertex (K := K) ι d i) (freeVertex_stable d i)
  let Q := vertexSubmodule i (kernelVertex N d i) (kernelVertex_stable N d i)
  let : Module.Finite (MvPolynomial (Fin 3) K) W := freeVertex_finite d i
  let f : Q →ₗ[MvPolynomial (Fin 3) K] W :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply Module.Finite.of_injective f
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun t : W => (t : ι → LaurentPlane.Ring K)) h))
lemma kernelVertex_generators (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K)) (d : ℤ) (i : Fin 3) :
    ∃ n : ℕ, ∃ g : Fin n → N, (∀ a, g a ∈ kernelVertex N d i) ∧
      kernelVertex N d i = monomialSpan (K := K) (vertexCone i) g := by
  let := vertexModule (K := K) (M := N) i
  let := vertexModule_tower (K := K) (M := N) i
  let Q := vertexSubmodule i (kernelVertex N d i) (kernelVertex_stable N d i)
  let : Module.Finite (MvPolynomial (Fin 3) K) Q := kernelVertex_finite N d i
  let F : Q →ₗ[K] N := Q.subtype.restrictScalars K
  have he : F.range = kernelVertex N d i := by
    ext x
    exact ⟨fun ⟨y,hy⟩ => hy ▸ y.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  obtain ⟨n,g,hg,hgen⟩ := finite_monomial_generators i id F
    (by rw [he]; exact kernelVertex_stable N d i)
    (by intro j x; change vertexPolynomial (K := K) i (MvPolynomial.X j) • (x : N) = _; rw [vertexPolynomial_X]; rfl)
  exact ⟨n,g,by rwa [he] at hg,by rwa [he] at hgen⟩
end
end MaximalSeshadri.PlaneCech
end
end
section -- MOD 229: OAI.AlgebraicGeometry.Seshadri.Geometry.FreeVertexClearing
section
namespace MaximalSeshadri.PlaneCech
noncomputable section
open LaurentPlane
variable {K : Type*} [Field K]
lemma freeVertex_cross_clearing {ι : Type*} [Fintype ι] (d : ℤ) (i j : Fin 3)
    (m : ι → LaurentPlane.Ring K) (hm : m ∈ freeVertex ι d j) :
    ∃ q : ℕ, T (K := K) (q • (weight j - weight i)) • m ∈ freeVertex ι d i := by
  obtain ⟨n,hn⟩ := support_bound m
  refine ⟨3*n+d.natAbs,fun a ha => ?_⟩
  apply supported_monomial_mul ((m a).coeff.support : Set (ℤ × ℤ)) (twistCone d i)
    ((3*n+d.natAbs) • (weight j-weight i)) _ (m a)
    (supported_of_support (m a) _ (fun w hw => hw))
  intro w hw
  have hbound := hn a w hw
  have hd0 := abs_nonneg d
  have hd1 := neg_abs_le d
  have hd2 := le_abs_self d
  have hj : w ∈ twistCone d j := (Finsupp.mem_supported K (m a).coeff).mp (hm a ha) hw
  fin_cases i <;> fin_cases j <;>
    simp [twistCone,vertexCone,weight,coneA,coneB,coneC] at hj ⊢ <;> omega
lemma freeA_vertex_clearing {ι : Type*} [Fintype ι] (d : ℤ)
    (m : ι → LaurentPlane.Ring K) (hm : m ∈ freeA ι) :
    ∃ q : ℕ, T (K := K) (q • (weight 1-weight 0)) • m ∈ freeVertex ι d 0 := by
  obtain ⟨n,hn⟩ := support_bound m
  refine ⟨n,fun a ha => ?_⟩
  apply supported_monomial_mul ((m a).coeff.support : Set (ℤ × ℤ)) (twistCone d 0)
    (n • (weight 1-weight 0)) _ (m a) (supported_of_support (m a) _ (fun w hw => hw))
  intro w hw
  have hb := hn a w hw
  have hj : w ∈ coneA := (Finsupp.mem_supported K (m a).coeff).mp (hm a ha) hw
  simp [twistCone,vertexCone,weight,coneA,coneB] at hj ⊢
  omega
lemma freeB_vertex_clearing {ι : Type*} [Fintype ι] (d : ℤ)
    (m : ι → LaurentPlane.Ring K) (hm : m ∈ freeB ι) :
    ∃ q : ℕ, T (K := K) (q • (weight 2-weight 0)) • m ∈ freeVertex ι d 0 := by
  obtain ⟨n,hn⟩ := support_bound m
  refine ⟨n,fun a ha => ?_⟩
  apply supported_monomial_mul ((m a).coeff.support : Set (ℤ × ℤ)) (twistCone d 0)
    (n • (weight 2-weight 0)) _ (m a) (supported_of_support (m a) _ (fun w hw => hw))
  intro w hw
  have hb := hn a w hw
  have hj : w ∈ coneB := (Finsupp.mem_supported K (m a).coeff).mp (hm a ha) hw
  simp [twistCone,vertexCone,weight,coneA,coneB] at hj ⊢
  omega
lemma freeC_vertex_clearing {ι : Type*} [Fintype ι] (d : ℤ)
    (m : ι → LaurentPlane.Ring K) (hm : m ∈ freeC ι d) :
    ∃ q : ℕ, T (K := K) (q • (weight 2-weight 1)) • m ∈ freeVertex ι d 1 := by
  obtain ⟨n,hn⟩ := support_bound m
  refine ⟨n,fun a ha => ?_⟩
  apply supported_monomial_mul ((m a).coeff.support : Set (ℤ × ℤ)) (twistCone d 1)
    (n • (weight 2-weight 1)) _ (m a) (supported_of_support (m a) _ (fun w hw => hw))
  intro w hw
  have hb := hn a w hw
  have hj : w ∈ coneC d := (Finsupp.mem_supported K (m a).coeff).mp (hm a ha) hw
  simp [twistCone,vertexCone,weight,coneA,coneC] at hj ⊢
  omega
end
end MaximalSeshadri.PlaneCech
end
end
section -- MOD 230: OAI.AlgebraicGeometry.Seshadri.Cohomology.KernelH1
section
namespace MaximalSeshadri.PlaneCech
noncomputable section
open LaurentPlane
variable {K : Type*} [Field K] {ι : Type*}
public abbrev kernelA (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K)) : Submodule K N :=
  (freeA ι).comap (N.subtype.restrictScalars K)
public abbrev kernelB (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K)) : Submodule K N :=
  (freeB ι).comap (N.subtype.restrictScalars K)
public abbrev kernelC (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K)) (d : ℤ) : Submodule K N :=
  (freeC ι d).comap (N.subtype.restrictScalars K)
lemma kernelA_stable (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K))
    (z : ℤ × ℤ) (hz : z ∈ coneA) (x : N) (hx : x ∈ kernelA N) :
    T (K := K) z • x ∈ kernelA N := by
  change T (K := K) z • (x : ι → LaurentPlane.Ring K) ∈ freeA ι
  exact freeA_stable z hz (x : ι → LaurentPlane.Ring K) hx
lemma kernelB_stable (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K))
    (z : ℤ × ℤ) (hz : z ∈ coneB) (x : N) (hx : x ∈ kernelB N) :
    T (K := K) z • x ∈ kernelB N := by
  change T (K := K) z • (x : ι → LaurentPlane.Ring K) ∈ freeB ι
  exact freeB_stable z hz (x : ι → LaurentPlane.Ring K) hx
lemma kernelC_stable (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K)) (d : ℤ)
    (z : ℤ × ℤ) (hz : z ∈ coneC 0) (x : N) (hx : x ∈ kernelC N d) :
    T (K := K) z • x ∈ kernelC N d := by
  change T (K := K) z • (x : ι → LaurentPlane.Ring K) ∈ freeC ι d
  exact freeC_stable d z hz (x : ι → LaurentPlane.Ring K) hx
lemma kernelVertex_zero (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K)) (d : ℤ) :
    kernelVertex N d 0 = kernelA N ⊓ kernelB N := by
  simp only [kernelVertex,freeVertex_zero,Submodule.comap_inf]
lemma kernelVertex_one (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K)) (d : ℤ) :
    kernelVertex N d 1 = kernelA N ⊓ kernelC N d := by
  simp only [kernelVertex,freeVertex_one,Submodule.comap_inf]
lemma kernelVertex_two (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K)) (d : ℤ) :
    kernelVertex N d 2 = kernelB N ⊓ kernelC N d := by
  simp only [kernelVertex,freeVertex_two,Submodule.comap_inf]
lemma kernel_boundaries (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K)) (d : ℤ) :
    vertexBoundaries (kernelA N) (kernelB N) (kernelC N d) (kernelVertex N d) =
      fullBoundaries (K := K) (kernelA N) (kernelB N) (kernelC N d) := by
  simp only [vertexBoundaries,boundaries,kernelVertex_zero,kernelVertex_one,kernelVertex_two,
    Submodule.comap_subtype_self,Submodule.map_top,fullBoundaries]
local instance kernelCyclesAddCommGroup
    (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K)) (d : ℤ) :
    AddCommGroup (cycles (kernelA N) (kernelB N) (kernelC N d)) := by
  let group := Submodule.addCommGroup (R := K)
    (M := (kernelA N) × (kernelB N) × (kernelC N d))
    (cycles (kernelA N) (kernelB N) (kernelC N d))
  exact group
local instance kernelCyclesModule
    (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K)) (d : ℤ) :
    Module K (cycles (kernelA N) (kernelB N) (kernelC N d)) := by
  let moduleStructure := Submodule.module (R := K)
    (M := (kernelA N) × (kernelB N) × (kernelC N d))
    (cycles (kernelA N) (kernelB N) (kernelC N d))
  exact moduleStructure
local instance kernelCyclesHasQuotient
    (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K)) (d : ℤ) :
    HasQuotient (cycles (kernelA N) (kernelB N) (kernelC N d))
      (Submodule K (cycles (kernelA N) (kernelB N) (kernelC N d))) :=
  Submodule.hasQuotient (R := K) (M := cycles (kernelA N) (kernelB N) (kernelC N d))
variable [Fintype ι]
theorem kernel_H1_finite (N : Submodule (LaurentPlane.Ring K) (ι → LaurentPlane.Ring K)) (d : ℤ) :
    Module.Finite K ((cycles (K := K) (kernelA N) (kernelB N) (kernelC N d)) ⧸
      fullBoundaries (K := K) (kernelA N) (kernelB N) (kernelC N d)) := by
  choose n g hg hgen using kernelVertex_generators N d
  have incA : kernelVertex N d 0 ≤ kernelA N := by rw [kernelVertex_zero]; exact inf_le_left
  have incB : kernelVertex N d 0 ≤ kernelB N := by rw [kernelVertex_zero]; exact inf_le_right
  have incC : kernelVertex N d 1 ≤ kernelC N d := by rw [kernelVertex_one]; exact inf_le_right
  rw [← kernel_boundaries N d]
  apply toric_H1_finite (kernelVertex N d) (kernelVertex_stable N d) g hg
  · intro i j x hx
    exact freeVertex_cross_clearing d i j (x : ι → LaurentPlane.Ring K) hx
  · exact kernelA_stable N
  · exact kernelB_stable N
  · exact kernelC_stable N d
  · exact incA
  · exact incB
  · exact incC
  · apply localized_span (vertexCone 0) coneA (g 0) (kernelA N) (fun a => incA (hg 0 a))
      (kernelA_stable N)
    intro x hx
    obtain ⟨q,hq⟩ := freeA_vertex_clearing d (x : ι → LaurentPlane.Ring K) hx
    refine ⟨q • (weight 1-weight 0),?_,?_⟩
    · rw [← hgen 0]; exact hq
    · intro w hw
      simp [vertexCone,coneA,weight] at hw ⊢
      exact hw.1
  · apply localized_span (vertexCone 0) coneB (g 0) (kernelB N) (fun a => incB (hg 0 a))
      (kernelB_stable N)
    intro x hx
    obtain ⟨q,hq⟩ := freeB_vertex_clearing d (x : ι → LaurentPlane.Ring K) hx
    refine ⟨q • (weight 2-weight 0),?_,?_⟩
    · rw [← hgen 0]; exact hq
    · intro w hw
      simp [vertexCone,coneB,weight] at hw ⊢
      exact hw.2
  · apply localized_span (vertexCone 1) (coneC 0) (g 1) (kernelC N d) (fun a => incC (hg 1 a))
      (kernelC_stable N d)
    intro x hx
    obtain ⟨q,hq⟩ := freeC_vertex_clearing d (x : ι → LaurentPlane.Ring K) hx
    refine ⟨q • (weight 2-weight 1),?_,?_⟩
    · rw [← hgen 1]; exact hq
    · intro w hw
      simp [vertexCone,coneC,weight] at hw ⊢
      omega
end
end MaximalSeshadri.PlaneCech
end
end
section -- MOD 231: OAI.AlgebraicGeometry.Seshadri.Cohomology.ToricVertexPresentation
section
namespace MaximalSeshadri.PlaneCech
noncomputable section
open LaurentPlane
variable {K M : Type*} [Field K] [AddCommGroup M]
  [Module K M] [Module (LaurentPlane.Ring K) M] [IsScalarTower K (LaurentPlane.Ring K) M]
lemma freeMap_vertex {ι : Type*} [Fintype ι]
    (V : Fin 3 → Submodule K M)
    (stable : ∀ i z, z ∈ vertexCone i → ∀ x ∈ V i, T (K := K) z • x ∈ V i)
    (n : ℕ) (e : ι → M) (he : ∀ a, StandardGenerator V n (e a))
    (i : Fin 3) (x : ι → LaurentPlane.Ring K) (hx : x ∈ freeVertex ι (-(n : ℤ)) i) :
    freeMap (K := K) e x ∈ V i := by
  apply freeMap_supported e (twistCone (-(n : ℤ)) i) (V i)
  · intro a z hz
    have hcone : z + n • weight i ∈ vertexCone i := by
      simpa [twistCone] using hz
    have h := stable i (z + n • weight i) hcone _ (he a i)
    rw [← mul_smul,← T_add,add_neg_cancel_right] at h
    exact h
  · exact fun a => hx a (Set.mem_univ a)
theorem toric_free_presentation
    (V : Fin 3 → Submodule K M)
    (stable : ∀ i z, z ∈ vertexCone i → ∀ x ∈ V i, T (K := K) z • x ∈ V i)
    {ι : Fin 3 → Type*} [∀ i, Fintype (ι i)] (g : ∀ i, ι i → M)
    (hg : ∀ i a, g i a ∈ V i)
    (hgen : ∀ i, V i = monomialSpan (K := K) (vertexCone i) (g i))
    (clear : ∀ i j (x : M), x ∈ V j →
      ∃ d : ℕ, T (K := K) (d • (weight j-weight i)) • x ∈ V i) :
    ∃ n : ℕ, ∃ e : (Σ i, ι i) → M,
      (∀ i x, x ∈ freeVertex (K := K) (Σ i, ι i) (-(n : ℤ)) i → freeMap (K := K) e x ∈ V i) ∧
      ∀ i x, x ∈ V i → ∃ y ∈ freeVertex (K := K) (Σ i, ι i) (-(n : ℤ)) i, freeMap (K := K) e y = x := by
  classical
  obtain ⟨n,hn⟩ := exists_standard_generators V stable g hg clear
  let e : (Σ i, ι i) → M := fun a => T (K := K) (n • weight a.1) • g a.1 a.2
  have he (a : Σ i, ι i) : StandardGenerator V n (e a) := hn a.1 a.2
  refine ⟨n,e,freeMap_vertex V stable n e he,?_⟩
  intro i x hx
  have hs : V i ≤ (freeVertex (K := K) (Σ i, ι i) (-(n : ℤ)) i).map
      ((freeMap (K := K) e).restrictScalars K) := by
    rw [hgen i]
    change Submodule.span K _ ≤ _
    apply Submodule.span_le.mpr
    rintro _ ⟨a,z,hz,rfl⟩
    refine Submodule.mem_map.mpr
      ⟨Pi.single (⟨i,a⟩ : Σ vertex, ι vertex) (T (z-n • weight i)),?_,?_⟩
    · apply single_monomial_mem
      change z-n • weight i - (-(n : ℤ)) • weight i ∈ vertexCone i
      simpa using hz
    · rw [LinearMap.restrictScalars_apply,freeMap_single]
      change T (K := K) (z-n • weight i) • (T (n • weight i) • g i a) = _
      rw [← mul_smul,← T_add,sub_add_cancel]
  exact Submodule.mem_map.mp (hs hx)
end
end MaximalSeshadri.PlaneCech
end
end
section -- MOD 232: OAI.AlgebraicGeometry.Seshadri.Cohomology.ToricH0
section
namespace MaximalSeshadri.PlaneCech
noncomputable section
open LaurentPlane
variable {K M : Type*} [Field K] [AddCommGroup M]
  [Module K M] [Module (LaurentPlane.Ring K) M] [IsScalarTower K (LaurentPlane.Ring K) M]
theorem toric_H0_finite (V : Fin 3 → Submodule K M)
    (stable : ∀ i z, z ∈ vertexCone i → ∀ x ∈ V i, T (K := K) z • x ∈ V i)
    {ι : Fin 3 → Type*} [∀ i, Fintype (ι i)] (g : ∀ i, ι i → M)
    (hg : ∀ i a, g i a ∈ V i)
    (hgen : ∀ i, V i = monomialSpan (K := K) (vertexCone i) (g i))
    (clear : ∀ i j (x : M), x ∈ V j →
      ∃ d : ℕ, T (K := K) (d • (weight j-weight i)) • x ∈ V i) :
    Module.Finite K ↥((V 0 ⊓ V 1) ⊓ V 2) := by
  classical
  obtain ⟨n,e,hv,hs⟩ := toric_free_presentation V stable g hg hgen clear
  let N := (freeMap (K := K) e).ker
  let := free_H0_finite (K := K) (Σ i, ι i) (-(n : ℤ))
  let f := (freeMap (K := K) e).restrictScalars K
  let NA := (freeA (K := K) (Σ i, ι i)).comap f.ker.subtype
  let NB := (freeB (K := K) (Σ i, ι i)).comap f.ker.subtype
  let NC := (freeC (K := K) (Σ i, ι i) (-(n : ℤ))).comap f.ker.subtype
  let : AddCommGroup (cycles NA NB NC) := by
    let group := Submodule.addCommGroup (R := K) (M := NA × NB × NC) (cycles NA NB NC)
    exact group
  let : Module K (cycles NA NB NC) := by
    let moduleStructure := Submodule.module (R := K) (M := NA × NB × NC) (cycles NA NB NC)
    exact moduleStructure
  let : Module.Finite K (@HasQuotient.Quotient _ _
      (Submodule.hasQuotient (R := K) (M := cycles NA NB NC))
      (fullBoundaries NA NB NC)) :=
    kernel_H1_finite N (-(n : ℤ))
  apply finite_H0_of_presentation f
    (freeA _) (freeB _) (freeC _ (-(n : ℤ))) V
  · intro x hx
    exact hv 0 x (by rwa [freeVertex_zero])
  · intro x hx
    exact hv 1 x (by rwa [freeVertex_one])
  · intro x hx
    exact hv 2 x (by rwa [freeVertex_two])
  · intro x hx
    obtain ⟨y,hy,he⟩ := hs 0 x hx
    exact ⟨y,by rwa [freeVertex_zero] at hy,he⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := hs 1 x hx
    exact ⟨y,by rwa [freeVertex_one] at hy,he⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := hs 2 x hx
    exact ⟨y,by rwa [freeVertex_two] at hy,he⟩
end
end MaximalSeshadri.PlaneCech
end
end
section -- MOD 233: OAI.AlgebraicGeometry.Seshadri.Cohomology.PlaneH0Finite
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Geometry MaximalSeshadri.Geometry.BaseSections MaximalSeshadri.Frames
open MaximalSeshadri.LaurentPlane MaximalSeshadri.PlaneCech
variable {K : Type} [Field K] {X : Scheme.{0}} {M : X.Modules}
theorem finite_plane_H0 (k : K →+* Γ(X,⊤))
    (s : Fin 3 → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (L : LineBundle X) :
    Module.Finite K ↥((planeVertex k s L 0 ⊓ planeVertex k s L 1) ⊓ planeVertex k s L 2) := by
  classical
  let W := planeTriple s
  let := laurentModule (W.ι.appTop.hom.comp k) (planeX s) (planeY s) (L.sheaf.restrict W.ι)
  let := laurentTower (W.ι.appTop.hom.comp k) (planeX s) (planeY s) (L.sheaf.restrict W.ι)
  choose d g hgen using fun i => planeVertex_finite_generators k s hs L i
  exact toric_H0_finite (planeVertex k s L) (planeVertex_stable k s L) g
    (fun i => (hgen i).1) (fun i => (hgen i).2)
    (planeVertex_cross_clearing k s (fun i => (finite_sectionsMorphism_chart k s hs i).1) L)
end
end MaximalSeshadri.Projective
end
end
section -- MOD 234: OAI.AlgebraicGeometry.Seshadri.Geometry.SurfaceDenseProjection
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Geometry MaximalSeshadri.Frames
noncomputable local instance {σ K : Type*} [CommRing K] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
variable {K σ : Type} [Field K] [Infinite K] [Fintype σ] {X : Scheme}
theorem surface_three_sections_through [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 2 p]
    (L : LineBundle X) (s : σ → (O X ⟶ L.sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s hs)] :
    ∀ x : X, ∃ v : Fin 3 → (σ → K),
      (⨆ i, SectionOpens.isoOpen (sectionCombination (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s (v i))) = ⊤ ∧
      ∀ i, x ∈ SectionOpens.isoOpen (sectionCombination (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s (v i)) := by
  classical
  let k := p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  intro x
  obtain ⟨v₀,hv₀⟩ := exists_section_avoiding k s hs (fun _ : Unit => x)
  have hne : sectionCombination k s v₀ ≠ 0 :=
    section_ne_zero_of_mem_isoOpen L _ x (hv₀ ())
  let I := sectionIdeal k s hs v₀
  let U₀ := SectionOpens.isoOpen (sectionCombination k s v₀)
  have hsupport : (I.support : Set X) = (U₀ : Set X)ᶜ := sectionIdeal_support_eq k s hs v₀
  have hbase : sectionsMorphism k s hs ≫ projectiveToSpec = p := by
    change _ ≫ projectiveBase = p
    rw [sectionsMorphism_over, toSpec_scalarMap]
  have hd : topologicalKrullDim I.subscheme ≤ 1 :=
    sectionIdeal_dimension_le_one p (sectionsMorphism k s hs) hbase L k s hs v₀ hne
  let : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  let : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
  let : IsNoetherian I.subscheme := {}
  obtain ⟨T,hT,hdetect⟩ := exists_finite_test_set_of_dimension_one I.subscheme hd
  let : Finite T := hT.to_subtype
  obtain ⟨v₁,hv₁⟩ := exists_section_avoiding k s hs (fun z : Option T => z.elim x (fun z => I.subschemeι z.1))
  let U₁ := SectionOpens.isoOpen (sectionCombination k s v₁)
  have hfin : ((I.subschemeι ⁻¹ᵁ U₁ : I.subscheme.Opens) : Set I.subscheme)ᶜ.Finite := by
    apply hdetect _ (I.subschemeι ⁻¹ᵁ U₁).isOpen
    intro z hz
    exact hv₁ (some ⟨z,hz⟩)
  let Z : Set X := I.subschemeι '' (((I.subschemeι ⁻¹ᵁ U₁ : I.subscheme.Opens) : Set I.subscheme)ᶜ)
  have hZ : Z.Finite := hfin.image _
  let : Finite Z := hZ.to_subtype
  obtain ⟨v₂,hv₂⟩ := exists_section_avoiding k s hs (fun z : Option Z => z.elim x Subtype.val)
  refine ⟨![v₀,v₁,v₂], ?_, ?_⟩
  swap
  · intro i
    fin_cases i
    · exact hv₀ ()
    · exact hv₁ none
    · exact hv₂ none
  apply top_unique
  intro y hy
  apply Opens.mem_iSup.mpr
  by_cases hy₀ : y ∈ U₀
  · exact ⟨0,hy₀⟩
  by_cases hy₁ : y ∈ U₁
  · exact ⟨1,hy₁⟩
  have hyI : y ∈ I.support := by
    change y ∈ (I.support : Set X)
    rw [hsupport]
    exact hy₀
  obtain ⟨z,hz⟩ := (I.range_subschemeι ▸ hyI : y ∈ Set.range I.subschemeι)
  have hyZ : y ∈ Z := ⟨z, by change I.subschemeι z ∉ U₁; rwa [hz], hz⟩
  exact ⟨2,hv₂ (some ⟨y,hyZ⟩)⟩
theorem surface_finite_projection_through [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p] [SmoothOfRelativeDimension 2 p]
    (L : LineBundle X) (s : σ → (O X ⟶ L.sheaf))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism
      (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s hs)] :
    ∀ x : X, ∃ t : Fin 3 → (O X ⟶ L.sheaf), ∃ ht : (⨆ i, SectionOpens.isoOpen (t i)) = ⊤,
      IsFinite (sectionsMorphism
        (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) t ht) ∧ ∀ i, x ∈ SectionOpens.isoOpen (t i) := by
  intro x
  let k := p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  obtain ⟨v,hv,hx⟩ := surface_three_sections_through p L s hs x
  let t : Fin 3 → (O X ⟶ L.sheaf) := fun i => sectionCombination k s (v i)
  have ht : (⨆ i, SectionOpens.isoOpen (t i)) = ⊤ := hv
  refine ⟨t,ht,?_,hx⟩
  let f := sectionsMorphism k t ht
  let : IsProper (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom k)) := by
    dsimp only [k]
    rw [toSpec_scalarMap]
    infer_instance
  let : IsProper f := sectionsMorphism_proper k t ht
  let : IsAffineHom f := by
    apply isAffineHom_of_forall_exists_isAffineOpen
    intro y
    have hy : y ∈ ⨆ i : Fin 3, Proj.basicOpen (PolyGrade K (Fin 3)) (MvPolynomial.X i) := by
      rw [projective_coordinate_cover]
      trivial
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hy
    refine ⟨Proj.basicOpen (PolyGrade K (Fin 3)) (MvPolynomial.X i),hi,
      Proj.isAffineOpen_basicOpen _ _ (poly_X_mem i) (by decide),?_⟩
    rw [show f = sectionsMorphism k t ht from rfl, sectionsMorphism_preimage]
    dsimp only [t]
    rw [← sectionsMorphism_hyperplane _ s hs]
    exact (Proj.isAffineOpen_basicOpen (PolyGrade K σ) _
      (linearEquation_homogeneous (v i)) (by decide)).preimage _
  exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance,inferInstance⟩
end
end MaximalSeshadri.Projective
end
end
section -- MOD 235: OAI.AlgebraicGeometry.Seshadri.Cohomology.SurfaceH0Finite
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Projective MaximalSeshadri.Frames BaseSections
variable {K : Type} [Field K] {X : Scheme.{0}} {M : X.Modules}
lemma global_plane_vertex (k : K →+* Γ(X,⊤)) (s : Fin 3 → (O X ⟶ M))
    (L : LineBundle X) (m : Sections k L.sheaf ⊤) (i : Fin 3) :
    (chartTop k L.sheaf (planeTriple s)).symm
      (res k L.sheaf (show planeTriple s ≤ ⊤ from le_top) m) ∈ planeVertex k s L i := by
  refine ⟨(chartTop k L.sheaf (SectionOpens.isoOpen (s i))).symm
    (res k L.sheaf (show SectionOpens.isoOpen (s i) ≤ ⊤ from le_top) m),?_⟩
  apply (chartTop k L.sheaf (planeTriple s)).injective
  rw [chartTop_nested,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,res_comp]
public def globalPlaneIntersection (k : K →+* Γ(X,⊤)) (s : Fin 3 → (O X ⟶ M)) (L : LineBundle X) :
    Sections k L.sheaf ⊤ →ₗ[K]
      ↥((planeVertex k s L 0 ⊓ planeVertex k s L 1) ⊓ planeVertex k s L 2) :=
  (((chartTop k L.sheaf (planeTriple s)).symm.toLinearMap).comp
    (res k L.sheaf (show planeTriple s ≤ ⊤ from le_top))).codRestrict _
      (fun m => ⟨⟨global_plane_vertex k s L m 0,global_plane_vertex k s L m 1⟩,
        global_plane_vertex k s L m 2⟩)
lemma globalPlaneIntersection_injective [IsIntegral X]
    (k : K →+* Γ(X,⊤)) (s : Fin 3 → (O X ⟶ M)) (L : LineBundle X)
    [Nonempty (planeTriple s)] : Function.Injective (globalPlaneIntersection k s L) := by
  intro x y he
  apply L.restriction_injective (homOfLE (show planeTriple s ≤ ⊤ from le_top))
  exact (chartTop k L.sheaf (planeTriple s)).symm.injective (congrArg Subtype.val he)
theorem finite_projection_H0_finite [IsIntegral X]
    (k : K →+* Γ(X,⊤)) (s : Fin 3 → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] [Nonempty (planeTriple s)] (L : LineBundle X) :
    letI := Module.compHom (cohomology L.sheaf 0) k
    Module.Finite K (cohomology L.sheaf 0) := by
  let := Module.compHom (cohomology L.sheaf 0) k
  let : Module.Finite K
      ↥((planeVertex k s L 0 ⊓ planeVertex k s L 1) ⊓ planeVertex k s L 2) :=
    finite_plane_H0 k s hs L
  let : Module.Finite K (Sections k L.sheaf ⊤) :=
    Module.Finite.of_injective (globalPlaneIntersection k s L) (globalPlaneIntersection_injective k s L)
  exact Module.Finite.equiv (cohomologyZero k L.sheaf).symm
theorem Surface.H0_finite (S : Surface) (A : LineBundle S.scheme) (hA : A.IsAmple)
    (L : LineBundle S.scheme) :
    letI := Module.compHom (cohomology L.sheaf 0) (baseScalars S.structureMap)
    Module.Finite ℂ (cohomology L.sheaf 0) := by
  obtain ⟨n,hn,σ,hσ,t,ht,hclosed⟩ := S.ample_embedding A hA
  let x : S.scheme := Classical.choice inferInstance
  obtain ⟨s,hs,hf,hx⟩ := @surface_finite_projection_through ℂ σ _ _ hσ S.scheme _ _
    S.structureMap _ _ (A.pow n) t ht hclosed x
  let : IsFinite (sectionsMorphism (baseScalars S.structureMap) s hs) := hf
  let : Nonempty (planeTriple s) := ⟨⟨x,⟨⟨hx 1,hx 0⟩,⟨hx 2,hx 0⟩⟩⟩⟩
  exact finite_projection_H0_finite (baseScalars S.structureMap) s hs L
end
end MaximalSeshadri.Geometry
end
end
section -- MOD 236: OAI.AlgebraicGeometry.Seshadri.Cohomology.PlanePairToric
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Geometry MaximalSeshadri.Geometry.BaseSections MaximalSeshadri.Frames
open MaximalSeshadri.LaurentPlane MaximalSeshadri.PlaneCech
variable {K : Type} [Field K] {X : Scheme.{0}} {M : X.Modules}
public abbrev planePair (k : K →+* Γ(X,⊤)) (s : Fin 3 → (O X ⟶ M)) (L : LineBundle X) (i j : Fin 3) :=
  (chartRes k L.sheaf (le_inf (planeTriple_le s i) (planeTriple_le s j))).range
lemma planeVertex_le_pair (k : K →+* Γ(X,⊤)) (s : Fin 3 → (O X ⟶ M)) (L : LineBundle X) (i j : Fin 3) :
    planeVertex k s L i ≤ planePair k s L i j :=
  chartRes_range_le k L.sheaf (le_inf (planeTriple_le s i) (planeTriple_le s j)) inf_le_left
lemma planeVertex_le_pair_right (k : K →+* Γ(X,⊤)) (s : Fin 3 → (O X ⟶ M)) (L : LineBundle X) (i j : Fin 3) :
    planeVertex k s L j ≤ planePair k s L i j :=
  chartRes_range_le k L.sheaf (le_inf (planeTriple_le s i) (planeTriple_le s j)) inf_le_right
lemma planePair_clearing (k : K →+* Γ(X,⊤))
    (s : Fin 3 → (O X ⟶ M)) (haff : ∀ i, IsAffineOpen (SectionOpens.isoOpen (s i)))
    (L : LineBundle X) :
    letI := laurentModule ((planeTriple s).ι.appTop.hom.comp k) (planeX s) (planeY s)
      (L.sheaf.restrict (planeTriple s).ι)
    ∀ i j x, x ∈ planePair k s L i j →
      ∃ d : ℕ, T (K := K) (d • (weight j-weight i)) • x ∈ planeVertex k s L i := by
  let := laurentModule ((planeTriple s).ι.appTop.hom.comp k) (planeX s) (planeY s)
    (L.sheaf.restrict (planeTriple s).ι)
  intro i j x hx
  let U := SectionOpens.isoOpen (s i)
  let V := U ⊓ SectionOpens.isoOpen (s j)
  let : IsAffine U.toScheme := haff i
  have hbasic : (X.homOfLE (show U ⊓ V ≤ U from inf_le_left)).opensRange =
      U.toScheme.basicOpen (ratioOn s i j U le_rfl) := by
    apply pairRestriction_basic s i j U (U ⊓ V) le_rfl inf_le_left
    simp only [V,← inf_assoc,inf_idem]
  obtain ⟨d,hd⟩ := chartRes_cross_clearing k L.sheaf U V (planeTriple s)
    (planeTriple_le s i) (le_inf (planeTriple_le s i) (planeTriple_le s j))
    (ratioOn s i j U le_rfl) hbasic x hx
  refine ⟨d,?_⟩
  rw [plane_ratio_weight_restrict k s i j U le_rfl (planeTriple_le s i),← map_pow,← T_nsmul] at hd
  exact hd
lemma planePair_stable01 (k : K →+* Γ(X,⊤)) (s : Fin 3 → (O X ⟶ M)) (L : LineBundle X) :
    letI := laurentModule ((planeTriple s).ι.appTop.hom.comp k) (planeX s) (planeY s)
      (L.sheaf.restrict (planeTriple s).ι)
    ∀ z ∈ coneA, ∀ x ∈ planePair k s L 0 1, T (K := K) z • x ∈ planePair k s L 0 1 := by
  let := laurentModule ((planeTriple s).ι.appTop.hom.comp k) (planeX s) (planeY s)
    (L.sheaf.restrict (planeTriple s).ι)
  intro z hz
  apply chartMap_monomial_mem _ _ _ _ _ _ (planeX s) (planeY s) z
  let U := SectionOpens.isoOpen (s 0) ⊓ SectionOpens.isoOpen (s 1)
  let h := le_inf (planeTriple_le s 0) (planeTriple_le s 1)
  let f := X.homOfLE h
  let u := ratioUnitOn s 0 1 U inf_le_left inf_le_right
  let v := ratioOn s 0 2 U inf_le_left
  refine ⟨↑(u ^ z.1) * v ^ z.2.toNat,?_⟩
  apply lift_cone_left _ (planeX s) (planeY s) f.appTop.hom u v _ _ z hz
  · exact ratioUnitOn_restrict s 0 1 inf_le_left inf_le_right h
  · rw [show f.appTop v = ratioOn s 0 2 (planeTriple s) (planeTriple_le s 0) from
      ratioOn_restrict s 0 2 inf_le_left h]
    exact (ratioUnitOn_val s 0 2 _ _ _).symm
lemma planePair_stable02 (k : K →+* Γ(X,⊤)) (s : Fin 3 → (O X ⟶ M)) (L : LineBundle X) :
    letI := laurentModule ((planeTriple s).ι.appTop.hom.comp k) (planeX s) (planeY s)
      (L.sheaf.restrict (planeTriple s).ι)
    ∀ z ∈ coneB, ∀ x ∈ planePair k s L 0 2, T (K := K) z • x ∈ planePair k s L 0 2 := by
  let := laurentModule ((planeTriple s).ι.appTop.hom.comp k) (planeX s) (planeY s)
    (L.sheaf.restrict (planeTriple s).ι)
  intro z hz
  apply chartMap_monomial_mem _ _ _ _ _ _ (planeX s) (planeY s) z
  let U := SectionOpens.isoOpen (s 0) ⊓ SectionOpens.isoOpen (s 2)
  let h := le_inf (planeTriple_le s 0) (planeTriple_le s 2)
  let f := X.homOfLE h
  let u := ratioOn s 0 1 U inf_le_left
  let v := ratioUnitOn s 0 2 U inf_le_left inf_le_right
  refine ⟨u ^ z.1.toNat * ↑(v ^ z.2),?_⟩
  apply lift_cone_right _ (planeX s) (planeY s) f.appTop.hom u v _ _ z hz
  · rw [show f.appTop u = ratioOn s 0 1 (planeTriple s) (planeTriple_le s 0) from
      ratioOn_restrict s 0 1 inf_le_left h]
    exact (ratioUnitOn_val s 0 1 _ _ _).symm
  · exact ratioUnitOn_restrict s 0 2 inf_le_left inf_le_right h
lemma planePair_stable12 (k : K →+* Γ(X,⊤)) (s : Fin 3 → (O X ⟶ M)) (L : LineBundle X) :
    letI := laurentModule ((planeTriple s).ι.appTop.hom.comp k) (planeX s) (planeY s)
      (L.sheaf.restrict (planeTriple s).ι)
    ∀ z ∈ coneC 0, ∀ x ∈ planePair k s L 1 2, T (K := K) z • x ∈ planePair k s L 1 2 := by
  let := laurentModule ((planeTriple s).ι.appTop.hom.comp k) (planeX s) (planeY s)
    (L.sheaf.restrict (planeTriple s).ι)
  intro z hz
  apply chartMap_monomial_mem _ _ _ _ _ _ (planeX s) (planeY s) z
  let U := SectionOpens.isoOpen (s 1) ⊓ SectionOpens.isoOpen (s 2)
  let h := le_inf (planeTriple_le s 1) (planeTriple_le s 2)
  let f := X.homOfLE h
  let u := ratioUnitOn s 2 1 U inf_le_right inf_le_left
  let v := ratioOn s 2 0 U inf_le_right
  refine ⟨↑(u ^ z.1) * v ^ (-(z.1 + z.2)).toNat,?_⟩
  apply lift_cone_top _ (planeX s) (planeY s) f.appTop.hom u v _ _ z hz
  · rw [show Units.map f.appTop.hom u = ratioUnitOn s 2 1 (planeTriple s)
      (planeTriple_le s 2) (planeTriple_le s 1) from ratioUnitOn_restrict s 2 1 inf_le_right inf_le_left h]
    exact planeThird_unit s
  · rw [show f.appTop v = ratioOn s 2 0 (planeTriple s) (planeTriple_le s 2) from
      ratioOn_restrict s 2 0 inf_le_right h]
    rw [← ratioUnitOn_val s 2 0 (planeTriple s) (planeTriple_le s 2) (planeTriple_le s 0),ratioUnitOn_symm]
    rfl
end
end MaximalSeshadri.Projective
end
end
section -- MOD 237: OAI.AlgebraicGeometry.Seshadri.Cohomology.PlaneH1Finite
section
namespace MaximalSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MaximalSeshadri.Geometry MaximalSeshadri.Geometry.BaseSections MaximalSeshadri.Frames
open MaximalSeshadri.LaurentPlane MaximalSeshadri.PlaneCech
variable {K : Type} [Field K] {X : Scheme.{0}} {M : X.Modules}
theorem finite_plane_H1 (k : K →+* Γ(X,⊤))
    (s : Fin 3 → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsFinite (sectionsMorphism k s hs)] (L : LineBundle X) :
    Module.Finite K ((cycles (planePair k s L 0 1) (planePair k s L 0 2) (planePair k s L 1 2)) ⧸
      vertexBoundaries (planePair k s L 0 1) (planePair k s L 0 2) (planePair k s L 1 2)
        (planeVertex k s L)) := by
  classical
  let W := planeTriple s
  let := laurentModule (W.ι.appTop.hom.comp k) (planeX s) (planeY s) (L.sheaf.restrict W.ι)
  let := laurentTower (W.ι.appTop.hom.comp k) (planeX s) (planeY s) (L.sheaf.restrict W.ι)
  have haff i := (finite_sectionsMorphism_chart k s hs i).1
  choose d g hgen using fun i => planeVertex_finite_generators k s hs L i
  have genA : planePair k s L 0 1 = monomialSpan (K := K) coneA (g 0) := by
    apply localized_span (vertexCone 0) coneA (g 0) _
      (fun a => planeVertex_le_pair k s L 0 1 ((hgen 0).1 a)) (planePair_stable01 k s L)
    intro x hx
    obtain ⟨n,hn⟩ := planePair_clearing k s haff L 0 1 x hx
    refine ⟨n • (weight 1-weight 0),?_,?_⟩
    · rw [← (hgen 0).2]; exact hn
    · intro w hw
      have hw' : 0 ≤ w.2 := hw.1
      change 0 ≤ (-(n • (weight 1-weight 0))+w).2
      simpa [weight] using hw'
  have genB : planePair k s L 0 2 = monomialSpan (K := K) coneB (g 0) := by
    apply localized_span (vertexCone 0) coneB (g 0) _
      (fun a => planeVertex_le_pair k s L 0 2 ((hgen 0).1 a)) (planePair_stable02 k s L)
    intro x hx
    obtain ⟨n,hn⟩ := planePair_clearing k s haff L 0 2 x hx
    refine ⟨n • (weight 2-weight 0),?_,?_⟩
    · rw [← (hgen 0).2]; exact hn
    · intro w hw
      have hw' : 0 ≤ w.1 := hw.2
      change 0 ≤ (-(n • (weight 2-weight 0))+w).1
      simpa [weight] using hw'
  have genC : planePair k s L 1 2 = monomialSpan (K := K) (coneC 0) (g 1) := by
    apply localized_span (vertexCone 1) (coneC 0) (g 1) _
      (fun a => planeVertex_le_pair k s L 1 2 ((hgen 1).1 a)) (planePair_stable12 k s L)
    intro x hx
    obtain ⟨n,hn⟩ := planePair_clearing k s haff L 1 2 x hx
    refine ⟨n • (weight 2-weight 1),?_,?_⟩
    · rw [← (hgen 1).2]; exact hn
    · intro w hw
      have hw' : w.1+w.2 ≤ 0 := hw.2
      change (-(n • (weight 2-weight 1))+w).1 + (-(n • (weight 2-weight 1))+w).2 ≤ 0
      simp only [Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,Prod.smul_fst,Prod.smul_snd]
      simp [weight] at ⊢
      omega
  exact toric_H1_finite (planeVertex k s L) (planeVertex_stable k s L) g (fun i a => (hgen i).1 a)
    (planeVertex_cross_clearing k s haff L) _ _ _ (planePair_stable01 k s L)
    (planePair_stable02 k s L) (planePair_stable12 k s L)
    (planeVertex_le_pair k s L 0 1) (planeVertex_le_pair k s L 0 2) (planeVertex_le_pair k s L 1 2)
    genA genB genC
end
end MaximalSeshadri.Projective
end
end
namespace SeshBridge
open AlgebraicGeometry CategoryTheory OAI.MaximalSeshadri.Geometry
public def b2 : Prop := ∀ {K : Type} [Field K] {X : Scheme.{0}} {M : X.Modules} (k : K →+* Γ(X,⊤))
      (s : Fin 3 → (OAI.MaximalSeshadri.Frames.O X ⟶ M)) (hs : (⨆ i, OAI.MaximalSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
      [IsFinite (OAI.MaximalSeshadri.Projective.sectionsMorphism k s hs)] (L : LineBundle X),
      Module.Finite K ((OAI.MaximalSeshadri.PlaneCech.cycles (OAI.MaximalSeshadri.Projective.planePair k s L 0 1) (OAI.MaximalSeshadri.Projective.planePair k s L 0 2) (OAI.MaximalSeshadri.Projective.planePair k s L 1 2)) ⧸
        OAI.MaximalSeshadri.PlaneCech.vertexBoundaries (OAI.MaximalSeshadri.Projective.planePair k s L 0 1) (OAI.MaximalSeshadri.Projective.planePair k s L 0 2) (OAI.MaximalSeshadri.Projective.planePair k s L 1 2)
          (OAI.MaximalSeshadri.Projective.planeVertex k s L))
end SeshBridge
end OAI
namespace OMA.R_wp_nagata_biran_conjecture_R2_H4_R1_H2_R1_H2_R1
open AlgebraicGeometry CategoryTheory OAI.MaximalSeshadri.Geometry
def H1 : Prop := OAI.SeshBridge.b2
def H2 : Prop := OAI.SeshBridge.b2 → OAI.SeshBridge.b1 → OAI.SeshBridge.b0 → (∀ (S : Surface) (L : LineBundle S.scheme),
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
theorem main : H1 → H2 → OMA.R_wp_nagata_biran_conjecture_R2_H4_R1_H2_R1.H2 :=
  fun h1 h2 p0 p1 => h2 h1 p0 p1
end OMA.R_wp_nagata_biran_conjecture_R2_H4_R1_H2_R1_H2_R1
