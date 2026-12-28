import OMAReductions.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R2
import Mathlib

/-!
# Finiteness of the normalization of a variety over a perfect field

This formalizes a KNOWN theorem, not a new result. AI-drafted formalization (Claude Opus 5.6).

Mathematical sources.
* The Stacks project, Lemma 33.27.1 (4), Section 33.27, https://stacks.math.columbia.edu/tag/0BXQ :
  the normalization of a variety is a variety, and the normalization map is finite and birational.
* The Stacks project, Lemma 29.55.5 (1), https://stacks.math.columbia.edu/tag/035E : normality.
* E. Noether, Der Endlichkeitssatz der Invarianten endlicher linearer Gruppen der
  Charakteristik p, Nachr. Ges. Wiss. Goettingen (1926), 28-35 : finiteness of integral closure
  when the p-th roots of the ground field are finite over it (in particular for perfect fields).
The dimension bound is the standard consequence that a finite map does not raise dimension.

Method. The normalization is Mathlib's relative normalization of `X` in its function field.
* Algebra: for a finitely generated domain `A` over a perfect field `k`, Noether normalization
  gives a finite injection `R = k[x_1, ..., x_s] -> A`. The integral closure of `R` in the
  separable closure of `Frac R` inside `Frac A` is finite over `R`. A power of Frobenius maps the
  integral closure in `Frac A` injectively into it, semilinearly over the same power of Frobenius
  on `R`, which is a finite ring map because `k` is perfect. So the integral closure is finite.
* Birationality: a common denominator `a` of the finite integral closure makes `A[1/a]` normal.
* Dimension: a finite morphism is closed with discrete fibres, so it induces a strictly monotone
  map on irreducible closed subsets.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace OMANorm

theorem finite_of_injective_comp {R B C : Type*} [CommRing R] [CommRing B] [CommRing C]
    [IsNoetherianRing R] (a : R →+* B) (θ : B →+* C) (hθ : Function.Injective θ)
    (h : (θ.comp a).Finite) : a.Finite := by
  algebraize [a, θ, θ.comp a]
  exact Module.Finite.of_injective (IsScalarTower.toAlgHom R B C).toLinearMap hθ

theorem frob_finite (k : Type*) [Field k] [PerfectField k] (p : ℕ) [ExpChar k p] (s n : ℕ)
    [ExpChar (MvPolynomial (Fin s) k) p] :
    (iterateFrobenius (MvPolynomial (Fin s) k) p n).Finite := by
  refine RingHom.IsIntegral.to_finite (fun r => ?_) ?_
  · refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.C r,
      Polynomial.monic_X_pow_sub_C r (expChar_pow_pos k p n).ne', ?_⟩
    simp [iterateFrobenius_def]
  · have := PerfectField.toPerfectRing (K := k) p
    refine RingHom.FiniteType.of_comp_finiteType
      (f := (algebraMap k (MvPolynomial (Fin s) k)).comp
        (iterateFrobeniusEquiv k p n).symm.toRingHom) ?_
    have : (iterateFrobenius (MvPolynomial (Fin s) k) p n).comp
        ((algebraMap k (MvPolynomial (Fin s) k)).comp
          (iterateFrobeniusEquiv k p n).symm.toRingHom) = algebraMap k _ := by
      ext1 x
      have h : ((iterateFrobeniusEquiv k p n).symm x) ^ p ^ n = x :=
        (iterateFrobeniusEquiv k p n).apply_symm_apply x
      change iterateFrobenius (MvPolynomial (Fin s) k) p n
        (algebraMap k _ ((iterateFrobeniusEquiv k p n).symm x)) = _
      rw [iterateFrobenius_def, ← map_pow, h]
    rw [this]
    exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem finite_of_frob (R F K : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] [Field F] [Field K] [Algebra R F] [IsFractionRing R F]
    [Algebra F K] [Algebra R K] [IsScalarTower R F K] [FiniteDimensional F K]
    (p : ℕ) [ExpChar F p] [ExpChar R p]
    (hfr : ∀ n, (iterateFrobenius R p n).Finite) :
    (algebraMap R (integralClosure R K)).Finite := by
  let L := separableClosure F K
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap F L).injective p
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap F K).injective p
  have : IsScalarTower R L K := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R F K, IsScalarTower.algebraMap_apply R F L]
    rfl
  have hC : Module.Finite R (integralClosure R L) := IsIntegralClosure.finite R F L _
  let n := IsPurelyInseparable.exponent L K
  let ψ : K →+* L := IsPurelyInseparable.iterateFrobenius L K p le_rfl
  have hψ (a : K) : algebraMap L K (ψ a) = a ^ p ^ n :=
    IsPurelyInseparable.algebraMap_iterateFrobenius L p le_rfl a
  let θ : integralClosure R K →+* integralClosure R L :=
    (ψ.comp (algebraMap (integralClosure R K) K)).codRestrict (integralClosure R L) (by
      intro b
      have h1 : IsIntegral R (algebraMap L K (ψ (b : K))) := by
        rw [hψ]; exact b.2.pow _
      exact (isIntegral_algebraMap_iff (algebraMap L K).injective).mp h1)
  refine finite_of_injective_comp _ θ ?_ ?_
  · intro x y hxy
    exact Subtype.ext (ψ.injective (congrArg Subtype.val hxy))
  · have : θ.comp (algebraMap R (integralClosure R K)) =
        (algebraMap R (integralClosure R L)).comp (iterateFrobenius R p n) := by
      ext1 r
      apply Subtype.ext
      apply (algebraMap L K).injective
      change algebraMap L K (ψ (algebraMap R K r)) = algebraMap L K (algebraMap R L (r ^ p ^ n))
      rw [hψ, ← IsScalarTower.algebraMap_apply, map_pow]
    rw [this]
    exact RingHom.Finite.comp (RingHom.finite_algebraMap.mpr hC) (hfr n)

theorem finite_integralClosure (k : Type*) [Field k] [PerfectField k] (A K : Type*) [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [Field K] [Algebra A K]
    [IsFractionRing A K] : (algebraMap A (integralClosure A K)).Finite := by
  obtain ⟨s, g, inj, fin⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin s) k
  obtain ⟨p, hp⟩ := ExpChar.exists k
  have : ExpChar R p := expChar_of_injective_algebraMap (algebraMap k R).injective p
  let F := FractionRing R
  have : ExpChar F p := expChar_of_injective_algebraMap (IsFractionRing.injective R F) p
  let : Algebra R A := g.toRingHom.toAlgebra
  let : Algebra R K := ((algebraMap A K).comp g.toRingHom).toAlgebra
  have : IsScalarTower R A K := .of_algebraMap_eq' rfl
  have : Module.Finite R A := fin
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr inj
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr
    ((IsFractionRing.injective A K).comp inj)
  let : Algebra F K := FractionRing.liftAlgebra R K
  have : IsScalarTower R F K := inferInstance
  have : FiniteDimensional F K :=
    Module.Finite.of_isLocalization R A (Rₚ := F) (Sₚ := K) (nonZeroDivisors R)
  have h := finite_of_frob R F K p (fun n => frob_finite k p s n)
  have hint : ∀ x : K, IsIntegral A x → IsIntegral R x := fun x hx =>
    isIntegral_trans (R := R) (A := A) x hx
  let e : integralClosure A K →+* integralClosure R K :=
    (algebraMap (integralClosure A K) K).codRestrict (integralClosure R K) (fun b => hint _ b.2)
  let e' : integralClosure R K →+* integralClosure A K :=
    (algebraMap (integralClosure R K) K).codRestrict (integralClosure A K)
      (fun b => IsIntegral.tower_top b.2)
  have he' : Function.Surjective e' := fun b => ⟨e b, Subtype.ext rfl⟩
  have h2 := (RingHom.Finite.of_surjective e' he').comp h
  have h3 : e'.comp (algebraMap R (integralClosure R K)) =
    (algebraMap A (integralClosure A K)).comp g.toRingHom := rfl
  rw [h3] at h2
  exact RingHom.Finite.of_comp_finite h2

theorem exists_denom (A K : Type*) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (h : (algebraMap A (integralClosure A K)).Finite) :
    ∃ a : A, a ≠ 0 ∧ ∀ x : K, IsIntegral A x → ∃ c, algebraMap A K c = algebraMap A K a * x := by
  have h1 : Module.Finite A (integralClosure A K) := RingHom.finite_algebraMap.mp h
  have h2 : (Subalgebra.toSubmodule (integralClosure A K)).FG :=
    Module.Finite.iff_fg.mp h1
  obtain ⟨a, ha, H⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors A) h2
  refine ⟨a, nonZeroDivisors.ne_zero ha, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := H x hx
  exact ⟨c, by rw [hc, Algebra.smul_def]⟩

theorem integral_mem_away {A K A' : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [CommRing A'] [Algebra A A'] [Algebra A' K] [IsScalarTower A A' K]
    (a : A) (ha : a ≠ 0) [IsLocalization.Away a A']
    (h : ∀ x : K, IsIntegral A x → ∃ c, algebraMap A K c = algebraMap A K a * x)
    (x : K) (hx : IsIntegral A' x) : ∃ c, algebraMap A' K c = x := by
  obtain ⟨⟨_, n, rfl⟩, hm⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers a) x hx
  obtain ⟨c, hc⟩ := h _ hm
  refine ⟨IsLocalization.mk' A' c (⟨a ^ (n + 1), n + 1, rfl⟩ : Submonoid.powers a), ?_⟩
  have hne : algebraMap A K (a ^ (n + 1)) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective A K)]
    exact pow_ne_zero _ ha
  apply mul_right_cancel₀ hne
  rw [IsScalarTower.algebraMap_apply A A' K, ← map_mul]
  erw [IsLocalization.mk'_spec]
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hc, Submonoid.smul_def,
    Algebra.smul_def]
  simp only [map_pow]
  ring

theorem exists_transfer {A K L : Type*} [CommRing A] [CommRing K] [CommRing L] [Algebra A K]
    [Algebra A L] (e : K ≃+* L) (he : ∀ a, e (algebraMap A K a) = algebraMap A L a) :
    ∃ E : integralClosure A K ≃+* integralClosure A L,
      ∀ a, E (algebraMap A _ a) = algebraMap A _ a := by
  let e' : K ≃ₐ[A] L := AlgEquiv.ofRingEquiv he
  exact ⟨(AlgEquiv.mapIntegralClosure e').toRingEquiv,
    fun a => (AlgEquiv.mapIntegralClosure e').commutes a⟩

theorem normal_integralClosure (A K : Type*) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] : IsIntegrallyClosed (integralClosure A K) := by
  have : Algebra.IsAlgebraic A K := 
    IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic K K)
  have : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_algebraic
      fun _ hx => (map_eq_zero_iff _ (IsFractionRing.injective A K)).mp hx
  refine (isIntegrallyClosed_iff K).mpr fun {x} hx => ?_
  exact ⟨⟨x, isIntegral_trans x hx⟩, rfl⟩

noncomputable abbrev gen (X : Scheme.{u}) [IsIntegral X] : Spec X.functionField ⟶ X :=
  X.fromSpecStalk (genericPoint X)

theorem gen_mem {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) [Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)

theorem gen_preimage {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) [Nonempty U] :
    gen X ⁻¹ᵁ U = ⊤ := by
  have : (gen X) (IsLocalRing.closedPoint X.functionField) ∈ U := by
    rw [Scheme.fromSpecStalk_closedPoint]; exact gen_mem U
  exact IsLocalRing.closed_point_mem_iff.mp this

/-- Sections of the generic point over a nonempty open are the function field. -/
theorem exists_equiv {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) [Nonempty U] :
    ∃ e : X.functionField ≃+* Γ(Spec X.functionField, gen X ⁻¹ᵁ U),
      ∀ a : Γ(X, U), e (algebraMap Γ(X, U) X.functionField a) = ((gen X).app U).hom a := by
  let i : X.functionField ≅ Γ(Spec X.functionField, gen X ⁻¹ᵁ U) :=
    (Scheme.ΓSpecIso _).symm ≪≫ (Spec X.functionField).presheaf.mapIso
      (eqToIso (gen_preimage U)).op
  refine ⟨i.commRingCatIsoToRingEquiv, fun a => ?_⟩
  have := X.fromSpecStalk_app (gen_mem U)
  rw [this]
  rfl

instance {X : Scheme.{u}} [IsIntegral X] : QuasiCompact (gen X) := by infer_instance
instance {X : Scheme.{u}} [IsIntegral X] : QuasiSeparated (gen X) := by infer_instance

theorem krullDim_le_of_isFinite {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f] :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  let F : IrreducibleCloseds Y → IrreducibleCloseds X := fun Z =>
    ⟨f '' (Z : Set Y), Z.isIrreducible.image f f.continuous.continuousOn,
      f.isClosedMap _ Z.isClosed⟩
  refine Order.krullDim_le_of_strictMono F fun Z₁ Z₂ h => ?_
  refine lt_of_le_of_ne (Set.image_mono h.le) fun heq => h.not_ge ?_
  obtain ⟨y₂, hy₂⟩ := QuasiSober.sober Z₂.isIrreducible Z₂.isClosed
  have hmem : y₂ ∈ (Z₂ : Set Y) := hy₂.mem
  have himg : f y₂ ∈ f '' (Z₁ : Set Y) := by
    have : f '' (Z₁ : Set Y) = f '' (Z₂ : Set Y) := 
      congrArg (fun Z : IrreducibleCloseds X => (Z : Set X)) heq
    rw [this]; exact ⟨y₂, hmem, rfl⟩
  obtain ⟨y, hy, hfy⟩ := himg
  have hs : y₂ ⤳ y := hy₂.specializes (h.le hy)
  have hd : DiscreteTopology (f ⁻¹' {f y₂}) := (f.isDiscrete_preimage_singleton (f y₂)).to_subtype
  have hs' : (⟨y₂, rfl⟩ : f ⁻¹' {f y₂}) ⤳ ⟨y, hfy⟩ :=
    Topology.IsInducing.subtypeVal.specializes_iff.mp hs
  have : y₂ = y := congrArg Subtype.val hs'.eq
  intro z hz
  have h1 : z ∈ closure {y₂} := by rw [hy₂.def]; exact hz
  exact closure_minimal (Set.singleton_subset_iff.mpr (this ▸ hy)) Z₁.isClosed h1

/-- The normalization of an integral scheme in its function field. -/
noncomputable abbrev nor (X : Scheme.{u}) [IsIntegral X] : (gen X).normalization ⟶ X :=
  (gen X).fromNormalization

theorem exists_sections {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) [Nonempty U]
    (hU : IsAffineOpen U) :
    ∃ E : integralClosure Γ(X, U) X.functionField ≃+* Γ((gen X).normalization, nor X ⁻¹ᵁ U),
      ∀ a, E (algebraMap Γ(X, U) _ a) = ((nor X).app U).hom a := by
  let := ((gen X).app U).hom.toAlgebra
  obtain ⟨e, he⟩ := exists_equiv U
  obtain ⟨E, hE⟩ := exists_transfer (A := Γ(X, U)) e he
  refine ⟨E.trans ((gen X).normalizationObjIso hU).commRingCatIsoToRingEquiv.symm, fun a => ?_⟩
  rw [(gen X).fromNormalization_app hU]
  change ((gen X).normalizationObjIso hU).inv.hom (E (algebraMap Γ(X, U) _ a)) = _
  rw [hE]
  rfl

theorem isFinite_nor {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] : IsFinite (nor X) := by
  refine ⟨fun U hU => ?_⟩
  by_cases hne : Nonempty U
  · obtain ⟨E, hE⟩ := exists_sections U hU
    let φ : k →+* Γ(X, U) := (sX.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
    let : Algebra k Γ(X, U) := φ.toAlgebra
    have h1 : (sX.appLE ⊤ U le_top).hom.FiniteType :=
      LocallyOfFiniteType.finiteType_appLE sX (isAffineOpen_top _) hU _
    have h2 : φ.FiniteType := h1.comp (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective)
    have : Algebra.FiniteType k Γ(X, U) := h2
    have := functionField_isFractionRing_of_isAffineOpen X U hU
    have h3 := finite_integralClosure k Γ(X, U) X.functionField
    have h4 := (RingHom.Finite.of_surjective E.toRingHom E.surjective).comp h3
    have h5 : E.toRingHom.comp (algebraMap Γ(X, U) (integralClosure Γ(X, U) X.functionField)) =
      ((nor X).app U).hom := RingHom.ext hE
    rwa [h5] at h4
  · have hbot : U = ⊥ := by
      ext x; exact ⟨fun hx => (hne ⟨x, hx⟩).elim, fun hx => hx.elim⟩
    subst hbot
    have : Subsingleton Γ((gen X).normalization, nor X ⁻¹ᵁ ⊥) := by
      change Subsingleton Γ((gen X).normalization, ⊥)
      infer_instance
    exact RingHom.Finite.of_surjective _ fun y => ⟨0, Subsingleton.elim _ _⟩

theorem exists_affine_mem {X : Scheme.{u}} (x : X) : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨U, hU, hx⟩

theorem normal_nor {X : Scheme.{u}} [IsIntegral X] (y : (gen X).normalization) :
    IsIntegrallyClosed ((gen X).normalization.presheaf.stalk y) := by
  obtain ⟨U, hU, hy⟩ := exists_affine_mem (nor X y)
  have : Nonempty U := ⟨⟨_, hy⟩⟩
  obtain ⟨E, -⟩ := exists_sections U hU
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have h1 := normal_integralClosure Γ(X, U) X.functionField
  have h2 : IsIntegrallyClosed Γ((gen X).normalization, nor X ⁻¹ᵁ U) := .of_equiv E
  have hV : IsAffineOpen (nor X ⁻¹ᵁ U) := hU.preimage _
  have : Nonempty (nor X ⁻¹ᵁ U) := ⟨⟨y, hy⟩⟩
  let : Algebra Γ((gen X).normalization, nor X ⁻¹ᵁ U) ((gen X).normalization.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk (gen X).normalization.presheaf
      (⟨y, hy⟩ : (nor X ⁻¹ᵁ U : Opens (gen X).normalization))
  have := hV.isLocalization_stalk ⟨y, hy⟩
  exact isIntegrallyClosed_of_isLocalization _
    (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors _)

theorem exists_isIso_app {X : Scheme.{u}} [IsIntegral X] [IsFinite (nor X)] :
    ∃ U : X.Opens, Nonempty U ∧ IsAffineOpen U ∧ IsIso ((nor X).app U) := by
  obtain ⟨U₀, hU₀, hη⟩ := exists_affine_mem (genericPoint X)
  have : Nonempty U₀ := ⟨⟨_, hη⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X U₀ hU₀
  obtain ⟨E₀, hE₀⟩ := exists_sections U₀ hU₀
  have hf : (algebraMap Γ(X, U₀) (integralClosure Γ(X, U₀) X.functionField)).Finite := by
    have h1 := (RingHom.Finite.of_surjective E₀.symm.toRingHom E₀.symm.surjective).comp
      ((nor X).finite_app U₀ hU₀)
    have h2 : E₀.symm.toRingHom.comp ((nor X).app U₀).hom = algebraMap Γ(X, U₀) _ := by
      ext1 a
      change E₀.symm (((nor X).app U₀).hom a) = _
      rw [← hE₀, RingEquiv.symm_apply_apply]
    rwa [h2] at h1
  obtain ⟨a, ha, H⟩ := exists_denom _ _ hf
  let U := X.basicOpen a
  have hU : IsAffineOpen U := hU₀.basicOpen a
  have hne : Nonempty U := by
    by_contra hcon
    apply ha
    rw [← basicOpen_eq_bot_iff]
    ext x; exact ⟨fun hx => (hcon ⟨x, hx⟩).elim, fun hx => hx.elim⟩
  refine ⟨U, hne, hU, ?_⟩
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨E, hE⟩ := exists_sections U hU
  let : Algebra Γ(X, U₀) Γ(X, U) := (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom.toAlgebra
  have : IsLocalization.Away a Γ(X, U) := hU₀.isLocalization_basicOpen a
  have : IsScalarTower Γ(X, U₀) Γ(X, U) X.functionField := .of_algebraMap_eq fun r =>
    (X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le a)) (genericPoint X) (gen_mem U) r).symm
  have hbij : Function.Bijective ((nor X).app U).hom := by
    have h1 : Function.Bijective
        (algebraMap Γ(X, U) (integralClosure Γ(X, U) X.functionField)) := by
      refine ⟨fun x y hxy => IsFractionRing.injective Γ(X, U) X.functionField
        (congrArg Subtype.val hxy), fun x => ?_⟩
      obtain ⟨c, hc⟩ := integral_mem_away a ha H (x : X.functionField) x.2
      exact ⟨c, Subtype.ext hc⟩
    have h2 : ⇑((nor X).app U).hom = E ∘ algebraMap Γ(X, U) _ := funext fun a => (hE a).symm
    rw [h2]
    exact E.bijective.comp h1
  exact (ConcreteCategory.isIso_iff_bijective _).mpr hbij

theorem birational_nor {X : Scheme.{u}} [IsIntegral X] [IsFinite (nor X)] :
    Scheme.BirationalOver (nor X) (𝟙 X) := by
  obtain ⟨U, hne, hU, hiso⟩ := exists_isIso_app (X := X)
  have : IsIso (nor X ∣_ U) := (isIso_morphismRestrict_iff_isIso_app _ hU).mpr hiso
  have hne' : (nor X ⁻¹ᵁ U : Set (gen X).normalization).Nonempty := by
    obtain ⟨x⟩ := hne
    obtain ⟨y, -⟩ := (asIso (nor X ∣_ U)).hom.homeomorph.surjective x
    exact ⟨y.1, y.2⟩
  refine ⟨⟨nor X ⁻¹ᵁ U, (nor X ⁻¹ᵁ U).isOpen.dense hne', U,
    U.isOpen.dense (Set.nonempty_coe_sort.mp hne), asIso (nor X ∣_ U)⟩, ?_⟩
  simp [Scheme.PartialIso.IsOver, morphismRestrict_ι]

theorem main (k : Type) [Field k] [PerfectField k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX]
    [QuasiCompact sX] [IsSeparated sX] (hdim : topologicalKrullDim X ≤ 3) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X), IsIntegral Y ∧ IsFinite f ∧
      Scheme.BirationalOver f (𝟙 X) ∧ topologicalKrullDim Y ≤ 3 ∧
      ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y) := by
  have := isFinite_nor sX
  exact ⟨_, nor X, inferInstance, this, birational_nor,
    (krullDim_le_of_isFinite (nor X)).trans hdim, normal_nor⟩

end OMANorm

theorem OMA.solution : OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R2.H1 := by
  intro k _ _ X sX _ _ _ _ hdim
  exact OMANorm.main k sX hdim
