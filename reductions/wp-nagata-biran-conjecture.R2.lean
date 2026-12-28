import OMAStatements.S_wp_nagata_biran_conjecture
-- Reduction wp-nagata-biran-conjecture.R2 of Nagata-Biran conjecture
/-!
Adapted under Apache License 2.0 from:
OpenAI, openai/math (https://github.com/openai/math,
commit 0364b3e0, license Apache-2.0),
paths lean/OAI/AlgebraicGeometry/Seshadri/*.lean.
Bridge formalization (Bridges 1-5) by @laurilehtinen.

Splits `wp-nagata-biran-conjecture` into 4 hypotheses:
- `H1`: Tensor-product pure-element restriction/unit/extensionality and cohomology dimension invariance.
- `H2`: Centered etale coordinates, unramified prime contraction, and analytic Taylor jet embedding on smooth complex surface germs.
- `H3`: Local principality of height-1 prime ideals on standard-smooth complex surface neighborhoods.
- `H4`: Maximal multipoint Seshadri constants on smooth polarized complex surfaces (`maximalSeshadriConstants`).
-/

namespace OAI
section -- MOD 4: OAI.AlgebraicGeometry.Seshadri.Model
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
noncomputable local instance {n : ℕ} : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) := MvPolynomial.gradedAlgebra
public def complexProjectiveSpace (N : ℕ) : Scheme :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
public def constantsInDegreeZero (N : ℕ) :
    ℂ →+* (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ 0) :=
  { toFun := fun c => ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩
    map_one' := Subtype.ext MvPolynomial.C_1
    map_mul' := fun a b => Subtype.ext (MvPolynomial.C_mul (a := a) (a' := b))
    map_zero' := Subtype.ext MvPolynomial.C_0
    map_add' := fun a b => Subtype.ext (MvPolynomial.C_add (a := a) (a' := b)) }
public def projectiveSpaceToSpec (N : ℕ) :
    complexProjectiveSpace N ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (constantsInDegreeZero N))
public structure Surface where
  scheme : Scheme
  structureMap : scheme ⟶ Spec (CommRingCat.of ℂ)
  integral : IsIntegral scheme
  smooth : SmoothOfRelativeDimension 2 structureMap
  embeddingDimension : ℕ
  embedding : scheme ⟶ complexProjectiveSpace embeddingDimension
  closedImmersion : IsClosedImmersion embedding
  overComplex : embedding ≫ projectiveSpaceToSpec embeddingDimension = structureMap
public instance (S : Surface) : IsIntegral S.scheme := S.integral
public instance (S : Surface) : SmoothOfRelativeDimension 2 S.structureMap := S.smooth
public instance (S : Surface) : IsClosedImmersion S.embedding := S.closedImmersion
variable (X : Scheme)
public structure LineBundle where
  sheaf : X.Modules
  locallyRankOne : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (sheaf.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
public def moduleTensor (M N : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val N.val)
public def modulePow (M : X.Modules) : ℕ → X.Modules
  | 0 => SheafOfModules.unit X.ringCatSheaf
  | n + 1 => moduleTensor X M (modulePow M n)
public def structureSheaf : X.Modules := SheafOfModules.unit X.ringCatSheaf
public abbrev GlobalSections (M : X.Modules) := structureSheaf X ⟶ M
public def sectionOpen {M : X.Modules} (s : GlobalSections X M) : X.Opens :=
  ⨆ (U : X.Opens) (_ : IsIso ((Scheme.Modules.restrictFunctor U.ι).map s)), U
public def LineBundle.IsAmple (L : LineBundle X) : Prop :=
  ∀ (x : X) (V : X.Opens), x ∈ V → ∃ n : ℕ, 0 < n ∧
    ∃ s : GlobalSections X (modulePow X L.sheaf n),
      x ∈ sectionOpen X s ∧ sectionOpen X s ≤ V ∧ IsAffineOpen (sectionOpen X s)
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
variable (X : Scheme)
public def restrictScalar (U : X.Opens) : Γ(X, ⊤) →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE le_top).op).hom
lemma restrictScalar_naturality {U V : X.Opens} (i : U ⟶ V) (r : Γ(X, ⊤)) :
    X.presheaf.map i.op (restrictScalar X V r) = restrictScalar X U r := by
  change (X.presheaf.map (homOfLE le_top).op ≫ X.presheaf.map i.op) r = _
  rw [← X.presheaf.map_comp]
  rfl
public def sheafHomSMul {M N : X.Modules} (r : Γ(X, ⊤)) (f : M ⟶ N) : M ⟶ N where
  val := {
    app U := by
      letI : Module Γ(X, U.unop) (M.val.obj U) := (M.val.obj U).isModule
      letI : Module Γ(X, U.unop) (N.val.obj U) := (N.val.obj U).isModule
      let g : M.val.obj U →ₗ[Γ(X, U.unop)] N.val.obj U := (f.val.app U).hom
      exact ModuleCat.ofHom ((restrictScalar X U.unop r) • g)
    naturality {U V} g := by
      let : Module (X.presheaf.obj V) (N.presheaf.obj V) := (N.val.obj V).isModule
      ext m
      change restrictScalar X V.unop r • f.app V.unop (M.presheaf.map g m) =
        N.presheaf.map g (restrictScalar X U.unop r • f.app U.unop m)
      have hn := CategoryTheory.congr_fun (f.mapPresheaf.naturality g) m
      change f.app V.unop (M.presheaf.map g m) =
        N.presheaf.map g (f.app U.unop m) at hn
      rw [hn]
      calc
        _ = X.presheaf.map g (restrictScalar X U.unop r) •
            N.presheaf.map g (f.app U.unop m) := by
              exact congrArg (fun a : X.presheaf.obj V =>
                a • N.presheaf.map g (f.app U.unop m))
                (restrictScalar_naturality X g.unop r).symm
        _ = _ := (N.map_smul g.unop (restrictScalar X U.unop r) (f.app U.unop m)).symm }
public instance sheafHomModule (M N : X.Modules) : Module Γ(X, ⊤) (M ⟶ N) where
  smul := sheafHomSMul X
  one_smul f := by
    ext U m
    change restrictScalar X U 1 • f.app U m = f.app U m
    simp
  mul_smul r s f := by
    ext U m
    change restrictScalar X U (r * s) • f.app U m =
      restrictScalar X U r • (restrictScalar X U s • f.app U m)
    simp [mul_smul]
  smul_zero r := by
    ext U m
    change restrictScalar X U r • (0 : Γ(N, U)) = 0
    exact smul_zero _
  smul_add r f g := by
    ext U m
    change restrictScalar X U r • (f.app U m + g.app U m) =
      restrictScalar X U r • f.app U m + restrictScalar X U r • g.app U m
    exact smul_add _ _ _
  zero_smul f := by
    ext U m
    change restrictScalar X U 0 • f.app U m = 0
    simp
  add_smul r s f := by
    ext U m
    change restrictScalar X U (r + s) • f.app U m =
      restrictScalar X U r • f.app U m + restrictScalar X U s • f.app U m
    simp [add_smul]
public instance sheafLinear : Linear Γ(X, ⊤) X.Modules where
  smul_comp M N P r f g := by
    ext U m
    change g.app U (restrictScalar X U r • f.app U m) =
      restrictScalar X U r • g.app U (f.app U m)
    exact g.app_smul _ _
  comp_smul M N P f r g := by
    ext U m
    rfl
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
variable {X : Scheme.{0}}
public instance schemeHasExt : HasExt.{1} X.Modules := HasExt.standard X.Modules
public def baseScalars (f : X ⟶ Spec (CommRingCat.of ℂ)) : ℂ →+* Γ(X, ⊤) :=
  f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
public abbrev cohomology (M : X.Modules) (n : ℕ) : Type 1 :=
  Abelian.Ext.{1} (C := X.Modules) (structureSheaf X) M n
public def cohomologyDimension (f : X ⟶ Spec (CommRingCat.of ℂ))
    (M : X.Modules) (n : ℕ) : ℕ :=
  letI : Module ℂ (cohomology M n) :=
    Module.compHom (cohomology M n) (baseScalars f)
  Module.finrank ℂ (cohomology M n)
public def eulerCharacteristic (f : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (M : X.Modules) : ℤ :=
  ∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * (cohomologyDimension f M n : ℤ)
public def selfIntersection (S : Surface) (L : LineBundle S.scheme) : ℤ :=
  eulerCharacteristic S.structureMap 2 (modulePow S.scheme L.sheaf 2) -
    2 * eulerCharacteristic S.structureMap 2 L.sheaf +
    eulerCharacteristic S.structureMap 2 (SheafOfModules.unit S.scheme.ringCatSheaf)
public structure IntegralCurve (S : Surface) where
  scheme : Scheme
  embedding : scheme ⟶ S.scheme
  closedImmersion : IsClosedImmersion embedding
  integral : IsIntegral scheme
  dimension : topologicalKrullDim scheme = 1
public instance {S : Surface} (C : IntegralCurve S) : IsClosedImmersion C.embedding := C.closedImmersion
public instance {S : Surface} (C : IntegralCurve S) : IsIntegral C.scheme := C.integral
public def curveDegree (S : Surface) (L : LineBundle S.scheme) (C : IntegralCurve S) : ℤ :=
  eulerCharacteristic (C.embedding ≫ S.structureMap) 1
    ((Scheme.Modules.pullback C.embedding).obj L.sheaf) -
  eulerCharacteristic (C.embedding ≫ S.structureMap) 1
    (SheafOfModules.unit C.scheme.ringCatSheaf)
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
public abbrev complexBase : Scheme := Spec (CommRingCat.of ℂ)
public abbrev ComplexPoint (S : Surface) :=
  Over.mk (𝟙 complexBase) ⟶ Over.mk S.structureMap
public def ComplexPoint.image {S : Surface} (p : ComplexPoint S) : S.scheme :=
  p.left (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)
public def surfacePower (S : Surface) (r : ℕ) : Over complexBase :=
  ∏ᶜ (fun _ : Fin r => Over.mk S.structureMap)
public def tupleImage (S : Surface) (r : ℕ) (p : Fin r → ComplexPoint S) :
    (surfacePower S r).left :=
  (Limits.Pi.lift p).left (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)
public def tupleZariskiTopology (S : Surface) (r : ℕ) :
    TopologicalSpace (Fin r → ComplexPoint S) :=
  TopologicalSpace.induced (tupleImage S r) inferInstance
public def Configuration (S : Surface) (r : ℕ) :=
  {p : Fin r → ComplexPoint S // Function.Injective (fun i => (p i).image)}
public instance configurationTopology (S : Surface) (r : ℕ) :
    TopologicalSpace (Configuration S r) :=
  letI := tupleZariskiTopology S r
  inferInstanceAs (TopologicalSpace {p : Fin r → ComplexPoint S //
    Function.Injective (fun i => (p i).image)})
public def idealOrder {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) : ℕ :=
  sInf {n : ℕ | ¬ I ≤ IsLocalRing.maximalIdeal R ^ (n + 1)}
public def curveMultiplicity (S : Surface) (C : IntegralCurve S) (p : ComplexPoint S) : ℕ := by
  classical
  exact if h : ∃ q : C.scheme, C.embedding q = p.image then
    idealOrder (RingHom.ker (C.embedding.stalkMap h.choose).hom)
  else 0
public def totalMultiplicity (S : Surface) (r : ℕ) (C : IntegralCurve S)
    (p : Configuration S r) : ℕ :=
  ∑ i : Fin r, curveMultiplicity S C (p.val i)
public def seshadriConstant (S : Surface) (L : LineBundle S.scheme) (r : ℕ)
    (p : Configuration S r) : ℝ :=
  sInf {a : ℝ | ∃ C : IntegralCurve S, 0 < totalMultiplicity S r C p ∧
    a = (curveDegree S L C : ℝ) / (totalMultiplicity S r C p : ℝ)}
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
public def moduleCurveDegree (S : Surface) (M : S.scheme.Modules) (C : IntegralCurve S) : ℤ :=
  eulerCharacteristic (C.embedding ≫ S.structureMap) 1
    ((Scheme.Modules.pullback C.embedding).obj M) -
  eulerCharacteristic (C.embedding ≫ S.structureMap) 1
    (structureSheaf C.scheme)
public def sectionImageIdeal {X : Scheme} (J : LineBundle X)
    (ι : J.sheaf ⟶ structureSheaf X) (U : X.Opens) : Ideal Γ(X, U) := by
  letI : Module Γ(X, U) (J.sheaf.val.obj (Opposite.op U)) :=
    (J.sheaf.val.obj (Opposite.op U)).isModule
  let φ : J.sheaf.val.obj (Opposite.op U) →ₗ[Γ(X, U)] Γ(X, U) :=
    (ι.val.app (Opposite.op U)).hom
  exact φ.range
public def PresentsPullbackIdeal {X Y : Scheme} (I : X.IdealSheafData) (f : Y ⟶ X)
    (J : LineBundle Y) (ι : J.sheaf ⟶ structureSheaf Y) : Prop :=
  Mono ι ∧ ∀ (U : Y.affineOpens) (V : X.affineOpens)
    (e : U.1 ≤ f ⁻¹ᵁ V.1),
    sectionImageIdeal J ι U.1 = (I.ideal V).map (f.appLE V.1 U.1 e).hom
public def InvertiblePullbackIdeal {X Y : Scheme} (I : X.IdealSheafData) (f : Y ⟶ X) : Prop :=
  ∃ (J : LineBundle Y) (ι : J.sheaf ⟶ structureSheaf Y), PresentsPullbackIdeal I f J ι
public def centreIdeal (S : Surface) (r : ℕ) (p : Configuration S r) : S.scheme.IdealSheafData :=
  ∏ i : Fin r, (p.val i).left.ker
public def IsBlowup {X B : Scheme} (I : X.IdealSheafData) (π : B ⟶ X) : Prop :=
  InvertiblePullbackIdeal I π ∧ ∀ (Y : Scheme) (f : Y ⟶ X),
    InvertiblePullbackIdeal I f → ∃! h : Y ⟶ B, h ≫ π = f
public structure PointBlowup (S : Surface) (r : ℕ) (p : Configuration S r) where
  surface : Surface
  projection : surface.scheme ⟶ S.scheme
  overComplex : projection ≫ S.structureMap = surface.structureMap
  isBlowup : IsBlowup (centreIdeal S r p) projection
  exceptionalIdeal : Fin r → LineBundle surface.scheme
  exceptionalInclusion : ∀ i, (exceptionalIdeal i).sheaf ⟶ structureSheaf surface.scheme
  exceptionalPullback : ∀ i, PresentsPullbackIdeal (p.val i).left.ker projection
    (exceptionalIdeal i) (exceptionalInclusion i)
public def PointBlowup.BoundaryNef {S : Surface} {r : ℕ} {p : Configuration S r}
    (B : PointBlowup S r p) (L : LineBundle S.scheme) : Prop :=
  ∀ C : IntegralCurve B.surface,
    0 ≤ (moduleCurveDegree B.surface
      ((Scheme.Modules.pullback B.projection).obj L.sheaf) C : ℝ) +
      Real.sqrt ((selfIntersection S L : ℝ) / r) *
        ∑ i : Fin r, (curveDegree B.surface (B.exceptionalIdeal i) C : ℝ)
public def EventualMaximalSeshadri (S : Surface) (L : LineBundle S.scheme) : Prop :=
  ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
    ∃ Z : ℕ → Set (Configuration S r),
      (∀ n, IsClosed (Z n) ∧ Z n ≠ Set.univ) ∧
      (∃ p : Configuration S r, ∀ n, p ∉ Z n) ∧
      ∀ p : Configuration S r, (∀ n, p ∉ Z n) →
        (∃ B : PointBlowup S r p, B.BoundaryNef L) ∧
        seshadriConstant S L r p = Real.sqrt ((selfIntersection S L : ℝ) / r)
end
end MaximalSeshadri.Geometry
end
section -- MOD 7: OAI.AlgebraicGeometry.Seshadri.Sheaves.ModuleLocal
section
namespace MaximalSeshadri.ModuleLocal
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
variable {X : Scheme.{0}} {M N : X.Modules}
lemma app_zero_of_restrict (φ : M ⟶ N) (U W : X.Opens) (hW : W ≤ U)
    (h : (Scheme.Modules.restrictFunctor U.ι).map φ = 0) : φ.app W = 0 := by
  have hz := congrArg (fun q : M.restrict U.ι ⟶ N.restrict U.ι =>
    q.app (U.ι ⁻¹ᵁ W)) h
  have he : U.ι ''ᵁ U.ι ⁻¹ᵁ W = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hW]
  change φ.app (U.ι ''ᵁ U.ι ⁻¹ᵁ W) = 0 at hz
  suffices hh : ∀ A : X.Opens, A = W → φ.app A = 0 → φ.app W = 0 from hh _ he hz
  intro A hA hφ
  subst A
  exact hφ
lemma eq_zero_of_local (φ : M ⟶ N)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      (Scheme.Modules.restrictFunctor U.ι).map φ = 0) : φ = 0 := by
  ext W m
  change φ.app W m = 0
  let F : (X : TopCat).Sheaf AddCommGrpCat := (SheafOfModules.toSheaf X.ringCatSheaf).obj N
  apply TopCat.Presheaf.section_ext F W (φ.app W m) 0
  intro x hx
  obtain ⟨U,hxU,hU⟩ := h x
  let V : X.Opens := W ⊓ U
  have hv : φ.app V = 0 := app_zero_of_restrict φ U V inf_le_right hU
  change N.presheaf.germ W x hx (φ.app W m) = N.presheaf.germ W x hx 0
  rw [← TopCat.Presheaf.germ_res_apply N.presheaf (homOfLE (show V ≤ W from inf_le_left))
    x (show x ∈ V from ⟨hx,hxU⟩)]
  have hn := CategoryTheory.congr_fun (φ.mapPresheaf.naturality
    (homOfLE (show V ≤ W from inf_le_left)).op) m
  change φ.app V (M.presheaf.map (homOfLE inf_le_left).op m) =
    N.presheaf.map (homOfLE inf_le_left).op (φ.app W m) at hn
  rw [← hn,hv]
  simp
lemma epi_of_local (φ : M ⟶ N)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Epi ((Scheme.Modules.restrictFunctor U.ι).map φ)) : Epi φ := by
  apply (Preadditive.epi_iff_cancel_zero _).mpr
  intro P g hg
  apply eq_zero_of_local
  intro x
  obtain ⟨U,hx,hU⟩ := h x
  let := hU
  refine ⟨U,hx,?_⟩
  apply (cancel_epi ((Scheme.Modules.restrictFunctor U.ι).map φ)).mp
  rw [← Functor.map_comp,hg,Functor.map_zero,comp_zero]
lemma mono_of_local (φ : M ⟶ N)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Mono ((Scheme.Modules.restrictFunctor U.ι).map φ)) : Mono φ := by
  apply (Preadditive.mono_iff_cancel_zero _).mpr
  intro P g hg
  apply eq_zero_of_local
  intro x
  obtain ⟨U,hx,hU⟩ := h x
  let := hU
  refine ⟨U,hx,?_⟩
  apply (cancel_mono ((Scheme.Modules.restrictFunctor U.ι).map φ)).mp
  rw [← Functor.map_comp,hg,Functor.map_zero,zero_comp]
lemma isIso_of_local (φ : M ⟶ N)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ)) : IsIso φ := by
  have : Epi φ := epi_of_local φ (fun x => by
    obtain ⟨U,hx,hU⟩ := h x
    let := hU
    exact ⟨U,hx,inferInstance⟩)
  have : Mono φ := mono_of_local φ (fun x => by
    obtain ⟨U,hx,hU⟩ := h x
    let := hU
    exact ⟨U,hx,inferInstance⟩)
  exact isIso_of_mono_of_epi φ
lemma exact_of_local (S : ShortComplex X.Modules)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      (S.map (Scheme.Modules.restrictFunctor U.ι)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  apply (IsZero.iff_id_eq_zero _).mpr
  apply eq_zero_of_local
  intro x
  obtain ⟨U,hx,hU⟩ := h x
  have : PreservesFiniteLimits (Scheme.Modules.restrictFunctor U.ι) := by
    have : PreservesFiniteLimits
        (Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.toPresheaf U.toScheme) := by
      change PreservesFiniteLimits
        (Scheme.Modules.toPresheaf X ⋙ (Functor.whiskeringLeft _ _ _).obj U.ι.opensFunctor.op)
      have : PreservesFiniteLimits (Scheme.Modules.toPresheaf X) := inferInstance
      have : PreservesFiniteLimits
          ((Functor.whiskeringLeft _ _ Ab).obj U.ι.opensFunctor.op) := inferInstance
      exact comp_preservesFiniteLimits _ _
    exact preservesFiniteLimits_of_reflects_of_preserves _
      (Scheme.Modules.toPresheaf U.toScheme)
  have hz : IsZero ((Scheme.Modules.restrictFunctor U.ι).obj S.homology) :=
    ((ShortComplex.exact_iff_isZero_homology _).mp hU).of_iso
      (S.mapHomologyIso (Scheme.Modules.restrictFunctor U.ι)).symm
  refine ⟨U,hx,?_⟩
  rw [CategoryTheory.Functor.map_id]
  exact hz.eq_of_src _ _
end
end MaximalSeshadri.ModuleLocal
end
end
section
namespace MaximalSeshadri.Frames
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
variable {X Y : Scheme.{0}}
public def O (X : Scheme.{0}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
public def endValue (f : O X ⟶ O X) : Γ(X, ⊤) := f.app ⊤ (1 : Γ(X, ⊤))
lemma end_apply (f : O X ⟶ O X) (U : X.Opens) (a : Γ(X, U)) :
    f.app U a = a * (show Γ(X, U) from f.app U (1 : Γ(X, U))) := by
  have h := f.app_smul (r := a) (x := (1 : Γ(X, U)))
  change f.app U (a * 1 : Γ(X, U)) = a * (show Γ(X, U) from f.app U (1 : Γ(X, U))) at h
  simpa only [mul_one] using h
@[simp] lemma endValue_id : endValue (𝟙 (O X)) = 1 := rfl
lemma endValue_comp (f g : O X ⟶ O X) :
    endValue (f ≫ g) = endValue f * endValue g := by
  exact end_apply g ⊤ (endValue f)
public def coefficient {M : X.Modules} (e : M ≅ O X) (s : O X ⟶ M) : Γ(X, ⊤) :=
  endValue (s ≫ e.hom)
public def restrictSection (φ : Y ⟶ X) [IsOpenImmersion φ] {M : X.Modules}
    (s : O X ⟶ M) : O Y ⟶ M.restrict φ :=
  (Scheme.Modules.restrictUnitIso φ).inv ≫ (Scheme.Modules.restrictFunctor φ).map s
lemma end_naturality (f : O X ⟶ O X) (U : X.Opens) :
    f.app U (1 : Γ(X, U)) =
      X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (endValue f) := by
  have h := CategoryTheory.congr_fun (f.mapPresheaf.naturality
    (homOfLE (show U ≤ ⊤ from le_top)).op) (1 : Γ(X, ⊤))
  change f.app U (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (1 : Γ(X, ⊤))) =
    X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (endValue f) at h
  simpa only [map_one] using h
lemma endValue_injective : Function.Injective (endValue (X := X)) := by
  intro f g h
  ext U a
  change Γ(X, U) at a
  change f.app U a = g.app U a
  rw [end_apply f U a, end_apply g U a]
  rw [end_naturality f U, end_naturality g U, h]
end
end MaximalSeshadri.Frames
end
section -- MOD 11: OAI.AlgebraicGeometry.Seshadri.Sheaves.LinePullback
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
variable {X Y : Scheme.{0}}
public instance opensMap_final (f : Y ⟶ X) : (Opens.map f.base).Final := by
  let : PreservesLimit (Functor.empty.{0} X.Opens) (Opens.map f.base) := by
    apply preservesLimit_of_preserves_limit_cone (isTerminalTop (α := X.Opens))
    exact (isLimitMapConeEmptyConeEquiv (Opens.map f.base) (⊤ : X.Opens)).symm isTerminalTop
  infer_instance
public def pullbackRestrictIso (f : Y ⟶ X) (L : X.Modules) (U : X.Opens) :
    ((Scheme.Modules.pullback f).obj L).restrict (f ⁻¹ᵁ U).ι ≅
      (Scheme.Modules.pullback (f ∣_ U)).obj (L.restrict U.ι) :=
  (Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app _ ≪≫
  (Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app L ≪≫
  (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app L ≪≫
  ((Scheme.Modules.pullbackComp (f ∣_ U) U.ι).app L).symm ≪≫
  (Scheme.Modules.pullback (f ∣_ U)).mapIso
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L).symm
public def LineBundle.pullback (L : LineBundle X) (f : Y ⟶ X) : LineBundle Y where
  sheaf := (Scheme.Modules.pullback f).obj L.sheaf
  locallyRankOne y := by
    obtain ⟨U,hy,⟨e⟩⟩ := L.locallyRankOne (f y)
    refine ⟨f ⁻¹ᵁ U,hy,⟨pullbackRestrictIso f L.sheaf U ≪≫
      (Scheme.Modules.pullback (f ∣_ U)).mapIso e ≪≫ ?_⟩⟩
    letI : (Opens.map (f ∣_ U).base).Final := opensMap_final (f ∣_ U)
    letI : (SheafOfModules.pushforward (f ∣_ U).toRingCatSheafHom).IsRightAdjoint :=
      inferInstanceAs (Scheme.Modules.pushforward (f ∣_ U)).IsRightAdjoint
    letI : IsIso (SheafOfModules.pullbackObjUnitToUnit
        (F := Opens.map (f ∣_ U).base) (f ∣_ U).toRingCatSheafHom) :=
      SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal
        (F := Opens.map (f ∣_ U).base) (f ∣_ U).toRingCatSheafHom
    let unitIso :=
      asIso (C := SheafOfModules (f ⁻¹ᵁ U).toScheme.ringCatSheaf)
        (SheafOfModules.pullbackObjUnitToUnit (F := Opens.map (f ∣_ U).base)
        (f ∣_ U).toRingCatSheafHom)
    exact
      { hom := unitIso.hom
        inv := unitIso.inv
        hom_inv_id := unitIso.hom_inv_id
        inv_hom_id := unitIso.inv_hom_id }
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 12: OAI.AlgebraicGeometry.Seshadri.Sheaves.SectionPullback
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames
variable {X Y Z : Scheme.{0}}
public def pullbackUnitIso (f : Y ⟶ X) : (Scheme.Modules.pullback f).obj (O X) ≅ O Y := by
  letI : (Opens.map f.base).Final := opensMap_final f
  letI : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  letI : IsIso (SheafOfModules.pullbackObjUnitToUnit
      (F := Opens.map f.base) f.toRingCatSheafHom) :=
    SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal
      (F := Opens.map f.base) f.toRingCatSheafHom
  let a : (SheafOfModules.pullback f.toRingCatSheafHom).obj
      (SheafOfModules.unit X.ringCatSheaf) ≅ SheafOfModules.unit Y.ringCatSheaf :=
    asIso (C := SheafOfModules Y.ringCatSheaf)
      (SheafOfModules.pullbackObjUnitToUnit (F := Opens.map f.base) f.toRingCatSheafHom)
  exact { hom := a.hom, inv := a.inv, hom_inv_id := a.hom_inv_id, inv_hom_id := a.inv_hom_id }
public def pullbackSection (f : Y ⟶ X) {M : X.Modules} (s : O X ⟶ M) :
    O Y ⟶ (Scheme.Modules.pullback f).obj M :=
  (pullbackUnitIso f).inv ≫ (Scheme.Modules.pullback f).map s
public def pullbackFrame (f : Y ⟶ X) {M : X.Modules} (e : M ≅ O X) :
    (Scheme.Modules.pullback f).obj M ≅ O Y :=
  (Scheme.Modules.pullback f).mapIso e ≪≫ pullbackUnitIso f
lemma pullbackUnit_adjunction (f : Y ⟶ X) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ (pullbackUnitIso f).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
  let : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  change (SheafOfModules.pullbackPushforwardAdjunction f.toRingCatSheafHom).homEquiv _ _
    (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) = _
  exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
lemma pullback_endValue (f : Y ⟶ X) (a : O X ⟶ O X) :
    endValue ((pullbackUnitIso f).inv ≫ (Scheme.Modules.pullback f).map a ≫
      (pullbackUnitIso f).hom) = f.appTop (endValue a) := by
  let u := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  let b := (pullbackUnitIso f).inv ≫ (Scheme.Modules.pullback f).map a ≫
      (pullbackUnitIso f).hom
  have he : a ≫ u = u ≫ (Scheme.Modules.pushforward f).map b := by
    have hn := (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_left
      a (pullbackUnitIso f).hom
    have hr := (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_right
      (pullbackUnitIso f).hom b
    rw [pullbackUnit_adjunction] at hn hr
    have hcomp : (pullbackUnitIso f).hom ≫ b =
        (Scheme.Modules.pullback f).map a ≫ (pullbackUnitIso f).hom := by simp [b]
    rw [hcomp] at hr
    exact hn.symm.trans hr
  have hev := congrArg (fun t : O X ⟶ (Scheme.Modules.pushforward f).obj (O Y) =>
      t.app ⊤ (1 : Γ(X,⊤))) he
  change f.app ⊤ (a.app ⊤ (1 : Γ(X,⊤))) = b.app (f ⁻¹ᵁ ⊤) (f.app ⊤ 1) at hev
  have hfOne : f.app ⊤ (1 : Γ(X,⊤)) = (1 : Γ(Y,f ⁻¹ᵁ ⊤)) := map_one (f.app ⊤).hom
  rw [hfOne] at hev
  exact hev.symm
lemma coefficient_pullback (f : Y ⟶ X) {M : X.Modules}
    (e : M ≅ O X) (s : O X ⟶ M) :
    coefficient (pullbackFrame f e) (pullbackSection f s) =
      f.appTop (coefficient e s) := by
  unfold coefficient pullbackFrame pullbackSection
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Functor.map_comp_assoc]
  exact pullback_endValue f (s ≫ e.hom)
end
end MaximalSeshadri.Geometry
end
end
end
end
section -- MOD 20: OAI.AlgebraicGeometry.Seshadri.Sheaves.Restriction
section
noncomputable section
noncomputable section
open CategoryTheory
open CategoryTheory.Category CategoryTheory.Functor
universe v u v₁ v₂ u₁ u₂
namespace MaximalSeshadri.ModulePresheaf
open PresheafOfModules
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {F G : C ⥤ D} {T : Cᵒᵖ ⥤ RingCat.{u}} {S : Dᵒᵖ ⥤ RingCat.{u}}
public def pushforwardCongr {φ ψ : T ⟶ F.op ⋙ S} (h : φ = ψ) :
    pushforward.{v} φ ≅ pushforward.{v} ψ :=
  NatIso.ofComponents (fun M ↦
    PresheafOfModules.isoMk (fun U ↦
      (ModuleCat.restrictScalarsCongr (by subst h; rfl)).app _)
      (fun _ _ _ ↦ by subst h; rfl)) (fun _ ↦ by subst h; rfl)
@[simp] lemma pushforwardCongr_hom_app {φ ψ : T ⟶ F.op ⋙ S} (h : φ = ψ)
    (M : PresheafOfModules.{v} S) (U) (x) :
    ((pushforwardCongr h).hom.app M).app U x = x := by
  subst h
  rfl
public def pushforwardNatTrans (φ : T ⟶ G.op ⋙ S) (α : F ⟶ G) :
    pushforward.{v} φ ⟶
      pushforward.{v} (φ ≫ whiskerRight (NatTrans.op α) S) where
  app M := {
    app U := (ModuleCat.restrictScalars (φ.app U).hom).map (M.map (α.app U.unop).op)
    naturality {U V} i := by
      ext x
      change (M.presheaf.map (G.map i.unop).op ≫ M.presheaf.map (α.app V.unop).op) _ =
        (M.presheaf.map (α.app U.unop).op ≫ M.presheaf.map (F.map i.unop).op) _
      simp only [← Functor.map_comp, ← op_comp, α.naturality] }
  naturality {M N} f := by
    ext U x
    exact congr($(f.naturality (α.app U.unop).op) x).symm
@[simp] lemma pushforwardNatTrans_app_app
    (φ : T ⟶ G.op ⋙ S) (α : F ⟶ G) (M U x) :
    ((pushforwardNatTrans φ α).app M).app U x = M.map (α.app U.unop).op x := rfl
variable {F : C ⥤ D} {G : D ⥤ C}
  (adj : F ⊣ G) (φ : T ⟶ F.op ⋙ S) (ψ : S ⟶ G.op ⋙ T)
  (H₁ : whiskerRight (NatTrans.op adj.counit) S = ψ ≫ G.op.whiskerLeft φ)
  (H₂ : φ ≫ F.op.whiskerLeft ψ ≫
    whiskerRight (NatTrans.op adj.unit) T = 𝟙 T)
public def pushforwardPushforwardAdj : pushforward.{v} φ ⊣ pushforward.{v} ψ where
  unit := (pushforwardId _).inv ≫ pushforwardNatTrans (𝟙 _) adj.counit ≫
    (pushforwardCongr (by simpa using H₁)).hom ≫ (pushforwardComp _ _).inv
  counit := (pushforwardComp _ _).hom ≫ pushforwardNatTrans _ adj.unit ≫
    (pushforwardCongr (by simpa using H₂)).hom ≫ (pushforwardId _).hom
  left_triangle_components M := by
    ext U x
    simp only [comp_app, ModuleCat.comp_apply,
      pushforwardId, pushforwardComp, Iso.refl_hom, Iso.refl_inv]
    change M.map (F.map (adj.unit.app U.unop)).op
      (M.map (adj.counit.app (F.obj U.unop)).op x) = x
    change M.obj (Opposite.op (F.obj U.unop)) at x
    erw [← M.map_comp_apply, ← op_comp, adj.left_triangle_components, op_id, M.map_id]
    rfl
  right_triangle_components M := by
    ext U x
    simp only [comp_app, ModuleCat.comp_apply,
      pushforwardId, pushforwardComp, Iso.refl_hom, Iso.refl_inv]
    change M.map (adj.unit.app (G.obj U.unop)).op
      (M.map (G.map (adj.counit.app U.unop)).op x) = x
    change M.obj (Opposite.op (G.obj U.unop)) at x
    erw [← M.map_comp_apply, ← op_comp, adj.right_triangle_components, op_id, M.map_id]
    rfl
end MaximalSeshadri.ModulePresheaf
namespace MaximalSeshadri.Geometry
open AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
variable {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f]
public def modulePresheafRestrict : PresheafOfModules Y.ringCatSheaf.obj ⥤
    PresheafOfModules X.ringCatSheaf.obj :=
  let α : X.presheaf ⟶ f.opensFunctor.op ⋙ Y.presheaf :=
    { app U := (f.appIso U.unop).inv }
  PresheafOfModules.pushforward (Functor.whiskerRight α (forget₂ CommRingCat RingCat))
public def modulePresheafRestrictAdjunction : modulePresheafRestrict f ⊣
    PresheafOfModules.pushforward f.toRingCatSheafHom.hom := by
  refine ModulePresheaf.pushforwardPushforwardAdj
    (by exact f.isOpenEmbedding.isOpenMap.adjunction) _ _ ?_ ?_
  · ext U x
    exact congr($((f.app_appIso_inv _).symm).hom x)
  · ext U x
    have h : (f.appIso U.unop).inv ≫ f.app _ ≫
        X.presheaf.map (eqToHom (f.preimage_image_eq U.unop).symm).op = 𝟙 _ := by
      rw [Scheme.Hom.appIso_inv_app_assoc, ← Functor.map_comp, ← X.presheaf.map_id]
      rfl
    exact congr($h x)
public def moduleSheafificationRestrict :
    PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj) ⋙
      Scheme.Modules.restrictFunctor f ≅
    modulePresheafRestrict f ⋙
      PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj) :=
  Adjunction.leftAdjointUniq
    ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).comp
      (Scheme.Modules.restrictAdjunction f))
    ((modulePresheafRestrictAdjunction f).comp
      (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)))
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
open MonoidalCategory
variable {X : Scheme}
public def modulePresheafRestrictOpensIso (U : X.Opens) :
    modulePresheafRestrict U.ι ≅
      PresheafOfModules.pushforward₀OfCommRingCat U.ι.opensFunctor X.presheaf := by
  let α : U.toScheme.presheaf ⟶ U.ι.opensFunctor.op ⋙ X.presheaf :=
    { app V := (U.ι.appIso V.unop).inv }
  have h : Functor.whiskerRight α (forget₂ CommRingCat RingCat) = 𝟙 _ := by
    ext V x
    simp only [Functor.whiskerRight_app, α, Scheme.Opens.ι_appIso, Iso.refl_inv]
    rfl
  exact ModulePresheaf.pushforwardCongr (F := U.ι.opensFunctor)
    (T := U.toScheme.ringCatSheaf.obj) (S := X.ringCatSheaf.obj) h
public def modulePresheafTensorRestrict (U : X.Opens)
    (M N : PresheafOfModules X.ringCatSheaf.obj) :
    (modulePresheafRestrict U.ι).obj
        (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M N) ≅
      PresheafOfModules.Monoidal.tensorObj (R := U.toScheme.presheaf)
        ((modulePresheafRestrict U.ι).obj M)
        ((modulePresheafRestrict U.ι).obj N) := by
  letI : MonoidalCategory (PresheafOfModules U.toScheme.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := U.toScheme.presheaf)
  exact (modulePresheafRestrictOpensIso U).app _ ≪≫
    (Functor.Monoidal.μIso
      (PresheafOfModules.pushforward₀OfCommRingCat U.ι.opensFunctor X.presheaf) M N).symm ≪≫
    tensorIso ((modulePresheafRestrictOpensIso U).symm.app M)
      ((modulePresheafRestrictOpensIso U).symm.app N)
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory
open scoped AlgebraicGeometry
variable {X : Scheme}
public def moduleTensorRestrict (U : X.Opens) (M N : X.Modules) :
    (moduleTensor X M N).restrict U.ι ≅
      moduleTensor U.toScheme (M.restrict U.ι) (N.restrict U.ι) :=
  (moduleSheafificationRestrict U.ι).app _ ≪≫
    (PresheafOfModules.sheafification (𝟙 U.toScheme.ringCatSheaf.obj)).mapIso
      (modulePresheafTensorRestrict U M.val N.val)
public def moduleTensorIso {M N P Q : X.Modules} (e : M ≅ N) (f : P ≅ Q) :
    moduleTensor X M P ≅ moduleTensor X N Q := by
  letI : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  exact (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
    (tensorIso ((SheafOfModules.forget _).mapIso e) ((SheafOfModules.forget _).mapIso f))
public def moduleTensorUnit (M : X.Modules) :
    moduleTensor X (structureSheaf X) M ≅ M := by
  letI : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  exact (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso (λ_ M.val) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj)).counit).app M
public def modulePowFrame {M : X.Modules} (U : X.Opens)
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme) :
    ∀ n, (modulePow X M n).restrict U.ι ≅ structureSheaf U.toScheme
  | 0 => Scheme.Modules.restrictUnitIso U.ι
  | n + 1 => moduleTensorRestrict U M (modulePow X M n) ≪≫
    moduleTensorIso e (modulePowFrame U e n) ≪≫ moduleTensorUnit _
public def LineBundle.pow (L : LineBundle X) (n : ℕ) : LineBundle X where
  sheaf := modulePow X L.sheaf n
  locallyRankOne x := by
    obtain ⟨U, hx, ⟨frame⟩⟩ := L.locallyRankOne x
    exact ⟨U, hx, ⟨modulePowFrame U frame n⟩⟩
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory
open scoped AlgebraicGeometry
variable {X : Scheme}
public def moduleTensorMap {M N P Q : X.Modules} (f : M ⟶ N) (g : P ⟶ Q) :
    moduleTensor X M P ⟶ moduleTensor X N Q :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf) f.val g.val)
@[simp] lemma moduleTensorMap_id (M N : X.Modules) :
    moduleTensorMap (𝟙 M) (𝟙 N) = 𝟙 (moduleTensor X M N) := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  change (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    ((𝟙 M.val) ⊗ₘ (𝟙 N.val)) = _
  rw [id_tensorHom_id]
  exact (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map_id _
lemma moduleTensorMap_comp {M N P Q R T : X.Modules}
    (f : M ⟶ N) (g : N ⟶ P) (h : Q ⟶ R) (k : R ⟶ T) :
    moduleTensorMap (f ≫ g) (h ≫ k) = moduleTensorMap f h ≫ moduleTensorMap g k := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  change (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    ((f.val ≫ g.val) ⊗ₘ (h.val ≫ k.val)) = _
  rw [← tensorHom_comp_tensorHom]
  exact Functor.map_comp _ _ _
public instance moduleTensorMap_isIso {M N P Q : X.Modules} (f : M ⟶ N)
    (g : P ⟶ Q) [IsIso f] [IsIso g] : IsIso (moduleTensorMap f g) := by
  refine ⟨⟨moduleTensorMap (inv f) (inv g), ?_, ?_⟩⟩ <;>
    rw [← moduleTensorMap_comp] <;> simp
public def modulePowMap {M N : X.Modules} (f : M ⟶ N) :
    ∀ n, modulePow X M n ⟶ modulePow X N n
  | 0 => 𝟙 _
  | n + 1 => moduleTensorMap f (modulePowMap f n)
@[simp] lemma modulePowMap_id (M : X.Modules) (n : ℕ) :
    modulePowMap (𝟙 M) n = 𝟙 (modulePow X M n) := by
  induction n with
  | zero => rfl
  | succ n hn =>
    change moduleTensorMap (𝟙 M) (modulePowMap (𝟙 M) n) = 𝟙 (moduleTensor X M (modulePow X M n))
    rw [hn, moduleTensorMap_id]
lemma modulePowMap_comp {M N P : X.Modules}
    (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) :
    modulePowMap (f ≫ g) n = modulePowMap f n ≫ modulePowMap g n := by
  induction n with
  | zero => exact (Category.id_comp _).symm
  | succ n hn =>
    change moduleTensorMap (f ≫ g) (modulePowMap (f ≫ g) n) =
      moduleTensorMap f (modulePowMap f n) ≫ moduleTensorMap g (modulePowMap g n)
    rw [hn, moduleTensorMap_comp]
public instance modulePowMap_isIso {M N : X.Modules} (f : M ⟶ N) [IsIso f] (n : ℕ) :
    IsIso (modulePowMap f n) := by
  induction n with
  | zero => change IsIso (𝟙 (structureSheaf X)); infer_instance
  | succ n hn => change IsIso (moduleTensorMap f (modulePowMap f n)); infer_instance
public def modulePowFunctor (n : ℕ) : X.Modules ⥤ X.Modules where
  obj M := modulePow X M n
  map f := modulePowMap f n
  map_id := fun _ => modulePowMap_id _ n
  map_comp := fun _ _ => modulePowMap_comp _ _ n
public def unitPowerIso : ∀ n, modulePow X (structureSheaf X) n ≅ structureSheaf X
  | 0 => Iso.refl _
  | n + 1 => moduleTensorUnit _ ≪≫ unitPowerIso n
public def powerSection {M : X.Modules} (s : structureSheaf X ⟶ M) (n : ℕ) :
    structureSheaf X ⟶ modulePow X M n :=
  (unitPowerIso n).inv ≫ modulePowMap s n
@[simp] lemma powerSection_zero {M : X.Modules} (s : structureSheaf X ⟶ M) :
    powerSection s 0 = 𝟙 (structureSheaf X) := by
  change 𝟙 (structureSheaf X) ≫ 𝟙 (structureSheaf X) = 𝟙 (structureSheaf X)
  exact Category.id_comp _
lemma powerSection_natural {M N : X.Modules} (s : structureSheaf X ⟶ M)
    (f : M ⟶ N) (n : ℕ) :
    powerSection s n ≫ modulePowMap f n = powerSection (s ≫ f) n := by
  simp only [powerSection, modulePowMap_comp, Category.assoc]
public instance powerSection_isIso {M : X.Modules} (s : structureSheaf X ⟶ M) [IsIso s] (n : ℕ) :
    IsIso (powerSection s n) := by unfold powerSection; infer_instance
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory
open scoped AlgebraicGeometry
variable {X : Scheme}
lemma s_p20_tensorComparison_natural
    {Source Target : Type*} [Category Source] [Category Target]
    [MonoidalCategory Source] [MonoidalCategory Target]
    (pushforward : Source ⥤ Target) [pushforward.OplaxMonoidal]
    (restriction : Source ⥤ Target) (comparison : restriction ≅ pushforward)
    {first second third fourth : Source}
    (leftMap : first ⟶ second) (rightMap : third ⟶ fourth) :
    restriction.map (leftMap ⊗ₘ rightMap) ≫
        (comparison.hom.app (second ⊗ fourth) ≫
          Functor.OplaxMonoidal.δ pushforward second fourth ≫
          (comparison.inv.app second ⊗ₘ comparison.inv.app fourth)) =
      (comparison.hom.app (first ⊗ third) ≫
        Functor.OplaxMonoidal.δ pushforward first third ≫
        (comparison.inv.app first ⊗ₘ comparison.inv.app third)) ≫
          (restriction.map leftMap ⊗ₘ restriction.map rightMap) := by
  rw [← Category.assoc, comparison.hom.naturality, Category.assoc,
    ← Category.assoc (pushforward.map (leftMap ⊗ₘ rightMap)),
    ← Functor.OplaxMonoidal.δ_natural, Category.assoc,
    tensorHom_comp_tensorHom, comparison.inv.naturality,
    comparison.inv.naturality, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc]
lemma modulePresheafTensorRestrict_natural (U : X.Opens)
    {M N P Q : PresheafOfModules X.ringCatSheaf.obj}
    (f : M ⟶ N) (g : P ⟶ Q) :
    (modulePresheafRestrict U.ι).map
        (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf) f g) ≫
      (modulePresheafTensorRestrict U N Q).hom =
    (modulePresheafTensorRestrict U M P).hom ≫
      PresheafOfModules.Monoidal.tensorHom (R := U.toScheme.presheaf)
        ((modulePresheafRestrict U.ι).map f) ((modulePresheafRestrict U.ι).map g) := by
  exact s_p20_tensorComparison_natural
    (PresheafOfModules.pushforward₀OfCommRingCat U.ι.opensFunctor X.presheaf)
    (modulePresheafRestrict U.ι) (modulePresheafRestrictOpensIso U) f g
lemma s_p20_sheafificationComparison_natural
    {Source SourceSheaves Target TargetSheaves : Type*}
    [Category Source] [Category SourceSheaves] [Category Target] [Category TargetSheaves]
    (sourceSheafification : Source ⥤ SourceSheaves)
    (restriction : SourceSheaves ⥤ TargetSheaves)
    (presheafRestriction : Source ⥤ Target) (sheafification : Target ⥤ TargetSheaves)
    (comparison : sourceSheafification ⋙ restriction ≅ presheafRestriction ⋙ sheafification)
    {first second : Source} {restrictedFirst restrictedSecond : Target}
    (sourceMap : first ⟶ second) (targetMap : restrictedFirst ⟶ restrictedSecond)
    (firstComparison : presheafRestriction.obj first ≅ restrictedFirst)
    (secondComparison : presheafRestriction.obj second ≅ restrictedSecond)
    (naturality : presheafRestriction.map sourceMap ≫ secondComparison.hom =
      firstComparison.hom ≫ targetMap) :
    restriction.map (sourceSheafification.map sourceMap) ≫
        (comparison.app second ≪≫ sheafification.mapIso secondComparison).hom =
      (comparison.app first ≪≫ sheafification.mapIso firstComparison).hom ≫
        sheafification.map targetMap := by
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  change (sourceSheafification ⋙ restriction).map sourceMap ≫ _ = _
  rw [← Category.assoc, comparison.hom.naturality, Functor.comp_map, Category.assoc,
    ← sheafification.map_comp, naturality, sheafification.map_comp, Category.assoc]
lemma moduleTensorRestrict_natural (U : X.Opens) {M N P Q : X.Modules}
    (f : M ⟶ N) (g : P ⟶ Q) :
    (Scheme.Modules.restrictFunctor U.ι).map (moduleTensorMap f g) ≫
      (moduleTensorRestrict U N Q).hom =
    (moduleTensorRestrict U M P).hom ≫
      moduleTensorMap ((Scheme.Modules.restrictFunctor U.ι).map f)
        ((Scheme.Modules.restrictFunctor U.ι).map g) := by
  exact s_p20_sheafificationComparison_natural
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj))
    (Scheme.Modules.restrictFunctor U.ι) (modulePresheafRestrict U.ι)
    (PresheafOfModules.sheafification (𝟙 U.toScheme.ringCatSheaf.obj))
    (moduleSheafificationRestrict U.ι)
    (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf) f.val g.val)
    (PresheafOfModules.Monoidal.tensorHom (R := U.toScheme.presheaf)
      ((modulePresheafRestrict U.ι).map f.val) ((modulePresheafRestrict U.ι).map g.val))
    (modulePresheafTensorRestrict U M.val P.val)
    (modulePresheafTensorRestrict U N.val Q.val)
    (modulePresheafTensorRestrict_natural U f.val g.val)
end
end MaximalSeshadri.Geometry
namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory
open scoped AlgebraicGeometry
variable {X : Scheme}
lemma moduleTensorIso_hom {M N P Q : X.Modules} (e : M ≅ N) (f : P ≅ Q) :
    (moduleTensorIso e f).hom = moduleTensorMap e.hom f.hom := rfl
public def modulePowRestrict (U : X.Opens) (M : X.Modules) :
    ∀ n, (modulePow X M n).restrict U.ι ≅ modulePow U.toScheme (M.restrict U.ι) n
  | 0 => Scheme.Modules.restrictUnitIso U.ι
  | n + 1 => moduleTensorRestrict U M (modulePow X M n) ≪≫
      moduleTensorIso (Iso.refl _) (modulePowRestrict U M n)
lemma modulePowRestrict_natural (U : X.Opens) {M N : X.Modules} (f : M ⟶ N) (n : ℕ) :
    (Scheme.Modules.restrictFunctor U.ι).map (modulePowMap f n) ≫
      (modulePowRestrict U N n).hom =
    (modulePowRestrict U M n).hom ≫
      modulePowMap ((Scheme.Modules.restrictFunctor U.ι).map f) n := by
  induction n with
  | zero =>
    change (Scheme.Modules.restrictFunctor U.ι).map (𝟙 (structureSheaf X)) ≫
      (Scheme.Modules.restrictUnitIso U.ι).hom =
      (Scheme.Modules.restrictUnitIso U.ι).hom ≫ 𝟙 (structureSheaf U.toScheme)
    rw [(Scheme.Modules.restrictFunctor U.ι).map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | succ n hn =>
    change (Scheme.Modules.restrictFunctor U.ι).map (moduleTensorMap f (modulePowMap f n)) ≫
      ((moduleTensorRestrict U N (modulePow X N n)).hom ≫
        (moduleTensorIso (Iso.refl _) (modulePowRestrict U N n)).hom) =
      ((moduleTensorRestrict U M (modulePow X M n)).hom ≫
        (moduleTensorIso (Iso.refl _) (modulePowRestrict U M n)).hom) ≫
          moduleTensorMap ((Scheme.Modules.restrictFunctor U.ι).map f)
            (modulePowMap ((Scheme.Modules.restrictFunctor U.ι).map f) n)
    simp only [moduleTensorIso_hom, Iso.refl_hom]
    rw [← Category.assoc, moduleTensorRestrict_natural, Category.assoc,
      ← moduleTensorMap_comp, Category.comp_id, hn]
    rw [Category.assoc, ← moduleTensorMap_comp, Category.id_comp]
lemma modulePowMap_restrict_isIso (U : X.Opens) {M N : X.Modules} (f : M ⟶ N)
    [IsIso ((Scheme.Modules.restrictFunctor U.ι).map f)] (n : ℕ) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map (modulePowMap f n)) := by
  have h := modulePowRestrict_natural U f n
  have heq : (Scheme.Modules.restrictFunctor U.ι).map (modulePowMap f n) =
      (modulePowRestrict U M n).hom ≫
        modulePowMap ((Scheme.Modules.restrictFunctor U.ι).map f) n ≫
          (modulePowRestrict U N n).inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [heq]
  infer_instance
lemma powerSection_restrict_isIso (U : X.Opens) {M : X.Modules}
    (s : structureSheaf X ⟶ M)
    [IsIso ((Scheme.Modules.restrictFunctor U.ι).map s)] (n : ℕ) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map (powerSection s n)) := by
  let := modulePowMap_restrict_isIso U s n
  unfold powerSection
  rw [(Scheme.Modules.restrictFunctor U.ι).map_comp]
  infer_instance
lemma sectionOpen_le_powerSection {M : X.Modules} (s : structureSheaf X ⟶ M) (n : ℕ) :
    sectionOpen X s ≤ sectionOpen X (powerSection s n) := by
  refine iSup_le fun U => iSup_le fun hU => ?_
  let := hU
  exact le_iSup_of_le U (le_iSup_of_le (powerSection_restrict_isIso U s n) le_rfl)
end
end MaximalSeshadri.Geometry
end
end
end
end
section
namespace MaximalSeshadri.ProjectiveBertini
noncomputable section
open AlgebraicGeometry CategoryTheory
variable {K : Type} [Field K] {X : Scheme}
public def openScalars (g : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) : K →+* Γ(X, U) :=
  (g.appLE ⊤ U (fun _ _ => trivial)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
end
end MaximalSeshadri.ProjectiveBertini
end
section -- MOD 135: OAI.AlgebraicGeometry.Seshadri.Sheaves.FramedPullback
noncomputable section
namespace MaximalSeshadri.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames
variable {X Y : Scheme.{0}}
lemma endValue_conjugation (b : O Y ≅ O Y) (a : O Y ⟶ O Y) :
    endValue (b.hom ≫ a ≫ b.inv) = endValue a := by
  rw [endValue_comp, endValue_comp]
  have hb : endValue b.hom * endValue b.inv = 1 := by
    rw [← endValue_comp, b.hom_inv_id, endValue_id]
  calc
    endValue b.hom * (endValue a * endValue b.inv) =
      endValue a * (endValue b.hom * endValue b.inv) := by ring
    _ = endValue a := by rw [hb, mul_one]
lemma exists_frame_natIso (F G : X.Modules ⥤ Y.Modules) (v : F ≅ G)
    (uF : F.obj (O X) ≅ O Y) (uG : G.obj (O X) ≅ O Y)
    {M : X.Modules} (e : G.obj M ≅ O Y) (s : O X ⟶ M) :
    ∃ eF : F.obj M ≅ O Y,
      coefficient eF (uF.inv ≫ F.map s) = coefficient e (uG.inv ≫ G.map s) := by
  let b : O Y ≅ O Y := uF.symm ≪≫ v.app (O X) ≪≫ uG
  refine ⟨v.app M ≪≫ e ≪≫ b.symm, ?_⟩
  have h : (uF.inv ≫ F.map s) ≫ (v.app M).hom =
      b.hom ≫ (uG.inv ≫ G.map s) := by
    simp only [b, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    simp only [Iso.hom_inv_id_assoc]
    exact congrArg (fun q => uF.inv ≫ q) (v.hom.naturality s)
  change endValue (((uF.inv ≫ F.map s) ≫ (v.app M).hom) ≫ e.hom ≫ b.inv) = _
  rw [h]
  change endValue (b.hom ≫ (uG.inv ≫ G.map s ≫ e.hom) ≫ b.inv) = _
  exact endValue_conjugation b _
public def pullbackRestrictNatIso (f : Y ⟶ X) (U : X.Opens) :
    Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι ≅
      Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.pullback (f ∣_ U) :=
  Functor.isoWhiskerLeft (Scheme.Modules.pullback f)
    (Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι) ≪≫
  Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f ≪≫
  Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm ≪≫
  (Scheme.Modules.pullbackComp (f ∣_ U) U.ι).symm ≪≫
  Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm
    (Scheme.Modules.pullback (f ∣_ U))
theorem exists_restricted_pullback_frame (f : Y ⟶ X) (U : X.Opens)
    {M : X.Modules} (e : M.restrict U.ι ≅ O U.toScheme) (s : O X ⟶ M) :
    ∃ eF : ((Scheme.Modules.pullback f).obj M).restrict (f ⁻¹ᵁ U).ι ≅
        O (f ⁻¹ᵁ U).toScheme,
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
  obtain ⟨eF,he⟩ := exists_frame_natIso F G (pullbackRestrictNatIso f U) uF uG
    (pullbackFrame (f ∣_ U) e) s
  refine ⟨eF, ?_⟩
  have he' : coefficient eF (restrictSection (f ⁻¹ᵁ U).ι (pullbackSection f s)) =
      coefficient (pullbackFrame (f ∣_ U) e)
        (pullbackSection (f ∣_ U) (restrictSection U.ι s)) := by
    have leftSection : uF.inv ≫ F.map s =
        restrictSection (f ⁻¹ᵁ U).ι (pullbackSection f s) := by
      dsimp only [uF, F, restrictSection, pullbackSection, Iso.trans,
        Functor.mapIso, Functor.comp]
      exact (Category.assoc _ _ _).trans
        (congrArg (fun sectionMap => (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ U).ι).inv ≫
          sectionMap) ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map_comp
            (pullbackUnitIso f).inv ((Scheme.Modules.pullback f).map s)).symm)
    have rightSection : uG.inv ≫ G.map s =
        pullbackSection (f ∣_ U) (restrictSection U.ι s) := by
      dsimp only [uG, G, restrictSection, pullbackSection, Iso.trans,
        Functor.mapIso, Functor.comp]
      exact (Category.assoc _ _ _).trans
        (congrArg (fun sectionMap => (pullbackUnitIso (f ∣_ U)).inv ≫ sectionMap)
          ((Scheme.Modules.pullback (f ∣_ U)).map_comp
            (Scheme.Modules.restrictUnitIso U.ι).inv
            ((Scheme.Modules.restrictFunctor U.ι).map s)).symm)
    exact (congrArg (coefficient eF) leftSection).symm.trans
      (he.trans (congrArg (coefficient (pullbackFrame (f ∣_ U) e)) rightSection))
  rw [he', coefficient_pullback]
end MaximalSeshadri.Geometry
end
end
section -- MOD 151: OAI.AlgebraicGeometry.Seshadri.Sheaves.TensorPure
section
namespace MaximalSeshadri.TensorPure
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry
open MaximalSeshadri.Geometry
variable {X : Scheme.{0}}
local instance sectionModule (M : X.Modules) (U : X.Opens) :
    Module Γ(X, U) (M.val.obj (op U)) :=
  (M.val.obj (op U)).isModule
public abbrev presheaf (M N : X.Modules) :=
  PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val N.val
public abbrev adj (X : Scheme.{0}) :=
  PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
public def pure (M N : X.Modules) (U : X.Opens) (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    (moduleTensor X M N).val.obj (op U) :=
  (((adj X).unit.app (presheaf M N)).app (op U)).hom (m ⊗ₜ[Γ(X,U)] n)
@[simp] lemma pure_add_left (M N : X.Modules) (U : X.Opens) (m m' : M.val.obj (op U)) (n : N.val.obj (op U)) :
    pure M N U (m+m') n = pure M N U m n + pure M N U m' n := by
  unfold pure
  rw [TensorProduct.add_tmul]
  exact map_add _ _ _
@[simp] lemma pure_add_right (M N : X.Modules) (U : X.Opens) (m : M.val.obj (op U)) (n n' : N.val.obj (op U)) :
    pure M N U m (n+n') = pure M N U m n + pure M N U m n' := by
  unfold pure
  rw [TensorProduct.tmul_add]
  exact map_add _ _ _
@[simp] lemma pure_smul_left (M N : X.Modules) (U : X.Opens) (a : Γ(X,U)) (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    pure M N U (a • m) n = a • pure M N U m n := by
  unfold pure
  rw [← TensorProduct.smul_tmul']
  exact (((adj X).unit.app (presheaf M N)).app (op U)).hom.map_smul a
    (m ⊗ₜ[Γ(X,U)] n)
@[simp] lemma pure_smul_right (M N : X.Modules) (U : X.Opens) (a : Γ(X,U)) (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    pure M N U m (a • n) = a • pure M N U m n := by
  unfold pure
  rw [TensorProduct.tmul_smul]
  exact (((adj X).unit.app (presheaf M N)).app (op U)).hom.map_smul a
    (m ⊗ₜ[Γ(X,U)] n)
lemma pure_restrict (M N : X.Modules) {U V : X.Opens} (i : V ⟶ U)
    (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    (moduleTensor X M N).val.map i.op (pure M N U m n) =
      pure M N V (M.val.map i.op m) (N.val.map i.op n) := by
  exact (PresheafOfModules.naturality_apply ((adj X).unit.app (presheaf M N)) i.op
    (m ⊗ₜ[Γ(X,U)] n)).symm
lemma map_pure {M N P Q : X.Modules} (f : M ⟶ P) (g : N ⟶ Q)
    (U : X.Opens) (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    (moduleTensorMap f g).app U (pure M N U m n) =
      pure P Q U (f.app U m) (g.app U n) := by
  have h := (adj X).unit.naturality
    (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf) f.val g.val)
  exact (congrArg (fun q => q.app (op U) (m ⊗ₜ[Γ(X,U)] n)) h).symm
lemma hom_ext {M N P : X.Modules} {f g : moduleTensor X M N ⟶ P}
    (h : ∀ U m n, f.app U (pure M N U m n) = g.app U (pure M N U m n)) : f = g := by
  apply ((adj X).homEquiv (presheaf M N) P).injective
  ext U : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  exact h U.unop m n
end
end MaximalSeshadri.TensorPure
end
end
section -- MOD 293: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.ClosedStalk
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {X Y : Scheme}
lemma closedImmersion_stalk_kernel (f : Y ⟶ X) [IsClosedImmersion f]
    (U : X.affineOpens) (y : Y) (hy : f y ∈ U.1) :
    RingHom.ker (f.stalkMap y).hom =
      (f.ker.ideal U).map (X.presheaf.germ U.1 (f y) hy).hom := by
  let V := f ⁻¹ᵁ U.1
  have hV : IsAffineOpen V := U.2.preimage f
  let p := U.2.primeIdealOf ⟨f y,hy⟩
  let q := hV.primeIdealOf ⟨y,hy⟩
  let φ := (f.app U.1).hom
  have hφ : Function.Surjective φ := f.app_surjective U.1 U.2
  have hpq : q.asIdeal.comap φ = p.asIdeal := by
    have h := IsAffineOpen.comap_primeIdealOf_appLE U.1 U.2 V hV le_rfl hy
    simpa [Scheme.Hom.appLE, p, q, φ, V] using congrArg PrimeSpectrum.asIdeal h
  have hmon : p.asIdeal.primeCompl.map φ = q.asIdeal.primeCompl := by
    have hc : p.asIdeal.primeCompl = (q.asIdeal.comap φ).primeCompl := by
      ext a
      simp only [Ideal.mem_primeCompl_iff, hpq]
    rw [hc]
    exact q.asIdeal.map_primeCompl_comap_of_surjective φ hφ
  let : Algebra Γ(X,U.1) (X.presheaf.stalk (f y)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨f y,hy⟩
  let : IsLocalization.AtPrime (X.presheaf.stalk (f y)) p.asIdeal :=
    U.2.isLocalization_stalk ⟨f y,hy⟩
  let : Algebra Γ(Y,V) (Y.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y,hy⟩
  let : IsLocalization.AtPrime (Y.presheaf.stalk y) q.asIdeal :=
    hV.isLocalization_stalk ⟨y,hy⟩
  have he : (f.stalkMap y).hom =
      IsLocalization.map (Y.presheaf.stalk y) φ (hmon.symm ▸ p.asIdeal.primeCompl.le_comap_map) := by
    apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
    ext a
    change (f.stalkMap y) (X.presheaf.germ U.1 (f y) hy a) = _
    rw [Scheme.Hom.germ_stalkMap_apply]
    exact (IsLocalization.map_eq (S := X.presheaf.stalk (f y))
      (Q := Y.presheaf.stalk y) (g := φ)
      (hmon.symm ▸ p.asIdeal.primeCompl.le_comap_map) a).symm
  rw [he, IsLocalization.ker_map (Y.presheaf.stalk y) φ hmon, Scheme.Hom.ker_apply]
  rfl
lemma subscheme_stalk_kernel (I : X.IdealSheafData)
    (U : X.affineOpens) (y : I.subscheme) (hy : I.subschemeι y ∈ U.1) :
    RingHom.ker (I.subschemeι.stalkMap y).hom =
      (I.ideal U).map (X.presheaf.germ U.1 (I.subschemeι y) hy).hom := by
  simpa using closedImmersion_stalk_kernel I.subschemeι U y hy
end
end MaximalSeshadri.Geometry
end
end
end
end
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {K : Type} [Field K] {X : Scheme}
public abbrev structuralStalkAlgebra (f : X ⟶ Spec (CommRingCat.of K)) (x : X) :
    Algebra K (X.presheaf.stalk x) :=
  ((X.presheaf.germ ⊤ x trivial).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)).toAlgebra
end
end MaximalSeshadri.Geometry
end
section -- MOD 409: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.ClosedColength
section
noncomputable section
section
namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {K : Type} [Field K] {X Y : Scheme}
public def structuralStalkMap (g : X ⟶ Spec (CommRingCat.of K)) (f : Y ⟶ X) (y : Y) :
    let _ := structuralStalkAlgebra g (f y)
    let _ := structuralStalkAlgebra (f ≫ g) y
    (X.presheaf.stalk (f y)) →ₐ[K] (Y.presheaf.stalk y) := by
  dsimp only
  letI := structuralStalkAlgebra g (f y)
  letI := structuralStalkAlgebra (f ≫ g) y
  refine { (f.stalkMap y).hom with commutes' := ?_ }
  intro scalar
  have image_mem : f y ∈ (⊤ : X.Opens) := trivial
  have point_mem : y ∈ (⊤ : Y.Opens) := trivial
  change f.stalkMap y (X.presheaf.germ ⊤ (f y) image_mem
    (g.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv scalar))) =
    Y.presheaf.germ ⊤ y point_mem
      ((f ≫ g).appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv scalar))
  rw [Scheme.Hom.comp_appTop, f.germ_stalkMap_apply]
  rfl
public def closedStalkQuotientEquiv (g : X ⟶ Spec (CommRingCat.of K))
    (f : Y ⟶ X) [IsClosedImmersion f] (U : X.affineOpens) (y : Y) (hy : f y ∈ U.1) :
    let _ := structuralStalkAlgebra g (f y)
    let _ := structuralStalkAlgebra (f ≫ g) y
    ((X.presheaf.stalk (f y)) ⧸
      ((f.ker.ideal U).map (X.presheaf.germ U.1 (f y) hy).hom)) ≃ₐ[K]
      (Y.presheaf.stalk y) := by
  dsimp only
  letI := structuralStalkAlgebra g (f y)
  letI := structuralStalkAlgebra (f ≫ g) y
  have kernel_eq : RingHom.ker (structuralStalkMap g f y) =
      (f.ker.ideal U).map (X.presheaf.germ U.1 (f y) hy).hom := by
    change RingHom.ker (f.stalkMap y).hom = _
    exact closedImmersion_stalk_kernel f U y hy
  exact (Ideal.quotientEquivAlgOfEq K kernel_eq.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := structuralStalkMap g f y)
      (by
        change Function.Surjective (f.stalkMap y)
        exact f.stalkMap_surjective y))

end
end MaximalSeshadri.Geometry
end
end
end
end

end OAI
namespace OMA.R_wp_nagata_biran_conjecture_R2
section
open AlgebraicGeometry CategoryTheory
open OAI.MaximalSeshadri.Geometry
def H1 : Prop :=
  (∀ {X : Scheme.{0}} (U : X.Opens) (M N : X.Modules) (V : U.toScheme.Opens)
      (m : M.val.obj (Opposite.op (U.ι ''ᵁ V))) (n : N.val.obj (Opposite.op (U.ι ''ᵁ V))),
      (moduleTensorRestrict U M N).hom.app V
        (OAI.MaximalSeshadri.TensorPure.pure M N (U.ι ''ᵁ V) m n) =
        OAI.MaximalSeshadri.TensorPure.pure (M.restrict U.ι) (N.restrict U.ι) V m n) ∧
    (∀ {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (a : Γ(X, U)) (m : M.val.obj (Opposite.op U)),
      let _ : Module Γ(X, U) (M.val.obj (Opposite.op U)) := (M.val.obj (Opposite.op U)).isModule
      (moduleTensorUnit M).hom.app U
        (OAI.MaximalSeshadri.TensorPure.pure (OAI.MaximalSeshadri.Frames.O X) M U a m) = a • m) ∧
    (∀ {X : Scheme.{0}} (U : X.Opens) {M N : X.Modules} {P : U.toScheme.Modules}
      {f g : (moduleTensor X M N).restrict U.ι ⟶ P},
      (∀ (V : U.toScheme.Opens) (m : M.val.obj (Opposite.op (U.ι ''ᵁ V)))
        (n : N.val.obj (Opposite.op (U.ι ''ᵁ V))),
        f.app V (OAI.MaximalSeshadri.TensorPure.pure M N (U.ι ''ᵁ V) m n) =
        g.app V (OAI.MaximalSeshadri.TensorPure.pure M N (U.ι ''ᵁ V) m n)) → f = g) ∧
    (∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules),
      cohomologyDimension f M 0 =
        let _ : Module ℂ Γ(M, ⊤) := Module.compHom Γ(M, ⊤) (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)
        Module.finrank ℂ Γ(M, ⊤)) ∧
    (∀ {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of ℂ)) {M N : X.Modules} (_ : M ≅ N) (n : ℕ),
      cohomologyDimension p M n = cohomologyDimension p N n) ∧
    (∀ {X : Scheme.{0}} [IsIntegral X] [CompactSpace X] (L : LineBundle X) {ι : Type}
      (s : ι → (OAI.MaximalSeshadri.Frames.O X ⟶ L.sheaf)),
      (⨆ i, sectionOpen X (s i)) = ⊤ →
      (∀ i, IsAffineOpen (sectionOpen X (s i))) → L.IsAmple)
def H2 : Prop :=
  (∀ (n : ℕ) {K S : Type} [Field K] [CommRing S] [Algebra K S]
      [Algebra.IsStandardSmoothOfRelativeDimension n K S] (ρ : S →ₐ[K] K),
      ∃ x : Fin n → S, (∀ i, ρ (x i) = 0) ∧
        (MvPolynomial.aeval (R := K) x).toRingHom.Etale) ∧
    (∀ {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S]
      [Algebra.FormallyUnramified R S] (q : Ideal S) [q.IsPrime],
      (q.under R).map (algebraMap R (Localization.AtPrime q)) =
        q.map (algebraMap S (Localization.AtPrime q))) ∧
    (∀ {A' : Type} [CommRing A'] [IsNoetherianRing A'] [IsDomain A'] [Algebra ℂ A']
      [Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ A'] (ρ' : A' →ₐ[ℂ] ℂ),
      ∃ τ : A' →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ,
        Function.Injective τ ∧
        (∀ a, MvPowerSeries.constantCoeff (τ a) = ρ' a) ∧
        (∀ n : ℕ, 0 < n → ∀ a : A',
          (∀ d : Fin 2 →₀ ℕ, d.degree < n → MvPowerSeries.coeff d (τ a) = 0) ↔
            a ∈ (RingHom.ker ρ') ^ n) ∧
        (∀ (n : ℕ) (p : MvPolynomial (Fin 2) ℂ), ∃ a : A',
          ∀ d : Fin 2 →₀ ℕ, d.degree < n → MvPowerSeries.coeff d (τ a) = p.coeff d))
def H3 : Prop :=
  ∀ {K S : Type} [Field K] [CommRing S] [Algebra K S]
      [Algebra.IsStandardSmoothOfRelativeDimension 2 K S]
      (ρ : S →ₐ[K] K) (I : Ideal S) [I.IsPrime],
      I ≤ RingHom.ker ρ → I ≠ RingHom.ker ρ →
      ∃ (c : S), c ∈ I ∧ ∃ s : S, ρ s ≠ 0 ∧
        I.map (algebraMap S (Localization.Away s)) =
          Ideal.span {algebraMap S (Localization.Away s) c}
def H4 : Prop :=
  (∀ (S : Surface) (L : LineBundle S.scheme),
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
end
end OMA.R_wp_nagata_biran_conjecture_R2
/-!
Pure-algebra Čech vanishing of `H^q(ℙ^N, M̃(n))` for `q ≥ 1` and `n ≫ 0`,
for any finitely generated `ℤ`-graded `MvPolynomial (Fin (N + 1)) ℂ`-module `M`.
-/
namespace CechSerre
open scoped BigOperators
section Simplex
variable {N : ℕ}
public abbrev Simp (N q : ℕ) := {A : Finset (Fin (N + 1)) // A.card = q + 1}
lemma card_erase_eq {A : Finset (Fin (N + 1))} {q : ℕ} (hA : A.card = q + 2)
    {j : Fin (N + 1)} (hj : j ∈ A) : (A.erase j).card = q + 1 := by
  rw [Finset.card_erase_of_mem hj, hA]; omega
lemma card_insert_eq {A : Finset (Fin (N + 1))} {q : ℕ} (hA : A.card = q + 1)
    {j : Fin (N + 1)} (hj : j ∉ A) : (insert j A).card = q + 2 := by
  rw [Finset.card_insert_of_notMem hj, hA]
public def pos (A : Finset (Fin (N + 1))) (j : Fin (N + 1)) : ℕ :=
  (A.filter (· < j)).card
public def sgn (A : Finset (Fin (N + 1))) (j : Fin (N + 1)) : ℂ :=
  (-1 : ℂ) ^ pos A j
lemma pos_insert_of_lt {A : Finset (Fin (N + 1))} {a j : Fin (N + 1)}
    (haj : a < j) (ha : a ∉ A) : pos (insert a A) j = pos A j + 1 := by
  unfold pos
  rw [Finset.filter_insert, if_pos haj, Finset.card_insert_of_notMem]
  simp [ha]
lemma pos_insert_of_gt {A : Finset (Fin (N + 1))} {a j : Fin (N + 1)}
    (hja : j < a) : pos (insert a A) j = pos A j := by
  unfold pos
  rw [Finset.filter_insert, if_neg (not_lt.mpr hja.le)]
lemma pos_erase_of_lt {A : Finset (Fin (N + 1))} {a j : Fin (N + 1)}
    (haj : a < j) (ha : a ∈ A) : pos A j = pos (A.erase a) j + 1 := by
  have := pos_insert_of_lt (A := A.erase a) haj (Finset.notMem_erase a A)
  rwa [Finset.insert_erase ha] at this
lemma pos_erase_of_gt {A : Finset (Fin (N + 1))} {a j : Fin (N + 1)}
    (hja : j < a) (ha : a ∈ A) : pos A j = pos (A.erase a) j := by
  have := pos_insert_of_gt (A := A.erase a) hja
  rwa [Finset.insert_erase ha] at this
lemma sgn_mul_swap {A : Finset (Fin (N + 1))} {a b : Fin (N + 1)}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    sgn A a * sgn (A.erase a) b + sgn A b * sgn (A.erase b) a = 0 := by
  rcases lt_or_gt_of_ne hab with h | h
  · unfold sgn; rw [pos_erase_of_lt h ha, pos_erase_of_gt h hb]; ring
  · unfold sgn; rw [pos_erase_of_gt h ha, pos_erase_of_lt h hb]; ring
lemma sgn_sq (A : Finset (Fin (N + 1))) (j : Fin (N + 1)) :
    sgn A j * sgn A j = 1 := by
  unfold sgn; rw [← pow_add, ← two_mul, pow_mul]; norm_num
public def cechD {q : ℕ} (B : Finset (Fin (N + 1)))
    (c : Simp N q → ℂ) (A : Simp N (q + 1)) : ℂ :=
  if B ⊆ A.1 then
    ∑ j ∈ A.1.attach, if B ⊆ A.1.erase j.1 then
      sgn A.1 j.1 * c ⟨A.1.erase j.1, card_erase_eq A.2 j.2⟩
    else 0
  else 0
public def cechH {q : ℕ} (B : Finset (Fin (N + 1))) (i₀ : Fin (N + 1))
    (c : Simp N (q + 1) → ℂ) (A : Simp N q) : ℂ :=
  if B ⊆ A.1 then
    if hi : i₀ ∉ A.1 then
      sgn (insert i₀ A.1) i₀ * c ⟨insert i₀ A.1, card_insert_eq A.2 hi⟩
    else 0
  else 0
lemma cech_homotopy_eq {q : ℕ} (B : Finset (Fin (N + 1))) (i₀ : Fin (N + 1)) (hi₀ : i₀ ∉ B)
    (c : Simp N (q + 1) → ℂ) (hc : ∀ A, ¬ B ⊆ A.1 → c A = 0)
    (A : Simp N (q + 1)) :
    cechD B (cechH B i₀ c) A + cechH B i₀ (cechD B c) A = c A := by
  by_cases hBA : B ⊆ A.1
  · by_cases hiA : i₀ ∈ A.1
    · have h2 : cechH B i₀ (cechD B c) A = 0 := by simp [cechH, hBA, hiA]
      rw [h2, add_zero, cechD, if_pos hBA]
      rw [Finset.sum_eq_single (⟨i₀, hiA⟩ : {x // x ∈ A.1})]
      · have hBsub : B ⊆ A.1.erase i₀ := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => hi₀ (h ▸ hx), hBA hx⟩
        rw [if_pos hBsub, cechH, if_pos hBsub, dif_pos (Finset.notMem_erase i₀ A.1)]
        have hins : insert i₀ (A.1.erase i₀) = A.1 := Finset.insert_erase hiA
        have h1 : sgn (insert i₀ (A.1.erase i₀)) i₀ = sgn A.1 i₀ := by rw [hins]
        have h2 : c ⟨insert i₀ (A.1.erase i₀),
            card_insert_eq (card_erase_eq A.2 hiA) (Finset.notMem_erase i₀ A.1)⟩ = c A :=
          congrArg c (Subtype.ext hins)
        dsimp only []
        rw [h1, h2, ← mul_assoc, sgn_sq, one_mul]
      · intro j _ hji
        have hne : j.1 ≠ i₀ := fun h => hji (Subtype.ext h)
        split_ifs with hBj
        · rw [cechH, if_pos hBj, dif_neg (not_not.mpr (Finset.mem_erase.mpr ⟨hne.symm, hiA⟩)), mul_zero]
        · rfl
      · intro h; exact absurd (Finset.mem_attach _ _) h
    · have hBins : B ⊆ insert i₀ A.1 := hBA.trans (Finset.subset_insert i₀ A.1)
      rw [cechD, if_pos hBA, cechH, if_pos hBA, dif_pos hiA, cechD, if_pos hBins]
      rw [Finset.mul_sum]
      have hsplit :
          ∑ j ∈ (insert i₀ A.1).attach, sgn (insert i₀ A.1) i₀ *
            (if B ⊆ (insert i₀ A.1).erase j.1 then
              sgn (insert i₀ A.1) j.1 * c ⟨(insert i₀ A.1).erase j.1,
                card_erase_eq (card_insert_eq A.2 hiA) j.2⟩
            else 0) =
          c A + ∑ j ∈ A.1.attach, sgn (insert i₀ A.1) i₀ *
            (if B ⊆ (insert i₀ A.1).erase j.1 then
              sgn (insert i₀ A.1) j.1 * c ⟨(insert i₀ A.1).erase j.1,
                card_erase_eq (card_insert_eq A.2 hiA) (Finset.mem_insert_of_mem j.2)⟩
            else 0) := by
        have hmap : ∀ f : {x // x ∈ insert i₀ A.1} → ℂ,
            ∑ j ∈ (insert i₀ A.1).attach, f j =
            f ⟨i₀, Finset.mem_insert_self i₀ A.1⟩ +
            ∑ j ∈ A.1.attach, f ⟨j.1, Finset.mem_insert_of_mem j.2⟩ := by
          intro f
          let g (x : Fin (N + 1)) : ℂ := if hx : x ∈ insert i₀ A.1 then f ⟨x, hx⟩ else 0
          have h1 : ∑ j ∈ (insert i₀ A.1).attach, f j = ∑ x ∈ insert i₀ A.1, g x := by
            rw [← Finset.sum_attach (insert i₀ A.1) g]
            apply Finset.sum_congr rfl; intro j _
            dsimp only [g]; rw [dif_pos j.2]
          have h2 : ∑ j ∈ A.1.attach, f ⟨j.1, Finset.mem_insert_of_mem j.2⟩ = ∑ x ∈ A.1, g x := by
            rw [← Finset.sum_attach A.1 g]
            apply Finset.sum_congr rfl; intro j _
            dsimp only [g]; rw [dif_pos (Finset.mem_insert_of_mem j.2)]
          rw [h1, h2, Finset.sum_insert hiA]
          simp [g]
        rw [hmap]; congr 1
        rw [if_pos (by simpa [Finset.erase_insert hiA] using hBA)]
        have heq : (⟨(insert i₀ A.1).erase i₀,
            card_erase_eq (card_insert_eq A.2 hiA) (Finset.mem_insert_self i₀ A.1)⟩ : Simp N (q + 1)) = A :=
          Subtype.ext (Finset.erase_insert hiA)
        rw [heq, ← mul_assoc, sgn_sq, one_mul]
      rw [hsplit]
      have hcancel :
          (∑ j ∈ A.1.attach, if B ⊆ A.1.erase j.1 then
            sgn A.1 j.1 * cechH B i₀ c ⟨A.1.erase j.1, card_erase_eq A.2 j.2⟩
          else 0) +
          (∑ j ∈ A.1.attach, sgn (insert i₀ A.1) i₀ *
            if B ⊆ (insert i₀ A.1).erase j.1 then
              sgn (insert i₀ A.1) j.1 * c ⟨(insert i₀ A.1).erase j.1,
                card_erase_eq (card_insert_eq A.2 hiA) (Finset.mem_insert_of_mem j.2)⟩
            else 0) = 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero; intro j _
        have hji : j.1 ≠ i₀ := fun h => hiA (h ▸ j.2)
        have hBj_iff : B ⊆ (insert i₀ A.1).erase j.1 ↔ B ⊆ A.1.erase j.1 := by
          constructor
          · intro h x hx
            have hm := Finset.mem_erase.mp (h hx)
            refine Finset.mem_erase.mpr ⟨hm.1, ?_⟩
            rcases Finset.mem_insert.mp hm.2 with rfl | hA
            · exact absurd hx hi₀
            · exact hA
          · intro h x hx
            have hm := Finset.mem_erase.mp (h hx)
            exact Finset.mem_erase.mpr ⟨hm.1, Finset.mem_insert_of_mem hm.2⟩
        by_cases hBj : B ⊆ A.1.erase j.1
        · rw [if_pos hBj, if_pos (hBj_iff.mpr hBj)]
          have hi_not : i₀ ∉ A.1.erase j.1 := fun h => hiA (Finset.mem_of_mem_erase h)
          rw [cechH, if_pos hBj, dif_pos hi_not]
          have hset : insert i₀ (A.1.erase j.1) = (insert i₀ A.1).erase j.1 := by
            ext x; simp only [Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨hji.symm, Or.inl rfl⟩
              · exact ⟨h1, Or.inr h2⟩
            · rintro ⟨h1, rfl | h2⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨h1, h2⟩
          have hsub : (⟨insert i₀ (A.1.erase j.1),
              card_insert_eq (card_erase_eq A.2 j.2) hi_not⟩ : Simp N (q + 1)) =
              ⟨(insert i₀ A.1).erase j.1,
                card_erase_eq (card_insert_eq A.2 hiA) (Finset.mem_insert_of_mem j.2)⟩ :=
            Subtype.ext hset
          rw [hsub, hset]
          have hsgn : sgn A.1 j.1 * sgn ((insert i₀ A.1).erase j.1) i₀ +
              sgn (insert i₀ A.1) i₀ * sgn (insert i₀ A.1) j.1 = 0 := by
            rcases lt_or_gt_of_ne hji with hlt | hgt
            · unfold sgn
              rw [pos_insert_of_gt hlt, pos_erase_of_lt hlt (Finset.mem_insert_of_mem j.2)]
              ring
            · unfold sgn
              rw [pos_insert_of_lt hgt hiA, pos_erase_of_gt hgt (Finset.mem_insert_of_mem j.2)]
              ring
          have := congrArg (· * c ⟨(insert i₀ A.1).erase j.1,
            card_erase_eq (card_insert_eq A.2 hiA) (Finset.mem_insert_of_mem j.2)⟩) hsgn
          simpa [add_mul, mul_assoc, zero_mul] using this
        · rw [if_neg hBj, if_neg (mt hBj_iff.mp hBj), mul_zero, add_zero]
      rw [← add_assoc, add_comm _ (c A), add_assoc, hcancel, add_zero]
  · rw [cechD, if_neg hBA, cechH, if_neg hBA, add_zero, hc A hBA]
lemma cech_exact_of_ne_univ {q : ℕ} (B : Finset (Fin (N + 1))) (hB : B ≠ Finset.univ)
    (c : Simp N (q + 1) → ℂ) (hc : ∀ A, ¬ B ⊆ A.1 → c A = 0)
    (hd : cechD B c = 0) :
    ∃ b : Simp N q → ℂ, (∀ A, ¬ B ⊆ A.1 → b A = 0) ∧ cechD B b = c := by
  have hex : ∃ i₀ : Fin (N + 1), i₀ ∉ B := by
    by_contra h; push Not at h; exact hB (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨cechH B i₀ c, fun A hA => by simp [cechH, hA], funext fun A => ?_⟩
  have := cech_homotopy_eq B i₀ hi₀ c hc A
  rw [hd] at this
  have h0 : cechH B i₀ (0 : Simp N (q + 2) → ℂ) A = 0 := by simp [cechH]
  simpa [h0] using this
end Simplex
section GradedModules
public noncomputable abbrev PolyS (N : ℕ) := MvPolynomial (Fin (N + 1)) ℂ
public noncomputable def ProdX (N : ℕ) (A : Finset (Fin (N + 1))) : PolyS N :=
  ∏ i ∈ A, MvPolynomial.X i
lemma prodX_isHomogeneous (N : ℕ) (A : Finset (Fin (N + 1))) :
    (ProdX N A).IsHomogeneous A.card := by
  unfold ProdX
  have h := MvPolynomial.IsHomogeneous.prod A (fun i : Fin (N + 1) => (MvPolynomial.X i : PolyS N))
    (fun _ => 1) (fun i _ => MvPolynomial.isHomogeneous_X ℂ i)
  simpa using h
lemma prodX_pow_isHomogeneous (N : ℕ) (A : Finset (Fin (N + 1))) (k : ℕ) :
    ((ProdX N A) ^ k).IsHomogeneous (k * A.card) := by
  simpa [mul_comm] using (prodX_isHomogeneous N A).pow k
lemma prodX_fac (N : ℕ) {A A' : Finset (Fin (N + 1))} (hsub : A ⊆ A') :
    ProdX N A' = ProdX N (A' \ A) * ProdX N A := by
  unfold ProdX
  rw [mul_comm, ← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
/-- A `ℤ`-graded `ℂ[x₀,…,x_N]`-module with a finite set of homogeneous generators. -/
public structure GrMod (N : ℕ) where
  M : Type
  [add : AddCommGroup M]
  [mod : Module (PolyS N) M]
  [cmod : Module ℂ M]
  [tower : IsScalarTower ℂ (PolyS N) M]
  gr : ℤ → Submodule ℂ M
  smul_hom : ∀ {d e : ℤ} {p : PolyS N} {m : M},
    0 ≤ d → p.IsHomogeneous d.toNat → m ∈ gr e → p • m ∈ gr (d + e)
  is_sum : ∀ m : M, ∃ s : Finset ℤ, ∃ f : ℤ → M, (∀ d ∈ s, f d ∈ gr d) ∧ m = ∑ d ∈ s, f d
  is_indep : ∀ (s : Finset ℤ) (f : ℤ → M), (∀ d ∈ s, f d ∈ gr d) →
    (∑ d ∈ s, f d = 0) → ∀ d ∈ s, f d = 0
  fg : ∃ (r : ℕ) (a : Fin r → ℤ) (v : Fin r → M),
    (∀ j, v j ∈ gr (a j)) ∧
    Submodule.span (PolyS N) (Set.range v) = ⊤
public instance {N : ℕ} (G : GrMod N) : AddCommGroup G.M := G.add
public instance {N : ℕ} (G : GrMod N) : Module (PolyS N) G.M := G.mod
public instance {N : ℕ} (G : GrMod N) : Module ℂ G.M := G.cmod
public instance {N : ℕ} (G : GrMod N) : IsScalarTower ℂ (PolyS N) G.M := G.tower
/-- `ℂ`-module instance on `LocalizedModule` via `PolyS N`. -/
public noncomputable instance locCModule {N : ℕ} (G : GrMod N) (A : Finset (Fin (N + 1))) :
    Module ℂ (LocalizedModule (Submonoid.powers (ProdX N A)) G.M) :=
  Module.compHom _ (MvPolynomial.C : ℂ →+* PolyS N)
/-- Canonical power element in `Submonoid.powers (ProdX N A)`. -/
public noncomputable def powEl (N : ℕ) (A : Finset (Fin (N + 1))) (k : ℕ) :
    Submonoid.powers (ProdX N A) :=
  ⟨(ProdX N A) ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩
/-- Degree-`n` piece of `G` localized at `ProdX N A`. -/
public noncomputable def GrMod.loc {N : ℕ} (G : GrMod N) (A : Finset (Fin (N + 1))) (n : ℤ) :
    Submodule ℂ (LocalizedModule (Submonoid.powers (ProdX N A)) G.M) where
  carrier := {z | ∃ (m : G.M) (k : ℕ),
    m ∈ G.gr (n + (k : ℤ) * (A.card : ℤ)) ∧
    z = LocalizedModule.mk m (powEl N A k)}
  zero_mem' := ⟨0, 0, (G.gr _).zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m₁, k₁, hm₁, rfl⟩ ⟨m₂, k₂, hm₂, rfl⟩
    refine ⟨(ProdX N A) ^ k₂ • m₁ + (ProdX N A) ^ k₁ • m₂, k₁ + k₂, ?_, ?_⟩
    · apply (G.gr _).add_mem
      · have h := G.smul_hom (Int.natCast_nonneg (k₂ * A.card))
          (by rw [Int.toNat_natCast]; exact prodX_pow_isHomogeneous N A k₂) hm₁
        convert h using 2; push_cast; ring
      · have h := G.smul_hom (Int.natCast_nonneg (k₁ * A.card))
          (by rw [Int.toNat_natCast]; exact prodX_pow_isHomogeneous N A k₁) hm₂
        convert h using 2; push_cast; ring
    · rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [Submonoid.smul_def, Submonoid.coe_mul, powEl, pow_add, smul_add, smul_smul]
  smul_mem' := by
    rintro c _ ⟨m, k, hm, rfl⟩
    refine ⟨c • m, k, (G.gr _).smul_mem c hm, ?_⟩
    change (MvPolynomial.C c : PolyS N) • LocalizedModule.mk m (powEl N A k) = _
    rw [LocalizedModule.smul'_mk]
    congr 1
    exact (algebra_compatible_smul (PolyS N) c m).symm
/-- Exponent uniqueness for `ProdX N A` when `A.Nonempty`. -/
lemma prodX_pow_inj (N : ℕ) {A : Finset (Fin (N + 1))} (hA : A.Nonempty)
    {k₁ k₂ : ℕ} (h : (ProdX N A) ^ k₁ = (ProdX N A) ^ k₂) : k₁ = k₂ := by
  obtain ⟨i₀, hi₀⟩ := hA
  let ev : PolyS N →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = i₀ then Polynomial.X else 1)
  have hev : ev (ProdX N A) = Polynomial.X := by
    unfold ProdX
    rw [map_prod, Finset.prod_eq_single i₀]
    · simp [ev]
    · intro i _ hne; simp [ev, hne]
    · intro h; exact absurd hi₀ h
  have := congrArg (fun p => (ev p).natDegree) h
  simpa only [map_pow, hev, Polynomial.natDegree_X_pow] using this
/-- Explicit restriction map `G.loc A n →ₗ[ℂ] G.loc A' n` using `prodX_pow_inj`. -/
public noncomputable def GrMod.locRes {N : ℕ} (G : GrMod N) {A A' : Finset (Fin (N + 1))}
    (hsub : A ⊆ A') (n : ℤ) : G.loc A n →ₗ[ℂ] G.loc A' n := by
  let kOf (s : Submonoid.powers (ProdX N A)) : ℕ :=
    if A.Nonempty then s.2.choose else 0
  have hkOf (s : Submonoid.powers (ProdX N A)) : (ProdX N A) ^ kOf s = s.1 := by
    by_cases hA : A.Nonempty
    · simp only [kOf, if_pos hA]; exact s.2.choose_spec
    · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      obtain ⟨k, hk⟩ := s.2
      simp only [kOf, if_neg hA, pow_zero]
      rw [← hk, hAe]; simp [ProdX]
  have hkOf_pow (k : ℕ) (hA : A.Nonempty) :
      kOf (powEl N A k) = k :=
    prodX_pow_inj N hA (hkOf (powEl N A k))
  let g (z : LocalizedModule (Submonoid.powers (ProdX N A)) G.M) :
      LocalizedModule (Submonoid.powers (ProdX N A')) G.M :=
    LocalizedModule.liftOn z (fun p =>
      LocalizedModule.mk (((ProdX N (A' \ A)) ^ kOf p.2) • p.1) (powEl N A' (kOf p.2)))
    (by
      rintro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ h
      obtain ⟨t, ht⟩ := h
      obtain ⟨k₀, hk₀⟩ := t.2
      rw [LocalizedModule.mk_eq]
      refine ⟨powEl N A' k₀, ?_⟩
      have hfac := prodX_fac N hsub
      have ht' : (ProdX N A) ^ (k₀ + kOf s₂) • m₁ = (ProdX N A) ^ (k₀ + kOf s₁) • m₂ := by
        simpa [Submonoid.smul_def, hk₀, hkOf s₁, hkOf s₂, pow_add, mul_smul] using ht
      have hmul := congrArg (fun x => (ProdX N (A' \ A)) ^ (k₀ + kOf s₁ + kOf s₂) • x) ht'
      simp only [smul_smul] at hmul
      change (ProdX N A') ^ k₀ • ((ProdX N A') ^ kOf s₂ • ((ProdX N (A' \ A)) ^ kOf s₁ • m₁)) =
        (ProdX N A') ^ k₀ • ((ProdX N A') ^ kOf s₁ • ((ProdX N (A' \ A)) ^ kOf s₂ • m₂))
      set a := ProdX N (A' \ A); set b := ProdX N A
      simp only [smul_smul, hfac, mul_pow] at hmul ⊢
      convert hmul using 2 <;> ring)
  have hg_mk (m : G.M) (k : ℕ) :
      g (LocalizedModule.mk m (powEl N A k)) =
        LocalizedModule.mk (((ProdX N (A' \ A)) ^ k) • m) (powEl N A' k) := by
    simp only [g, LocalizedModule.liftOn_mk]
    by_cases hA : A.Nonempty
    · rw [hkOf_pow k hA]
    · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      subst hAe
      have hk0 : kOf (powEl N ∅ k) = 0 := by simp [kOf]
      rw [hk0, pow_zero, one_smul, LocalizedModule.mk_eq]
      exact ⟨1, by
        show (1 : PolyS N) • ((ProdX N A') ^ k • m) =
          (1 : PolyS N) • ((1 : PolyS N) • ((ProdX N (A' \ ∅)) ^ k • m))
        simp [Finset.sdiff_empty]⟩
  refine {
    toFun := fun z => ⟨g z.1, by
      obtain ⟨m, k, hm, hz⟩ := z.2
      refine ⟨((ProdX N (A' \ A)) ^ k) • m, k, ?_, by rw [hz, hg_mk]⟩
      have h := G.smul_hom (Int.natCast_nonneg (k * (A' \ A).card))
        (by rw [Int.toNat_natCast]; exact prodX_pow_isHomogeneous N (A' \ A) k) hm
      have hc : (A' \ A).card + A.card = A'.card :=
        Finset.card_sdiff_add_card_eq_card hsub
      have hc' : ((A' \ A).card : ℤ) + (A.card : ℤ) = (A'.card : ℤ) := by exact_mod_cast hc
      rwa [show ((k * (A' \ A).card : ℕ) : ℤ) + (n + (k : ℤ) * (A.card : ℤ)) = n + (k : ℤ) * (A'.card : ℤ) by push_cast; rw [← hc']; ring] at h⟩
    map_add' := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      apply Subtype.ext
      obtain ⟨m₁, k₁, _, rfl⟩ := hx
      obtain ⟨m₂, k₂, _, rfl⟩ := hy
      change g (LocalizedModule.mk m₁ (powEl N A k₁) +
          LocalizedModule.mk m₂ (powEl N A k₂)) =
        g (LocalizedModule.mk m₁ (powEl N A k₁)) +
        g (LocalizedModule.mk m₂ (powEl N A k₂))
      rw [LocalizedModule.mk_add_mk, hg_mk, hg_mk]
      have hsum_eq :
          LocalizedModule.mk ((powEl N A k₂) • m₁ + (powEl N A k₁) • m₂)
            (powEl N A k₁ * powEl N A k₂) =
          LocalizedModule.mk ((ProdX N A) ^ k₂ • m₁ + (ProdX N A) ^ k₁ • m₂)
            (powEl N A (k₁ + k₂)) := by
        rw [LocalizedModule.mk_eq]; exact ⟨1, by simp [powEl, pow_add, add_comm]⟩
      rw [hsum_eq, hg_mk, LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [Submonoid.smul_def, one_smul, Submonoid.coe_mul]
      change ((ProdX N A') ^ k₁ * (ProdX N A') ^ k₂) • ((ProdX N (A' \ A)) ^ (k₁ + k₂) • ((ProdX N A) ^ k₂ • m₁ + (ProdX N A) ^ k₁ • m₂)) =
        (ProdX N A') ^ (k₁ + k₂) • ((ProdX N A') ^ k₂ • ((ProdX N (A' \ A)) ^ k₁ • m₁) + (ProdX N A') ^ k₁ • ((ProdX N (A' \ A)) ^ k₂ • m₂))
      rw [prodX_fac N hsub, mul_pow, mul_pow, mul_pow, pow_add, pow_add]
      set a := ProdX N (A' \ A)
      set b := ProdX N A
      simp only [smul_add, smul_smul]
      have e1 : (a ^ k₁ * b ^ k₁) * (a ^ k₂ * b ^ k₂) * (a ^ k₁ * a ^ k₂ * b ^ k₂) =
          (a ^ k₁ * a ^ k₂ * (b ^ k₁ * b ^ k₂)) * (a ^ k₂ * b ^ k₂ * a ^ k₁) := by ring
      have e2 : (a ^ k₁ * b ^ k₁) * (a ^ k₂ * b ^ k₂) * (a ^ k₁ * a ^ k₂ * b ^ k₁) =
          (a ^ k₁ * a ^ k₂ * (b ^ k₁ * b ^ k₂)) * (a ^ k₁ * b ^ k₁ * a ^ k₂) := by ring
      rw [e1, e2]
    map_smul' := by
      rintro c ⟨x, hx⟩
      apply Subtype.ext
      obtain ⟨m, k, _, rfl⟩ := hx
      change g ((MvPolynomial.C c : PolyS N) • LocalizedModule.mk m (powEl N A k)) =
        (MvPolynomial.C c : PolyS N) • g (LocalizedModule.mk m (powEl N A k))
      rw [LocalizedModule.smul'_mk, hg_mk, hg_mk, LocalizedModule.smul'_mk]
      congr 1; exact smul_comm _ _ _ }
lemma GrMod.locRes_mk {N : ℕ} (G : GrMod N) {A A' : Finset (Fin (N + 1))} (hsub : A ⊆ A')
    (n : ℤ) (m : G.M) (k : ℕ) (hm : m ∈ G.gr (n + (k : ℤ) * (A.card : ℤ))) :
    (G.locRes hsub n ⟨LocalizedModule.mk m (powEl N A k), ⟨m, k, hm, rfl⟩⟩).1 =
      LocalizedModule.mk (((ProdX N (A' \ A)) ^ k) • m) (powEl N A' k) := by
  dsimp only [GrMod.locRes, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [LocalizedModule.liftOn_mk]
  by_cases hA : A.Nonempty
  · have hk : (if A.Nonempty then (powEl N A k).2.choose else 0) = k := by
      rw [if_pos hA]; exact prodX_pow_inj N hA (powEl N A k).2.choose_spec
    rw [hk]
  · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst hAe
    simp [hA, powEl, ProdX, Finset.sdiff_empty, LocalizedModule.mk_eq]
lemma GrMod.locRes_comp {N : ℕ} (G : GrMod N) {A B C : Finset (Fin (N + 1))}
    (h1 : A ⊆ B) (h2 : B ⊆ C) (n : ℤ) (z : G.loc A n) :
    G.locRes h2 n (G.locRes h1 n z) = G.locRes (h1.trans h2) n z := by
  apply Subtype.ext
  obtain ⟨m, k, hm, hz⟩ := z.2
  have hz' : z = ⟨LocalizedModule.mk m (powEl N A k), ⟨m, k, hm, rfl⟩⟩ := Subtype.ext hz
  rw [hz']
  have hB_mem : ((ProdX N (B \ A)) ^ k) • m ∈ G.gr (n + (k : ℤ) * (B.card : ℤ)) := by
    have h := G.smul_hom (Int.natCast_nonneg _)
      (by rw [Int.toNat_natCast]; exact prodX_pow_isHomogeneous N (B \ A) k) hm
    have hc : (B \ A).card + A.card = B.card := Finset.card_sdiff_add_card_eq_card h1
    have hc' : ((B \ A).card : ℤ) + (A.card : ℤ) = (B.card : ℤ) := by exact_mod_cast hc
    rwa [show ((k * (B \ A).card : ℕ) : ℤ) + (n + (k : ℤ) * (A.card : ℤ)) = n + (k : ℤ) * (B.card : ℤ) by push_cast; rw [← hc']; ring] at h
  have h1_eq : G.locRes h1 n ⟨LocalizedModule.mk m (powEl N A k), ⟨m, k, hm, rfl⟩⟩ =
      ⟨LocalizedModule.mk (((ProdX N (B \ A)) ^ k) • m) (powEl N B k),
        ⟨((ProdX N (B \ A)) ^ k) • m, k, hB_mem, rfl⟩⟩ :=
    Subtype.ext (G.locRes_mk h1 n m k hm)
  rw [h1_eq, G.locRes_mk h2 n _ k hB_mem, G.locRes_mk (h1.trans h2) n m k hm]
  have hfs : ProdX N (C \ A) = ProdX N (C \ B) * ProdX N (B \ A) := by
    unfold ProdX
    rw [← Finset.prod_union]
    · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun ⟨hc, ha⟩ => by by_cases hb : x ∈ B; exact Or.inr ⟨hb, ha⟩; exact Or.inl ⟨hc, hb⟩,
        fun h => h.elim (fun ⟨hc, hb⟩ => ⟨hc, fun ha => hb (h1 ha)⟩) (fun ⟨hb, ha⟩ => ⟨h2 hb, ha⟩)⟩
    · exact Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  rw [smul_smul, ← mul_pow, ← hfs]
public abbrev Cech {N : ℕ} (G : GrMod N) (n : ℤ) (q : ℕ) :=
  ∀ A : Simp N q, G.loc A.1 n
public noncomputable def cechDiff {N : ℕ} (G : GrMod N) (n : ℤ) (q : ℕ)
    (c : Cech G n q) : Cech G n (q + 1) := fun A =>
  ∑ j ∈ A.1.attach, sgn A.1 j.1 • G.locRes (Finset.erase_subset j.1 A.1) n
    (c ⟨A.1.erase j.1, card_erase_eq A.2 j.2⟩)
lemma cechDiff_sq_zero {N : ℕ} (G : GrMod N) (n : ℤ) (q : ℕ) (f : Cech G n q) :
    cechDiff G n (q + 1) (cechDiff G n q f) = 0 := by
  classical
  funext A
  simp only [cechDiff, map_sum, map_smul, Finset.smul_sum, GrMod.locRes_comp]
  let S : Finset (Fin (N + 1) × Fin (N + 1)) :=
    A.1.biUnion fun i => (A.1.erase i).image fun j => (i, j)
  let term (p : Fin (N + 1) × Fin (N + 1)) : G.loc A.1 n :=
    if h : p.1 ∈ A.1 ∧ p.2 ∈ A.1.erase p.1 then
      (sgn A.1 p.1 * sgn (A.1.erase p.1) p.2) •
        G.locRes ((Finset.erase_subset p.2 _).trans (Finset.erase_subset p.1 A.1)) n
          (f ⟨(A.1.erase p.1).erase p.2, card_erase_eq (card_erase_eq A.2 h.1) h.2⟩)
    else 0
  have hsum_eq :
      ∑ i ∈ A.1.attach, ∑ j ∈ (A.1.erase i.1).attach,
        sgn A.1 i.1 • sgn (A.1.erase i.1) j.1 •
          G.locRes ((Finset.erase_subset j.1 _).trans (Finset.erase_subset i.1 A.1)) n
            (f ⟨(A.1.erase i.1).erase j.1, card_erase_eq (card_erase_eq A.2 i.2) j.2⟩) =
      ∑ p ∈ S, term p := by
    rw [Finset.sum_biUnion]
    · rw [← Finset.sum_attach A.1]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_image (fun x _ y _ h => congrArg Prod.snd h), ← Finset.sum_attach (A.1.erase i.1)]
      apply Finset.sum_congr rfl; intro j _
      simp only [term, i.2, j.2, and_self, dite_true, smul_smul]
    · intro i _ j _ hij
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hp2
      exact hij (congrArg Prod.fst h).symm
  rw [hsum_eq]
  refine Finset.sum_involution
    (fun p _ => (p.2, p.1))
    (fun p hp => ?_)
    (fun p hp _ => ?_)
    (fun p hp => ?_)
    (fun _ _ => rfl)
  · obtain ⟨i, hi, hp'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp'
    rcases Finset.mem_erase.mp hj with ⟨hji, hjA⟩
    have hi' : i ∈ A.1.erase j := Finset.mem_erase.mpr ⟨hji.symm, hi⟩
    have hset : (A.1.erase i).erase j = (A.1.erase j).erase i := Finset.erase_right_comm
    have hsub : (⟨(A.1.erase i).erase j, card_erase_eq (card_erase_eq A.2 hi) hj⟩ : Simp N q) =
        ⟨(A.1.erase j).erase i, card_erase_eq (card_erase_eq A.2 hjA) hi'⟩ := Subtype.ext hset
    have hlr : G.locRes ((Finset.erase_subset j _).trans (Finset.erase_subset i A.1)) n
        (f ⟨(A.1.erase i).erase j, card_erase_eq (card_erase_eq A.2 hi) hj⟩) =
      G.locRes ((Finset.erase_subset i _).trans (Finset.erase_subset j A.1)) n
        (f ⟨(A.1.erase j).erase i, card_erase_eq (card_erase_eq A.2 hjA) hi'⟩) := by
      have hgen : ∀ (S₁ S₂ : Finset (Fin (N + 1))) (h1 : S₁ ⊆ A.1) (h2 : S₂ ⊆ A.1)
          (c1 : S₁.card = q + 1) (c2 : S₂.card = q + 1), S₁ = S₂ →
          G.locRes h1 n (f ⟨S₁, c1⟩) = G.locRes h2 n (f ⟨S₂, c2⟩) := by
        rintro S₁ _ h1 h2 c1 c2 rfl; rfl
      exact hgen _ _ _ _ _ _ hset
    simp only [term, hi, hj, hjA, hi', and_self, dite_true, hlr, ← add_smul,
      sgn_mul_swap hi hjA hji.symm, zero_smul]
  · obtain ⟨i, _, hp'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp'
    intro heq; exact (Finset.mem_erase.mp hj).1 (congrArg Prod.fst heq)
  · obtain ⟨i, hi, hp'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp'
    rcases Finset.mem_erase.mp hj with ⟨hji, hjA⟩
    exact Finset.mem_biUnion.mpr ⟨j, hjA, Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hji.symm, hi⟩, rfl⟩⟩
end GradedModules
section PolyVanishing
variable (N : ℕ)
public noncomputable abbrev Laur (N : ℕ) := AddMonoidAlgebra ℂ (Fin (N + 1) → ℤ)
/-- `PolyS N` as a `GrMod N`. -/
public noncomputable def GrMod.poly : GrMod N where
  M := PolyS N
  gr d := if 0 ≤ d then MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d.toNat else ⊥
  smul_hom := by
    intro d e p m hd hp hm
    split_ifs at hm ⊢ with he hde
    · have hp' : p.IsHomogeneous d.toNat := hp
      have hm' : m.IsHomogeneous e.toNat := hm
      change (p * m).IsHomogeneous (d + e).toNat
      rw [show (d + e).toNat = d.toNat + e.toNat by omega]
      exact hp'.mul hm'
    · simp only [Submodule.mem_bot] at hm; simp [hm]
    · omega
    · simp only [Submodule.mem_bot] at hm; simp [hm]
  is_sum := by
    intro p
    refine ⟨(Finset.range (p.totalDegree + 1)).image (fun k : ℕ => (k : ℤ)),
      fun d => if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat p else 0, ?_, ?_⟩
    · intro d _; dsimp only []; split_ifs with hd
      · exact MvPolynomial.homogeneousComponent_isHomogeneous d.toNat p
      · exact Submodule.zero_mem _
    · rw [Finset.sum_image (g := fun k : ℕ => (k : ℤ)) (fun a _ b _ h => Int.ofNat.inj h)]
      simpa only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] using (MvPolynomial.sum_homogeneousComponent p).symm
  is_indep := by
    intro s f hf hsum d hd
    ext α
    have h0 : MvPolynomial.coeff α (∑ e ∈ s, f e) = 0 := by rw [hsum, MvPolynomial.coeff_zero]
    rw [MvPolynomial.coeff_sum] at h0
    by_cases hdeg : (α.sum fun _ k => k) = d.toNat ∧ 0 ≤ d
    · rw [Finset.sum_eq_single d] at h0
      · simpa using h0
      · intro e he hne
        have hfe := hf e he
        split_ifs at hfe with he0
        · by_contra hcnz
          have := hfe hcnz
          simp only [Finsupp.weight_apply] at this
          have h1 : (α.sum fun _ k => k) = e.toNat := by simpa using this
          omega
        · simp only [Submodule.mem_bot] at hfe; simp [hfe]
      · intro h; exact absurd hd h
    · have hfd := hf d hd
      split_ifs at hfd with hd0
      · by_contra hcnz
        have := hfd hcnz
        simp only [Finsupp.weight_apply] at this
        exact hdeg ⟨by simpa using this, hd0⟩
      · simp only [Submodule.mem_bot] at hfd; simp [hfd]
  fg := ⟨1, fun _ => 0, fun _ => 1,
    fun _ => by change (1 : PolyS N) ∈ if 0 ≤ (0 : ℤ) then _ else ⊥; rw [if_pos le_rfl]; exact MvPolynomial.isHomogeneous_one (Fin (N + 1)) ℂ,
    by
      rw [eq_top_iff]; intro p _
      have : p = p • (1 : PolyS N) := by simp
      rw [this]
      exact Submodule.smul_mem _ p (Submodule.subset_span ⟨0, rfl⟩)⟩
public def expToInt (N : ℕ) (α : Fin (N + 1) →₀ ℕ) : Fin (N + 1) → ℤ := fun i => (α i : ℤ)
public noncomputable def toLaur (N : ℕ) : PolyS N →ₐ[ℂ] Laur N :=
  MvPolynomial.aeval (fun i => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℂ))
lemma toLaur_monomial (α : Fin (N + 1) →₀ ℕ) (c : ℂ) :
    toLaur N (MvPolynomial.monomial α c) = AddMonoidAlgebra.single (expToInt N α) c := by
  classical
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hc : toLaur N (MvPolynomial.C c) = AddMonoidAlgebra.single 0 c := by simp [toLaur, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def]
  rw [hc]
  have hprod : ∏ i ∈ α.support, toLaur N (MvPolynomial.X i ^ α i) =
      AddMonoidAlgebra.single (∑ i ∈ α.support, (α i : ℤ) • Pi.single i (1 : ℤ)) (1 : ℂ) := by
    induction α.support using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, map_pow, ih]
      have hx : toLaur N (MvPolynomial.X a) = AddMonoidAlgebra.single (Pi.single a (1 : ℤ)) (1 : ℂ) := by
        simp [toLaur]
      rw [hx, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1
  rw [hprod, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  congr 1; funext i
  simp only [expToInt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
    mul_one, mul_zero]
  by_cases hi : i ∈ α.support
  · simp [hi]
  · simp [hi, Finsupp.notMem_support_iff.mp hi]
public def chiA (N : ℕ) (A : Finset (Fin (N + 1))) : Fin (N + 1) → ℤ := fun i => if i ∈ A then 1 else 0
lemma toLaur_prodX (A : Finset (Fin (N + 1))) :
    toLaur N (ProdX N A) = AddMonoidAlgebra.single (chiA N A) (1 : ℂ) := by
  classical
  unfold ProdX
  rw [map_prod]
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, AddMonoidAlgebra.one_def]
    exact congrArg (fun e => AddMonoidAlgebra.single e (1 : ℂ))
      (funext fun i => (if_neg (Finset.notMem_empty i)).symm)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih]
    have hx : toLaur N (MvPolynomial.X a) = AddMonoidAlgebra.single (Pi.single a (1 : ℤ)) (1 : ℂ) := by
      simp [toLaur]
    rw [hx, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1; funext i
    simp only [chiA, Finset.mem_insert, Pi.add_apply, Pi.single_apply]
    by_cases hia : i = a
    · subst hia; simp [ha]
    · simp [hia]
lemma toLaur_injective : Function.Injective (toLaur N) := by
  intro p q hpq
  ext α
  have h1 (r : PolyS N) : (toLaur N r).coeff (expToInt N α) = r.coeff α := by
    conv_lhs => rw [r.as_sum]
    simp only [map_sum, toLaur_monomial, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hmem : α ∈ r.support
    · rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hne; rw [if_neg]; intro heq; apply hne; ext i
        have := congrFun heq i; simp only [expToInt] at this; exact_mod_cast this
      · intro h; exact absurd hmem h
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      apply Finset.sum_eq_zero; intro β hβ; rw [if_neg]; intro heq; apply hmem
      have : β = α := by ext i; have := congrFun heq i; simp only [expToInt] at this; exact_mod_cast this
      exact this ▸ hβ
  rw [← h1 p, ← h1 q, hpq]
lemma toLaur_hom_deg {p : PolyS N} {d : ℕ} (hp : p.IsHomogeneous d)
    {α : Fin (N + 1) → ℤ} (hα : (toLaur N p).coeff α ≠ 0) :
    (∀ i, 0 ≤ α i) ∧ ∑ i, α i = (d : ℤ) := by
  classical
  conv_lhs at hα => rw [p.as_sum]
  simp only [map_sum, toLaur_monomial, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hα
  obtain ⟨β, hβ, hβ_eq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  split_ifs at hβ_eq with hba
  · rw [← hba]
    refine ⟨fun i => Int.natCast_nonneg _, ?_⟩
    have hdeg := hp (MvPolynomial.mem_support_iff.mp hβ)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    have hsum_nat : ∑ i : Fin (N + 1), β i = d := by
      have hf : (∑ i : Fin (N + 1), β i) = (β.sum fun _ c => c) :=
        (Finsupp.sum_fintype β (fun _ c => c) (fun _ => rfl)).symm
      rw [hf]
      exact hdeg
    show ∑ i : Fin (N + 1), (β i : ℤ) = (d : ℤ)
    exact_mod_cast hsum_nat
  · exact absurd rfl hβ_eq
lemma single_mul_apply_eq (d : Fin (N + 1) → ℤ) (f : Laur N) (α : Fin (N + 1) → ℤ) :
    (AddMonoidAlgebra.single d (1 : ℂ) * f).coeff α = f.coeff (α - d) := by
  classical
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hm : α - d ∈ f.coeff.support
  · rw [Finset.sum_eq_single (α - d)]
    · simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single]
    · intro β _ hne
      rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
      intro h; exact hne (eq_sub_of_add_eq' h)
    · intro h; exact absurd hm h
  · rw [Finsupp.notMem_support_iff.mp hm]
    apply Finset.sum_eq_zero; intro β hβ
    rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
    intro h; exact hm (eq_sub_of_add_eq' h ▸ hβ)
private noncomputable def kOfProd (A : Finset (Fin (N + 1)))
    (s : Submonoid.powers (ProdX N A)) : ℕ :=
  if A.Nonempty then s.2.choose else 0
private lemma kOfProd_spec (A : Finset (Fin (N + 1))) (s : Submonoid.powers (ProdX N A)) :
    (ProdX N A) ^ kOfProd N A s = s.1 := by
  by_cases hA : A.Nonempty
  · simp only [kOfProd, if_pos hA]; exact s.2.choose_spec
  · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    obtain ⟨k, hk⟩ := s.2
    simp only [kOfProd, if_neg hA, pow_zero]
    rw [← hk, hAe]; simp [ProdX]
private lemma kOfProd_pow (A : Finset (Fin (N + 1))) (k : ℕ) :
    -(kOfProd N A (powEl N A k) : ℤ) • chiA N A = -(k : ℤ) • chiA N A := by
  by_cases hA : A.Nonempty
  · have hk : kOfProd N A (powEl N A k) = k := by
      simp only [kOfProd, if_pos hA]; exact prodX_pow_inj N hA (powEl N A k).2.choose_spec
    rw [hk]
  · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst hAe
    have hchi0 : chiA N ∅ = 0 := funext fun i => if_neg (Finset.notMem_empty i)
    simp [hchi0]
private noncomputable def polyLocRaw (A : Finset (Fin (N + 1)))
    (z : LocalizedModule (Submonoid.powers (ProdX N A)) (PolyS N)) : Laur N :=
  LocalizedModule.liftOn z
    (fun p => AddMonoidAlgebra.single (-(kOfProd N A p.2 : ℤ) • chiA N A) (1 : ℂ) * toLaur N p.1)
    (by
      rintro ⟨p₁, s₁⟩ ⟨p₂, s₂⟩ h
      obtain ⟨t, ht⟩ := h
      obtain ⟨k₀, hk₀⟩ := t.2
      have ht' : (ProdX N A) ^ (k₀ + kOfProd N A s₂) * p₁ =
          (ProdX N A) ^ (k₀ + kOfProd N A s₁) * p₂ := by
        simpa [Submonoid.smul_def, smul_eq_mul, hk₀, kOfProd_spec N A s₁, kOfProd_spec N A s₂,
          pow_add, mul_assoc] using ht
      have hL := congrArg (toLaur N) ht'
      simp only [map_mul, map_pow, toLaur_prodX, AddMonoidAlgebra.single_pow, one_pow] at hL
      have hL' := congrArg (fun x =>
        AddMonoidAlgebra.single (-((k₀ + kOfProd N A s₁ + kOfProd N A s₂ : ℕ) : ℤ) • chiA N A)
          (1 : ℂ) * x) hL
      simp only [← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul] at hL'
      have e1 : -((k₀ + kOfProd N A s₁ + kOfProd N A s₂ : ℕ) : ℤ) • chiA N A +
          (k₀ + kOfProd N A s₂) • chiA N A = -(kOfProd N A s₁ : ℤ) • chiA N A := by
        funext i; simp; ring
      have e2 : -((k₀ + kOfProd N A s₁ + kOfProd N A s₂ : ℕ) : ℤ) • chiA N A +
          (k₀ + kOfProd N A s₁) • chiA N A = -(kOfProd N A s₂ : ℤ) • chiA N A := by
        funext i; simp; ring
      simpa only [e1, e2] using hL')
private lemma polyLocRaw_mk (A : Finset (Fin (N + 1))) (p : PolyS N) (k : ℕ) :
    polyLocRaw N A (LocalizedModule.mk p (powEl N A k)) =
      AddMonoidAlgebra.single (-(k : ℤ) • chiA N A) (1 : ℂ) * toLaur N p := by
  simp only [polyLocRaw, LocalizedModule.liftOn_mk, kOfProd_pow]
public noncomputable def polyLocToLaur (A : Finset (Fin (N + 1))) (n : ℤ) :
    (GrMod.poly N).loc A n →ₗ[ℂ] Laur N where
  toFun := fun z => polyLocRaw N A z.1
  map_add' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hx' : ∃ (p : PolyS N) (k : ℕ),
        p ∈ (GrMod.poly N).gr (n + (k : ℤ) * (A.card : ℤ)) ∧
          x = LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) p (powEl N A k) := hx
    have hy' : ∃ (p : PolyS N) (k : ℕ),
        p ∈ (GrMod.poly N).gr (n + (k : ℤ) * (A.card : ℤ)) ∧
          y = LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) p (powEl N A k) := hy
    obtain ⟨p₁, k₁, _, rfl⟩ := hx'
    obtain ⟨p₂, k₂, _, rfl⟩ := hy'
    change polyLocRaw N A (LocalizedModule.mk p₁ (powEl N A k₁) + LocalizedModule.mk p₂ (powEl N A k₂)) =
      polyLocRaw N A (LocalizedModule.mk p₁ (powEl N A k₁)) +
        polyLocRaw N A (LocalizedModule.mk p₂ (powEl N A k₂))
    rw [LocalizedModule.mk_add_mk, polyLocRaw_mk, polyLocRaw_mk]
    have hsum : LocalizedModule.mk ((powEl N A k₂) • p₁ + (powEl N A k₁) • p₂)
        (powEl N A k₁ * powEl N A k₂) =
        LocalizedModule.mk ((ProdX N A) ^ k₂ * p₁ + (ProdX N A) ^ k₁ * p₂)
          (powEl N A (k₁ + k₂)) := by
      rw [LocalizedModule.mk_eq]; exact ⟨1, by simp [Submonoid.smul_def, powEl, pow_add]⟩
    rw [hsum, polyLocRaw_mk]
    simp only [map_add, map_mul, map_pow, toLaur_prodX, AddMonoidAlgebra.single_pow, one_pow,
      mul_add, ← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul]
    have e1 : -((k₁ + k₂ : ℕ) : ℤ) • chiA N A + k₂ • chiA N A = -(k₁ : ℤ) • chiA N A := by
      funext i; simp; ring
    have e2 : -((k₁ + k₂ : ℕ) : ℤ) • chiA N A + k₁ • chiA N A = -(k₂ : ℤ) • chiA N A := by
      funext i; simp; ring
    rw [e1, e2]
  map_smul' c z := by
    let x : LocalizedModule (Submonoid.powers (ProdX N A)) (PolyS N) := z.1
    change polyLocRaw N A ((MvPolynomial.C c : PolyS N) • x) = c • polyLocRaw N A x
    refine LocalizedModule.induction_on (fun p s => ?_) x
    have hs : ∃ k : ℕ, (ProdX N A) ^ k = s.1 := s.2
    obtain ⟨k, hk⟩ := hs
    have hseq : s = powEl N A k := Subtype.ext hk.symm
    rw [hseq, LocalizedModule.smul'_mk, polyLocRaw_mk, polyLocRaw_mk, smul_eq_mul, map_mul]
    have hc : toLaur N (MvPolynomial.C c) = algebraMap ℂ (Laur N) c := by simp [toLaur]
    rw [hc, ← mul_assoc, mul_comm (AddMonoidAlgebra.single _ 1), mul_assoc, ← Algebra.smul_def]
lemma polyLocToLaur_mk (A : Finset (Fin (N + 1))) (n : ℤ) (p : PolyS N) (k : ℕ)
    (hp : p ∈ (GrMod.poly N).gr (n + (k : ℤ) * (A.card : ℤ))) :
    polyLocToLaur N A n
      ⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) p (powEl N A k), ⟨p, k, hp, rfl⟩⟩ =
      AddMonoidAlgebra.single (-(k : ℤ) • chiA N A) (1 : ℂ) * toLaur N p :=
  polyLocRaw_mk N A p k
lemma polyLocToLaur_injective (A : Finset (Fin (N + 1))) (n : ℤ) :
    Function.Injective (polyLocToLaur N A n) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, ⟨p, k, hp, rfl⟩⟩ h0
  apply Subtype.ext
  rw [polyLocToLaur_mk N A n p k hp] at h0
  have h1 := congrArg (fun z => AddMonoidAlgebra.single ((k : ℤ) • chiA N A) (1 : ℂ) * z) h0
  simp only [mul_zero, ← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul] at h1
  have hz : ((k : ℤ) • chiA N A) + (-(k : ℤ) • chiA N A) = 0 := by simp
  rw [hz, ← AddMonoidAlgebra.one_def, one_mul] at h1
  have hp0 : p = 0 := toLaur_injective N (show toLaur N p = toLaur N 0 by rw [map_zero]; exact h1)
  simp [hp0]
lemma polyLocToLaur_support (A : Finset (Fin (N + 1))) (n : ℤ)
    (z : (GrMod.poly N).loc A n) {α : Fin (N + 1) → ℤ}
    (hα : (polyLocToLaur N A n z).coeff α ≠ 0) :
    (∀ i ∉ A, 0 ≤ α i) ∧ ∑ i, α i = n := by
  have hz_ex : ∃ (p : PolyS N) (k : ℕ),
      p ∈ (GrMod.poly N).gr (n + (k : ℤ) * (A.card : ℤ)) ∧
        z.1 = LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) p (powEl N A k) := z.2
  obtain ⟨p, k, hp, hz⟩ := hz_ex
  have hz' : z = ⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) p (powEl N A k), ⟨p, k, hp, rfl⟩⟩ := Subtype.ext hz
  rw [hz', polyLocToLaur_mk N A n p k hp, single_mul_apply_eq] at hα
  have hβ : (toLaur N p).coeff (α + (k : ℤ) • chiA N A) ≠ 0 := by simpa [sub_neg_eq_add] using hα
  change p ∈ if 0 ≤ n + (k : ℤ) * (A.card : ℤ) then MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ (n + (k : ℤ) * (A.card : ℤ)).toNat else ⊥ at hp
  split_ifs at hp with hpos
  · have hp' : p.IsHomogeneous (n + (k : ℤ) * (A.card : ℤ)).toNat := hp
    obtain ⟨hnn, hsum⟩ := toLaur_hom_deg N hp' hβ
    refine ⟨fun i hi => by simpa [chiA, hi] using hnn i, ?_⟩
    have hchi : ∑ i : Fin (N + 1), chiA N A i = (A.card : ℤ) := by simp [chiA]
    simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum, hchi] at hsum
    have hnn' : ((n + (k : ℤ) * (A.card : ℤ)).toNat : ℤ) = n + (k : ℤ) * (A.card : ℤ) :=
      Int.toNat_of_nonneg hpos
    linarith
  · simp only [Submodule.mem_bot] at hp; rw [hp, map_zero] at hβ; exact absurd rfl hβ
lemma polyLocToLaur_locRes {A A' : Finset (Fin (N + 1))} (hsub : A ⊆ A') (n : ℤ)
    (z : (GrMod.poly N).loc A n) :
    polyLocToLaur N A' n ((GrMod.poly N).locRes hsub n z) = polyLocToLaur N A n z := by
  have hz_ex : ∃ (p : PolyS N) (k : ℕ),
      p ∈ (GrMod.poly N).gr (n + (k : ℤ) * (A.card : ℤ)) ∧
        z.1 = LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) p (powEl N A k) := z.2
  obtain ⟨p, k, hp, hz⟩ := hz_ex
  have hz' : z = ⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) p (powEl N A k), ⟨p, k, hp, rfl⟩⟩ := Subtype.ext hz
  rw [hz']
  have hA'_mem : ((ProdX N (A' \ A)) ^ k) * p ∈ (GrMod.poly N).gr (n + (k : ℤ) * (A'.card : ℤ)) := by
    have h := (GrMod.poly N).smul_hom (Int.natCast_nonneg _)
      (by rw [Int.toNat_natCast]; exact prodX_pow_isHomogeneous N (A' \ A) k) hp
    have hc : (A' \ A).card + A.card = A'.card := Finset.card_sdiff_add_card_eq_card hsub
    have hc' : ((A' \ A).card : ℤ) + (A.card : ℤ) = (A'.card : ℤ) := by exact_mod_cast hc
    rwa [show ((k * (A' \ A).card : ℕ) : ℤ) + (n + (k : ℤ) * (A.card : ℤ)) = n + (k : ℤ) * (A'.card : ℤ) by push_cast; rw [← hc']; ring] at h
  have hres : (GrMod.poly N).locRes hsub n ⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) p (powEl N A k), ⟨p, k, hp, rfl⟩⟩ =
      ⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A')) (((ProdX N (A' \ A)) ^ k) * p) (powEl N A' k),
        ⟨((ProdX N (A' \ A)) ^ k) * p, k, hA'_mem, rfl⟩⟩ :=
    Subtype.ext ((GrMod.poly N).locRes_mk hsub n p k hp)
  rw [hres, polyLocToLaur_mk N A' n _ k hA'_mem, polyLocToLaur_mk N A n p k hp]
  simp only [map_mul, map_pow, toLaur_prodX, AddMonoidAlgebra.single_pow, one_pow,
    ← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul]
  congr 2; funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, chiA, Finset.mem_sdiff]
  by_cases h1 : i ∈ A
  · simp [h1, hsub h1]
  · by_cases h2 : i ∈ A' <;> simp [h1, h2]
lemma polyLocToLaur_surj (A : Finset (Fin (N + 1))) (n : ℤ) (f : Laur N)
    (hf : ∀ α, f.coeff α ≠ 0 → (∀ i ∉ A, 0 ≤ α i) ∧ ∑ i, α i = n) :
    ∃ z : (GrMod.poly N).loc A n, polyLocToLaur N A n z = f := by
  classical
  let k : ℕ := f.coeff.support.sup fun α => A.sup fun i => (-α i).toNat
  let αToNat (α : Fin (N + 1) → ℤ) : Fin (N + 1) →₀ ℕ :=
    Finsupp.onFinset Finset.univ (fun i => (α i + (k : ℤ) * chiA N A i).toNat) (fun _ _ => Finset.mem_univ _)
  let p : PolyS N := ∑ α ∈ f.coeff.support, MvPolynomial.monomial (αToNat α) (f.coeff α)
  have hcast (α : Fin (N + 1) → ℤ) (hα : α ∈ f.coeff.support) :
      expToInt N (αToNat α) = α + (k : ℤ) • chiA N A := by
    funext i
    simp only [expToInt, αToNat, Finsupp.onFinset_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hnn : 0 ≤ α i + (k : ℤ) * chiA N A i := by
      by_cases hi : i ∈ A
      · have h1 : (-α i).toNat ≤ A.sup (fun i => (-α i).toNat) := Finset.le_sup (f := fun i => (-α i).toNat) hi
        have h2 : A.sup (fun i => (-α i).toNat) ≤ k := Finset.le_sup (f := fun α => A.sup fun i => (-α i).toNat) hα
        simp only [chiA, if_pos hi, mul_one]; omega
      · simp only [chiA, if_neg hi, mul_zero, add_zero]
        exact (hf α (Finsupp.mem_support_iff.mp hα)).1 i hi
    exact Int.toNat_of_nonneg hnn
  have hp_mem : p ∈ (GrMod.poly N).gr (n + (k : ℤ) * (A.card : ℤ)) := by
    change p ∈ if 0 ≤ n + (k : ℤ) * (A.card : ℤ) then MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ (n + (k : ℤ) * (A.card : ℤ)).toNat else ⊥
    by_cases hne : f.coeff.support.Nonempty
    · obtain ⟨α₀, hα₀⟩ := hne
      have hchi : ∑ i : Fin (N + 1), chiA N A i = (A.card : ℤ) := by simp [chiA]
      have hdeg0 : ∑ i, (α₀ + (k : ℤ) • chiA N A) i = n + (k : ℤ) * (A.card : ℤ) := by
        simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul,
          ← Finset.mul_sum, hchi, (hf α₀ (Finsupp.mem_support_iff.mp hα₀)).2]
      have hnn_d : 0 ≤ n + (k : ℤ) * (A.card : ℤ) := by
        rw [← hdeg0, ← hcast α₀ hα₀]; exact Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)
      rw [if_pos hnn_d]
      apply Submodule.sum_mem; intro α hα
      apply MvPolynomial.isHomogeneous_monomial
      have hdeg : ∑ i, (α + (k : ℤ) • chiA N A) i = n + (k : ℤ) * (A.card : ℤ) := by
        simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul,
          ← Finset.mul_sum, hchi, (hf α (Finsupp.mem_support_iff.mp hα)).2]
      rw [← hcast α hα] at hdeg
      have hsum_eq : ∑ i : Fin (N + 1), αToNat α i = (n + (k : ℤ) * (A.card : ℤ)).toNat := by
        have hcast_eq : ((∑ i : Fin (N + 1), αToNat α i : ℕ) : ℤ) =
            ((n + (k : ℤ) * (A.card : ℤ)).toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hnn_d, Nat.cast_sum]
          simpa only [expToInt] using hdeg
        exact_mod_cast hcast_eq
      show (αToNat α).sum (fun _ c => c) = _
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact hsum_eq
    · have hsupp : f.coeff.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hp0 : p = 0 := by simp [p, hsupp]
      rw [hp0]; exact Submodule.zero_mem _
  refine ⟨⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) p (powEl N A k), ⟨p, k, hp_mem, rfl⟩⟩, ?_⟩
  rw [polyLocToLaur_mk N A n p k hp_mem]
  simp only [p, map_sum, toLaur_monomial, Finset.mul_sum]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum]
  apply Finset.sum_congr rfl; intro α hα
  rw [AddMonoidAlgebra.single_mul_single, one_mul, hcast α hα]
  simp
private lemma cech_vanish_poly_step {N q' : ℕ} (B : Finset (Fin (N + 1))) (hB : B ≠ Finset.univ)
    (cα : Simp N (q' + 1) → ℂ)
    (hsub : ∀ A : Simp N (q' + 1), ¬ B ⊆ A.1 → cα A = 0)
    (hzero : ∀ A : Simp N (q' + 2),
      ∑ j ∈ A.1.attach, sgn A.1 j.1 * cα ⟨A.1.erase j.1, card_erase_eq A.2 j.2⟩ = 0) :
    ∃ bα : Simp N q' → ℂ, (∀ A, ¬ B ⊆ A.1 → bα A = 0) ∧ cechD B bα = cα := by
  apply cech_exact_of_ne_univ B hB cα hsub
  funext A
  by_cases hBA : B ⊆ A.1
  · rw [cechD, if_pos hBA, Pi.zero_apply]
    calc ∑ j ∈ A.1.attach, (if B ⊆ A.1.erase j.1 then sgn A.1 j.1 * cα ⟨A.1.erase j.1, card_erase_eq A.2 j.2⟩ else 0)
        = ∑ j ∈ A.1.attach, sgn A.1 j.1 * cα ⟨A.1.erase j.1, card_erase_eq A.2 j.2⟩ := by
          apply Finset.sum_congr rfl; intro j _
          by_cases hBj : B ⊆ A.1.erase j.1
          · rw [if_pos hBj]
          · rw [if_neg hBj, hsub _ hBj, mul_zero]
      _ = 0 := hzero A
  · rw [cechD, if_neg hBA, Pi.zero_apply]
theorem cech_vanish_poly {q' : ℕ} {n : ℤ} (hn : -(N : ℤ) ≤ n)
    (c : Cech (GrMod.poly N) n (q' + 1)) (hc : cechDiff (GrMod.poly N) n (q' + 1) c = 0) :
    ∃ b : Cech (GrMod.poly N) n q', cechDiff (GrMod.poly N) n q' b = c := by
  classical
    let exps : Finset (Fin (N + 1) → ℤ) :=
      Finset.univ.biUnion fun A : Simp N (q' + 1) => (polyLocToLaur N A.1 n (c A)).coeff.support
    let Bα (α : Fin (N + 1) → ℤ) : Finset (Fin (N + 1)) := Finset.univ.filter fun i => α i < 0
    have hBα_sub (α : Fin (N + 1) → ℤ) (A : Simp N (q' + 1))
        (h : ¬ Bα α ⊆ A.1) : (polyLocToLaur N A.1 n (c A)).coeff α = 0 := by
      by_contra hnz
      have hs := (polyLocToLaur_support N A.1 n (c A) hnz).1
      apply h; intro i hi
      by_contra hnot
      exact (not_le.mpr (Finset.mem_filter.mp hi).2) (hs i hnot)
    have hBα_ne_univ (α : Fin (N + 1) → ℤ) (hα : α ∈ exps) : Bα α ≠ Finset.univ := by
      obtain ⟨A₀, _, hA₀⟩ := Finset.mem_biUnion.mp hα
      have hsum := (polyLocToLaur_support N A₀.1 n (c A₀) (Finsupp.mem_support_iff.mp hA₀)).2
      intro huniv
      have hneg : ∀ i : Fin (N + 1), α i ≤ -1 := fun i => by
        have := (Finset.mem_filter.mp (huniv.symm ▸ Finset.mem_univ i)).2; omega
      have hle : ∑ i : Fin (N + 1), α i ≤ -((N + 1 : ℕ) : ℤ) := by
        calc ∑ i : Fin (N + 1), α i ≤ ∑ _i : Fin (N + 1), (-1 : ℤ) := Finset.sum_le_sum fun i _ => hneg i
          _ = -((N + 1 : ℕ) : ℤ) := by simp
      omega
    have hdeg_exps (α : Fin (N + 1) → ℤ) (hα : α ∈ exps) : ∑ i, α i = n := by
      obtain ⟨A₀, _, hA₀⟩ := Finset.mem_biUnion.mp hα
      exact (polyLocToLaur_support N A₀.1 n (c A₀) (Finsupp.mem_support_iff.mp hA₀)).2
    have hex_b (α : Fin (N + 1) → ℤ) (hα : α ∈ exps) :
        ∃ bα : Simp N q' → ℂ, (∀ A, ¬ Bα α ⊆ A.1 → bα A = 0) ∧
          cechD (Bα α) bα = fun (A : Simp N (q' + 1)) => (polyLocToLaur N A.1 n (c A)).coeff α := by
      apply cech_vanish_poly_step (Bα α) (hBα_ne_univ α hα)
        (fun (A : Simp N (q' + 1)) => (polyLocToLaur N A.1 n (c A)).coeff α) (hBα_sub α)
      intro A
      have hL := congrArg (fun z => (polyLocToLaur N A.1 n z).coeff α) (congrFun hc A)
      rw [Pi.zero_apply, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hL
      have hstep0 : polyLocToLaur N A.1 n (cechDiff (GrMod.poly N) n (q' + 1) c A) =
          ∑ j ∈ A.1.attach, sgn A.1 j.1 • polyLocToLaur N (A.1.erase j.1) n (c ⟨A.1.erase j.1, card_erase_eq A.2 j.2⟩) := by
        rw [cechDiff, map_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [map_smul, polyLocToLaur_locRes]
      rw [hstep0, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hL
      rw [← hL]
      apply Finset.sum_congr rfl; intro j _
      simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    choose bα hbα_supp hbα_eq using fun α : exps => hex_b α.1 α.2
    let bLaur (A : Simp N q') : Laur N := ∑ α : exps, AddMonoidAlgebra.single α.1 (bα α A)
    have hb_sup (A : Simp N q') (β : Fin (N + 1) → ℤ) (hβ : (bLaur A).coeff β ≠ 0) :
        (∀ i ∉ A.1, 0 ≤ β i) ∧ ∑ i, β i = n := by
      simp only [bLaur, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hβ
      obtain ⟨α, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
      split_ifs at hne with heq
      · rw [← heq]
        refine ⟨fun i hi => ?_, hdeg_exps α.1 α.2⟩
        by_contra hlt; push Not at hlt
        exact hne (hbα_supp α A (fun hsub => hi (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))))
      · exact absurd rfl hne
    choose b hb_eq using fun A => polyLocToLaur_surj N A.1 n (bLaur A) (hb_sup A)
    refine ⟨b, funext fun A => polyLocToLaur_injective N A.1 n ?_⟩
    apply AddMonoidAlgebra.coeff_injective; ext α
    have hstep1 : polyLocToLaur N A.1 n (cechDiff (GrMod.poly N) n q' b A) =
        ∑ j ∈ A.1.attach, sgn A.1 j.1 • bLaur ⟨A.1.erase j.1, card_erase_eq A.2 j.2⟩ := by
      rw [cechDiff, map_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [map_smul, polyLocToLaur_locRes]
      exact congrArg (sgn A.1 j.1 • ·) (hb_eq ⟨A.1.erase j.1, card_erase_eq A.2 j.2⟩)
    rw [hstep1, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp_rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    have hb_coeff (B : Simp N q') : (bLaur B).coeff α =
        ∑ β : exps, (if β.1 = α then bα β B else 0) := by
      simp only [bLaur, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp_rw [hb_coeff]
    by_cases hα : α ∈ exps
    · let α' : exps := ⟨α, hα⟩
      have hsum_eq :
          ∑ j ∈ A.1.attach, sgn A.1 j.1 *
            ∑ β : exps, (if β.1 = α then bα β ⟨A.1.erase j.1, card_erase_eq A.2 j.2⟩ else 0) =
          ∑ j ∈ A.1.attach, sgn A.1 j.1 * bα α' ⟨A.1.erase j.1, card_erase_eq A.2 j.2⟩ := by
        apply Finset.sum_congr rfl; intro j _; congr 1
        rw [Finset.sum_eq_single α']
        · simp [α']
        · intro β _ hne; exact if_neg (fun h => hne (Subtype.ext h))
        · intro h; exact absurd (Finset.mem_univ α') h
      rw [hsum_eq, ← congrFun (hbα_eq α') A]
      by_cases hBA : Bα α ⊆ A.1
      · rw [cechD, if_pos hBA]
        apply Finset.sum_congr rfl; intro j _
        by_cases hBj : Bα α ⊆ A.1.erase j.1
        · rw [if_pos hBj]
        · rw [if_neg hBj, hbα_supp α' _ hBj, mul_zero]
      · rw [cechD, if_neg hBA]
        apply Finset.sum_eq_zero; intro j _
        exact mul_eq_zero_of_right _ (hbα_supp α' _ (fun h => hBA (h.trans (Finset.erase_subset j.1 A.1))))
    · have hc0 : (polyLocToLaur N A.1 n (c A)).coeff α = 0 := by
        by_contra hnz
        exact hα (Finset.mem_biUnion.mpr ⟨A, Finset.mem_univ A, Finsupp.mem_support_iff.mpr hnz⟩)
      rw [hc0]
      apply Finset.sum_eq_zero; intro j _
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun β _ => if_neg (fun h => hα (by rw [← h]; exact β.2)))
theorem cech_H0_poly (hN : 1 ≤ N) (n : ℕ)
    (t : Cech (GrMod.poly N) n 0)
    (hcompat : cechDiff (GrMod.poly N) n 0 t = 0) :
    ∃ F : PolyS N, F.IsHomogeneous n ∧
      ∀ A : Simp N 0, polyLocToLaur N A.1 n (t A) = toLaur N F := by
  classical
  let s (i : Fin (N + 1)) : Simp N 0 := ⟨{i}, by simp⟩
  have heq_all (i j : Fin (N + 1)) :
      polyLocToLaur N {i} n (t (s i)) = polyLocToLaur N {j} n (t (s j)) := by
    by_cases hij : i = j
    · subst hij; rfl
    · let A : Simp N 1 := ⟨{i, j}, Finset.card_pair hij⟩
      have hL := congrArg (polyLocToLaur N A.1 n) (congrFun hcompat A)
      simp only [cechDiff, map_sum, map_smul, polyLocToLaur_locRes] at hL
      rw [Pi.zero_apply, map_zero] at hL
      have hpair : ∀ f : {x // x ∈ A.1} → Laur N,
          ∑ x ∈ A.1.attach, f x =
          f ⟨i, by simp [A]⟩ + f ⟨j, by simp [A]⟩ := by
        intro f
        let g (x : Fin (N + 1)) : Laur N := if hx : x ∈ A.1 then f ⟨x, hx⟩ else 0
        have h1 : ∑ x ∈ A.1.attach, f x = ∑ x ∈ A.1, g x := by
          rw [← Finset.sum_attach A.1 g]; apply Finset.sum_congr rfl; intro x _; dsimp only [g]; rw [dif_pos x.2]
        rw [h1]; change ∑ x ∈ ({i, j} : Finset _), g x = _; rw [Finset.sum_pair hij]
        dsimp only [g]; rw [dif_pos (by simp [A]), dif_pos (by simp [A])]
      rw [hpair] at hL
      have hs1 : (⟨A.1.erase i, card_erase_eq A.2 (by simp [A])⟩ : Simp N 0) = s j :=
        Subtype.ext (by
          ext x; simp only [A, s, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => h2.resolve_left h1, fun h => ⟨h ▸ Ne.symm hij, Or.inr h⟩⟩)
      have hs2 : (⟨A.1.erase j, card_erase_eq A.2 (by simp [A])⟩ : Simp N 0) = s i :=
        Subtype.ext (by
          ext x; simp only [A, s, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => h2.resolve_right h1, fun h => ⟨h ▸ hij, Or.inl h⟩⟩)
      have hcongr : ∀ {u v : Simp N 0}, u = v →
          polyLocToLaur N u.1 n (t u) = polyLocToLaur N v.1 n (t v) := by
        rintro u _ rfl; rfl
      have ht1 := hcongr hs1
      have ht2 := hcongr hs2
      rw [ht1, ht2] at hL
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hp1 : sgn A.1 i = 1 := by
          unfold sgn pos
          have he : A.1.filter (· < i) = ∅ := by
            ext x; simp only [A, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and, not_lt]
            rintro (rfl | rfl)
            · exact le_rfl
            · exact hlt.le
          rw [he]; simp
        have hp2 : sgn A.1 j = -1 := by
          unfold sgn pos
          rw [show A.1.filter (· < j) = {i} by
            ext x; simp only [A, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩
              · rfl
              · exact absurd hx (lt_irrefl _)
            · rintro rfl; exact ⟨Or.inl rfl, hlt⟩]
          simp
        rw [hp1, hp2, one_smul, neg_one_smul] at hL
        exact neg_inj.mp (eq_neg_of_add_eq_zero_right hL)
      · have hp1 : sgn A.1 i = -1 := by
          unfold sgn pos
          rw [show A.1.filter (· < i) = {j} by
            ext x; simp only [A, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩
              · exact absurd hx (lt_irrefl _)
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, hgt⟩]
          simp
        have hp2 : sgn A.1 j = 1 := by
          unfold sgn pos
          have he : A.1.filter (· < j) = ∅ := by
            ext x; simp only [A, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and, not_lt]
            rintro (rfl | rfl)
            · exact hgt.le
            · exact le_rfl
          rw [he]; simp
        rw [hp1, hp2, one_smul, neg_one_smul] at hL
        exact (neg_inj.mp (eq_neg_of_add_eq_zero_left hL)).symm
  let i0 : Fin (N + 1) := ⟨0, by omega⟩
  let f := polyLocToLaur N {i0} n (t (s i0))
  have hf_nn (α : Fin (N + 1) → ℤ) (hα : α ∈ f.coeff.support) :
      (∀ j : Fin (N + 1), 0 ≤ α j) ∧ ∑ j, α j = (n : ℤ) := by
    refine ⟨fun j => ?_, (polyLocToLaur_support N {i0} n (t (s i0)) (Finsupp.mem_support_iff.mp hα)).2⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin (N + 1), i ≠ j := by
      by_cases hj : j.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have hv : (1 : ℕ) = j.val := congrArg Fin.val h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have hv : (0 : ℕ) = j.val := congrArg Fin.val h; omega⟩
    have hαi : (polyLocToLaur N {i} n (t (s i))).coeff α ≠ 0 := by
      rw [heq_all i i0]; exact Finsupp.mem_support_iff.mp hα
    exact (polyLocToLaur_support N {i} n (t (s i)) hαi).1 j (by simp [hi.symm])
  let αToNat (α : Fin (N + 1) → ℤ) : Fin (N + 1) →₀ ℕ :=
    Finsupp.onFinset Finset.univ (fun j => (α j).toNat) (fun _ _ => Finset.mem_univ _)
  let F : PolyS N := ∑ α ∈ f.coeff.support, MvPolynomial.monomial (αToNat α) (f.coeff α)
  refine ⟨F, ?_, fun A => ?_⟩
  · change F ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ n
    apply Submodule.sum_mem; intro α hα
    apply MvPolynomial.isHomogeneous_monomial
    have hsum := (hf_nn α hα).2
    have hnn := (hf_nn α hα).1
    have : ∑ j : Fin (N + 1), ((α j).toNat : ℤ) = (n : ℤ) := by
      rw [← hsum]; apply Finset.sum_congr rfl; intro j _; exact Int.toNat_of_nonneg (hnn j)
    have : ∑ j : Fin (N + 1), αToNat α j = n := by
      simp only [αToNat, Finsupp.onFinset_apply]; exact_mod_cast this
    show (αToNat α).sum (fun _ c => c) = n; rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; exact this
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp A.2
    have hA : A = s i := Subtype.ext hi
    rw [hA, heq_all i i0]
    change f = toLaur N F
    simp only [F, map_sum, toLaur_monomial]
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
    rw [Finsupp.sum]
    apply Finset.sum_congr rfl; intro α hα
    congr 1; funext j
    simp only [expToInt, αToNat, Finsupp.onFinset_apply]
    exact (Int.toNat_of_nonneg ((hf_nn α hα).1 j)).symm
end PolyVanishing
section DownwardInduction
variable (N : ℕ)
private lemma gr_eq_of_sum {G : GrMod N} {s₁ s₂ : Finset ℤ} {f₁ f₂ : ℤ → G.M}
    (h1 : ∀ d ∈ s₁, f₁ d ∈ G.gr d) (h2 : ∀ d ∈ s₂, f₂ d ∈ G.gr d)
    (heq : ∑ d ∈ s₁, f₁ d = ∑ d ∈ s₂, f₂ d) (d : ℤ) :
    (if d ∈ s₁ then f₁ d else 0) = (if d ∈ s₂ then f₂ d else 0) := by
  classical
  let s := s₁ ∪ s₂
  let g (e : ℤ) : G.M := (if e ∈ s₁ then f₁ e else 0) - (if e ∈ s₂ then f₂ e else 0)
  have hg (e : ℤ) (_ : e ∈ s) : g e ∈ G.gr e := by
    apply (G.gr e).sub_mem
    · split_ifs with h; exact h1 e h; exact (G.gr e).zero_mem
    · split_ifs with h; exact h2 e h; exact (G.gr e).zero_mem
  have hsum : ∑ e ∈ s, g e = 0 := by
    simp only [g, Finset.sum_sub_distrib]
    have hs1 : ∑ e ∈ s, (if e ∈ s₁ then f₁ e else 0) = ∑ e ∈ s₁, f₁ e := by
      rw [← Finset.sum_filter]; congr 1; ext e; simp [s]
    have hs2 : ∑ e ∈ s, (if e ∈ s₂ then f₂ e else 0) = ∑ e ∈ s₂, f₂ e := by
      rw [← Finset.sum_filter]; congr 1; ext e; simp [s]
    rw [hs1, hs2, heq, sub_self]
  by_cases hd : d ∈ s
  · exact sub_eq_zero.mp (G.is_indep s g hg hsum d hd)
  · have h1d : d ∉ s₁ := fun h => hd (Finset.mem_union_left s₂ h)
    have h2d : d ∉ s₂ := fun h => hd (Finset.mem_union_right s₁ h)
    simp [h1d, h2d]
private noncomputable def grComp (G : GrMod N) (d : ℤ) (m : G.M) : G.M :=
  let h := G.is_sum m
  if d ∈ h.choose then h.choose_spec.choose d else 0
private lemma grComp_mem (G : GrMod N) (d : ℤ) (m : G.M) : grComp N G d m ∈ G.gr d := by
  dsimp only [grComp]
  split_ifs with h
  · exact (G.is_sum m).choose_spec.choose_spec.1 d h
  · exact (G.gr d).zero_mem
private lemma grComp_of_sum {G : GrMod N} {s : Finset ℤ} {f : ℤ → G.M}
    (hf : ∀ d ∈ s, f d ∈ G.gr d) (d : ℤ) :
    grComp N G d (∑ e ∈ s, f e) = if d ∈ s then f d else 0 :=
  gr_eq_of_sum N (G.is_sum _).choose_spec.choose_spec.1 hf
    (G.is_sum _).choose_spec.choose_spec.2.symm d
private lemma locMap_mk {N : ℕ} {M₁ M₂ : Type} [AddCommGroup M₁] [AddCommGroup M₂]
    [Module (PolyS N) M₁] [Module (PolyS N) M₂]
    (A : Finset (Fin (N + 1))) (f : M₁ →ₗ[PolyS N] M₂) (m : M₁)
    (s : Submonoid.powers (ProdX N A)) :
    LocalizedModule.map (Submonoid.powers (ProdX N A)) f (LocalizedModule.mk m s) =
      LocalizedModule.mk (f m) s := by
  have hmk : ∀ {M : Type} [AddCommGroup M] [Module (PolyS N) M] (x : M),
      LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) x s =
      IsLocalizedModule.mk' (LocalizedModule.mkLinearMap (Submonoid.powers (ProdX N A)) M) x s := by
    intro M _ _ x
    symm
    rw [IsLocalizedModule.mk'_eq_iff]
    change LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) x 1 =
      s • LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) x s
    rw [Submonoid.smul_def, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
    exact ⟨1, by simp [Submonoid.smul_def]⟩
  rw [hmk m, hmk (f m)]
  exact IsLocalizedModule.map_mk' (Submonoid.powers (ProdX N A))
    (LocalizedModule.mkLinearMap (Submonoid.powers (ProdX N A)) M₁)
    (LocalizedModule.mkLinearMap (Submonoid.powers (ProdX N A)) M₂) f m s
private lemma locMap_csmul {N : ℕ} {M₁ M₂ : Type} [AddCommGroup M₁] [AddCommGroup M₂]
    [Module (PolyS N) M₁] [Module (PolyS N) M₂]
    (A : Finset (Fin (N + 1))) (f : M₁ →ₗ[PolyS N] M₂) (c : ℂ)
    (x : LocalizedModule (Submonoid.powers (ProdX N A)) M₁) :
    LocalizedModule.map (Submonoid.powers (ProdX N A)) f ((MvPolynomial.C c : PolyS N) • x) =
      (MvPolynomial.C c : PolyS N) • LocalizedModule.map (Submonoid.powers (ProdX N A)) f x := by
  refine LocalizedModule.induction_on (fun m s => ?_) x
  rw [LocalizedModule.smul'_mk, locMap_mk, locMap_mk, LocalizedModule.smul'_mk, map_smul]
/-- Finite product `Fin r → PolyS N` shifted by `a : Fin r → ℤ`. -/
public noncomputable def GrMod.freeProd (r : ℕ) (a : Fin r → ℤ) : GrMod N where
  M := Fin r → PolyS N
  gr d := {
    carrier := {c | ∀ j : Fin r, c j ∈ (GrMod.poly N).gr (d - a j)}
    zero_mem' := fun j => ((GrMod.poly N).gr _).zero_mem
    add_mem' := fun hc₁ hc₂ j => ((GrMod.poly N).gr _).add_mem (hc₁ j) (hc₂ j)
    smul_mem' := fun t _ hc j => ((GrMod.poly N).gr _).smul_mem t (hc j) }
  smul_hom := fun {d e p m} hd hp hc j => by
    have h := (GrMod.poly N).smul_hom hd hp (hc j)
    have hdeg : d + (e - a j) = d + e - a j := by ring
    rw [hdeg] at h
    exact h
  is_sum := fun c => by
    classical
    choose sj fj hfj hcj using fun j : Fin r => (GrMod.poly N).is_sum (c j)
    let S : Finset ℤ := Finset.univ.biUnion fun j => (sj j).image (· + a j)
    refine ⟨S, fun d j => if d - a j ∈ sj j then fj j (d - a j) else 0, ?_, ?_⟩
    · intro d _ j
      show (if d - a j ∈ sj j then fj j (d - a j) else 0) ∈ (GrMod.poly N).gr (d - a j)
      split_ifs with h
      · exact hfj j (d - a j) h
      · exact ((GrMod.poly N).gr (d - a j)).zero_mem
    · funext j
      rw [Finset.sum_apply, hcj j]
      symm
      calc
        ∑ d ∈ S, (if d - a j ∈ sj j then fj j (d - a j) else 0)
            = ∑ d ∈ (sj j).image (· + a j), (if d - a j ∈ sj j then fj j (d - a j) else 0) := by
                symm; apply Finset.sum_subset
                · exact Finset.subset_biUnion_of_mem (fun j => (sj j).image (· + a j)) (Finset.mem_univ j)
                · intro d _ hd
                  rw [if_neg]; intro hm
                  exact hd (Finset.mem_image.mpr ⟨d - a j, hm, by omega⟩)
        _ = ∑ e ∈ sj j, fj j e := by
                rw [Finset.sum_image (fun x _ y _ h => by omega)]
                apply Finset.sum_congr rfl; intro e he; simp [he]
  is_indep := fun s f hf hsum d hd => by
    funext j
    have hj : ∑ e ∈ s, f e j = 0 := by
      have := congrFun hsum j; simpa [Finset.sum_apply] using this
    have hf' : ∀ e ∈ s.image (· - a j), f (e + a j) j ∈ (GrMod.poly N).gr e := by
      intro e he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
      have := hf x hx j
      simpa only [sub_add_cancel] using this
    have hsum' : ∑ e ∈ s.image (· - a j), (f (e + a j) j : (GrMod.poly N).M) = 0 := by
      rw [Finset.sum_image (fun x _ y _ h => by omega)]
      simpa only [sub_add_cancel] using hj
    have hres : f (d - a j + a j) j = 0 := (GrMod.poly N).is_indep (s.image (· - a j))
      (fun e => (f (e + a j) j : (GrMod.poly N).M)) hf' hsum' (d - a j)
      (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
    rwa [sub_add_cancel] at hres
  fg := ⟨r, a, fun j => Pi.single j (1 : PolyS N), fun j k => by
    dsimp only []
    by_cases hkj : k = j
    · subst hkj
      rw [Pi.single_eq_same, sub_self]
      change (1 : PolyS N) ∈ if 0 ≤ (0 : ℤ) then MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ 0 else ⊥
      rw [if_pos le_rfl]; exact MvPolynomial.isHomogeneous_one (Fin (N + 1)) ℂ
    · rw [Pi.single_eq_of_ne hkj]; exact ((GrMod.poly N).gr _).zero_mem, by
    rw [eq_top_iff]; intro c _
    have hc : c = ∑ j : Fin r, c j • Pi.single j (1 : PolyS N) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hc]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, rfl⟩)⟩
private noncomputable def freeProdProj (r : ℕ) (a : Fin r → ℤ) (n : ℤ)
    (j : Fin r) (A : Finset (Fin (N + 1))) :
    (GrMod.freeProd N r a).loc A n →ₗ[ℂ] (GrMod.poly N).loc A (n - a j) :=
  let g := LocalizedModule.map (Submonoid.powers (ProdX N A))
    (LinearMap.proj j : (Fin r → PolyS N) →ₗ[PolyS N] PolyS N)
  { toFun := fun z => ⟨g z.1, by
      have hz_ex : ∃ (m : Fin r → PolyS N) (k : ℕ),
          m ∈ (GrMod.freeProd N r a).gr (n + (k : ℤ) * (A.card : ℤ)) ∧
            z.1 = LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) m (powEl N A k) := z.2
      obtain ⟨m, k, hm, hz⟩ := hz_ex
      refine ⟨m j, k, ?_, ?_⟩
      · have hm' : m j ∈ (GrMod.poly N).gr (n + (k : ℤ) * (A.card : ℤ) - a j) := hm j
        have hdeg : n + (k : ℤ) * (A.card : ℤ) - a j = n - a j + (k : ℤ) * (A.card : ℤ) := by ring
        rw [hdeg] at hm'; exact hm'
      · rw [hz, locMap_mk]; rfl⟩
    map_add' := fun x y => Subtype.ext (g.map_add x.1 y.1)
    map_smul' := fun t x => Subtype.ext (locMap_csmul A _ t x.1) }
private lemma freeProdProj_locRes (r : ℕ) (a : Fin r → ℤ) (n : ℤ)
    (j : Fin r) {A A' : Finset (Fin (N + 1))} (hsub : A ⊆ A')
    (z : (GrMod.freeProd N r a).loc A n) :
    freeProdProj N r a n j A' ((GrMod.freeProd N r a).locRes hsub n z) =
      (GrMod.poly N).locRes hsub (n - a j) (freeProdProj N r a n j A z) := by
  apply Subtype.ext
  have hz_ex : ∃ (m : Fin r → PolyS N) (k : ℕ),
      m ∈ (GrMod.freeProd N r a).gr (n + (k : ℤ) * (A.card : ℤ)) ∧
        z.1 = LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) m (powEl N A k) := z.2
  obtain ⟨m, k, hm, hz⟩ := hz_ex
  have hz' : z = ⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) m (powEl N A k),
      ⟨m, k, hm, rfl⟩⟩ := Subtype.ext hz
  have hm_j : m j ∈ (GrMod.poly N).gr (n - a j + (k : ℤ) * (A.card : ℤ)) := by
    have hm' : m j ∈ (GrMod.poly N).gr (n + (k : ℤ) * (A.card : ℤ) - a j) := hm j
    have hdeg : n + (k : ℤ) * (A.card : ℤ) - a j = n - a j + (k : ℤ) * (A.card : ℤ) := by ring
    rw [hdeg] at hm'; exact hm'
  rw [hz']
  have h1 := (GrMod.freeProd N r a).locRes_mk hsub n m k hm
  have h2 := (GrMod.poly N).locRes_mk hsub (n - a j) (m j) k hm_j
  have hpa : freeProdProj N r a n j A ⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) m (powEl N A k),
      ⟨m, k, hm, rfl⟩⟩ =
      ⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) (m j) (powEl N A k),
        ⟨m j, k, hm_j, rfl⟩⟩ := Subtype.ext (locMap_mk _ _ _ _)
  rw [hpa]
  dsimp only [freeProdProj, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h1, h2]
  exact locMap_mk A' (LinearMap.proj j : (Fin r → PolyS N) →ₗ[PolyS N] PolyS N)
    ((ProdX N (A' \ A)) ^ k • m) (powEl N A' k)
/-- `H^{q'+1}(Č•(freeProd r a)_n) = 0` for `n ≥ max_j (a_j - N)`. -/
theorem cech_vanish_freeProd (r : ℕ) (a : Fin r → ℤ) {q' : ℕ}
    {n : ℤ} (hn : ∀ j : Fin r, a j - (N : ℤ) ≤ n)
    (c : Cech (GrMod.freeProd N r a) n (q' + 1))
    (hc : cechDiff (GrMod.freeProd N r a) n (q' + 1) c = 0) :
    ∃ b : Cech (GrMod.freeProd N r a) n q',
      cechDiff (GrMod.freeProd N r a) n q' b = c := by
  let F := GrMod.freeProd N r a
  let proj := freeProdProj N r a n
  have hproj_res (j : Fin r) {A A' : Finset (Fin (N + 1))} (hsub : A ⊆ A') (z : F.loc A n) :
      proj j A' (F.locRes hsub n z) = (GrMod.poly N).locRes hsub (n - a j) (proj j A z) :=
    freeProdProj_locRes N r a n j hsub z
  have hex (j : Fin r) :
      ∃ bj : Cech (GrMod.poly N) (n - a j) q',
        cechDiff (GrMod.poly N) (n - a j) q' bj = fun (A : Simp N (q' + 1)) => proj j A.1 (c A) := by
    apply cech_vanish_poly N (by have := hn j; omega)
    funext A
    have h := congrArg (proj j A.1) (congrFun hc A)
    rw [Pi.zero_apply, map_zero] at h
    rw [Pi.zero_apply, ← h, cechDiff, cechDiff, map_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [map_smul, hproj_res]
  choose bj hbj using hex
  let kj (A : Simp N q') (j : Fin r) : ℕ := (bj j A).2.choose_spec.choose
  let mj (A : Simp N q') (j : Fin r) : PolyS N := (bj j A).2.choose
  have hmj (A : Simp N q') (j : Fin r) :
      mj A j ∈ (GrMod.poly N).gr (n - a j + (kj A j : ℤ) * (A.1.card : ℤ)) :=
    (bj j A).2.choose_spec.choose_spec.1
  have hbj_eq (A : Simp N q') (j : Fin r) :
      (bj j A).1 = LocalizedModule.mk (S := Submonoid.powers (ProdX N A.1)) (mj A j) (powEl N A.1 (kj A j)) :=
    (bj j A).2.choose_spec.choose_spec.2
  let K (A : Simp N q') : ℕ := Finset.univ.sup (kj A)
  let mkB (A : Simp N q') : F.loc A.1 n :=
    let m (j : Fin r) : PolyS N := (ProdX N A.1) ^ (K A - kj A j) * mj A j
    have hm : m ∈ F.gr (n + (K A : ℤ) * (A.1.card : ℤ)) := fun j => by
      have hle : kj A j ≤ K A := Finset.le_sup (f := kj A) (Finset.mem_univ j)
      have h := (GrMod.poly N).smul_hom (Int.natCast_nonneg ((K A - kj A j) * A.1.card))
        (by rw [Int.toNat_natCast]; exact prodX_pow_isHomogeneous N A.1 (K A - kj A j)) (hmj A j)
      have hdeg : (((K A - kj A j) * A.1.card : ℕ) : ℤ) + (n - a j + (kj A j : ℤ) * (A.1.card : ℤ)) =
          n + (K A : ℤ) * (A.1.card : ℤ) - a j := by
        push_cast; rw [Nat.cast_sub hle]; ring
      rwa [hdeg] at h
    ⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A.1)) m (powEl N A.1 (K A)), ⟨m, K A, hm, rfl⟩⟩
  refine ⟨mkB, funext fun A => ?_⟩
  suffices h : ∀ j : Fin r, proj j A.1 (cechDiff F n q' mkB A) = proj j A.1 (c A) by
    apply Subtype.ext
    have h1_ex : ∃ (m₁ : Fin r → PolyS N) (k₁ : ℕ),
        m₁ ∈ F.gr (n + (k₁ : ℤ) * (A.1.card : ℤ)) ∧
          (cechDiff F n q' mkB A).1 = LocalizedModule.mk (S := Submonoid.powers (ProdX N A.1)) m₁ (powEl N A.1 k₁) :=
      (cechDiff F n q' mkB A).2
    have h2_ex : ∃ (m₂ : Fin r → PolyS N) (k₂ : ℕ),
        m₂ ∈ F.gr (n + (k₂ : ℤ) * (A.1.card : ℤ)) ∧
          (c A).1 = LocalizedModule.mk (S := Submonoid.powers (ProdX N A.1)) m₂ (powEl N A.1 k₂) :=
      (c A).2
    obtain ⟨m₁, k₁, _, hz₁⟩ := h1_ex
    obtain ⟨m₂, k₂, _, hz₂⟩ := h2_ex
    rw [hz₁, hz₂]
    refine (LocalizedModule.mk_eq (M := Fin r → PolyS N) (m := m₁) (m' := m₂)
      (s := powEl N A.1 k₁) (s' := powEl N A.1 k₂)).mpr ?_
    have hj (j : Fin r) : ∃ tj : Submonoid.powers (ProdX N A.1),
        tj.1 • ((powEl N A.1 k₂).1 • m₁ j) = tj.1 • ((powEl N A.1 k₁).1 • m₂ j) := by
      have hjj := congrArg Subtype.val (h j)
      dsimp only [proj, freeProdProj, LinearMap.coe_mk, AddHom.coe_mk] at hjj
      rw [hz₁, hz₂, locMap_mk, locMap_mk] at hjj
      exact LocalizedModule.mk_eq.mp hjj
    choose tj htj using hj
    classical
    choose lj hlj using fun j : Fin r => (tj j).2
    let L : ℕ := Finset.univ.sup lj
    refine ⟨powEl N A.1 L, ?_⟩
    funext j
    have hle : lj j ≤ L := Finset.le_sup (f := lj) (Finset.mem_univ j)
    have h1 := htj j
    rw [← hlj j] at h1
    have h2 := congrArg (fun x => (ProdX N A.1) ^ (L - lj j) • x) h1
    simpa only [Submonoid.smul_def, Pi.smul_apply, powEl, smul_smul, ← mul_assoc, ← pow_add,
      ← Nat.add_assoc, Nat.sub_add_cancel hle] using h2
  intro j
  simp only [cechDiff, map_sum, map_smul, hproj_res]
  rw [← congrFun (hbj j) A]
  apply Finset.sum_congr rfl; intro i _
  congr 2
  apply Subtype.ext
  let B : Simp N q' := ⟨A.1.erase i.1, card_erase_eq A.2 i.2⟩
  dsimp only [proj, mkB, freeProdProj, LinearMap.coe_mk, AddHom.coe_mk]
  refine (locMap_mk B.1 (LinearMap.proj j : (Fin r → PolyS N) →ₗ[PolyS N] PolyS N)
    (fun j => (ProdX N B.1) ^ (K B - kj B j) * mj B j) (powEl N B.1 (K B))).trans ?_
  rw [hbj_eq B j, LocalizedModule.mk_eq]
  have hle : kj B j ≤ K B := Finset.le_sup (f := kj B) (Finset.mem_univ j)
  refine ⟨1, ?_⟩
  simp only [Submonoid.smul_def, one_smul, smul_eq_mul, powEl, LinearMap.proj_apply]
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle, mul_comm]
set_option maxHeartbeats 800000 in
/-- Kernel `GrMod` of the canonical surjection `freeProd r a ↠ G`. -/
lemma GrMod.sesOfFg (G : GrMod N) :
    ∃ (r : ℕ) (a : Fin r → ℤ) (K : GrMod N) (ι : K.M →ₗ[PolyS N] Fin r → PolyS N)
      (π : (Fin r → PolyS N) →ₗ[PolyS N] G.M),
      Function.Injective ι ∧
      Function.Surjective π ∧
      (∀ x, π x = 0 ↔ ∃ y, ι y = x) ∧
      (∀ d y, y ∈ K.gr d ↔ ι y ∈ (GrMod.freeProd N r a).gr d) ∧
      (∀ d x, x ∈ (GrMod.freeProd N r a).gr d → π x ∈ G.gr d) ∧
      (∀ d m, m ∈ G.gr d → ∃ x ∈ (GrMod.freeProd N r a).gr d, π x = m) := by
  classical
  obtain ⟨r, a, v, hv, hspan⟩ := G.fg
  let F := GrMod.freeProd N r a
  let π : (Fin r → PolyS N) →ₗ[PolyS N] G.M :=
    { toFun := fun c => ∑ j, c j • v j
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun p c => by simp [mul_smul, Finset.smul_sum] }
  let Ksub : Submodule (PolyS N) (Fin r → PolyS N) := LinearMap.ker π
  have hπ_hom : ∀ (d : ℤ) (c : Fin r → PolyS N), c ∈ F.gr d → π c ∈ G.gr d := fun d c hc => by
    change ∑ j : Fin r, c j • v j ∈ G.gr d
    apply (G.gr d).sum_mem; intro j _
    have hcj := hc j
    change c j ∈ if 0 ≤ d - a j then MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ (d - a j).toNat else ⊥ at hcj
    split_ifs at hcj with hpos
    · have := G.smul_hom hpos hcj (hv j)
      convert this using 2; omega
    · simp only [Submodule.mem_bot] at hcj; simp [hcj]
  have hπ_surj_gr : ∀ d m, m ∈ G.gr d → ∃ c : Fin r → PolyS N, c ∈ F.gr d ∧ π c = m := by
    intro d m hm
    have hmem : m ∈ Submodule.span (PolyS N) (Set.range v) := by rw [hspan]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hsum_ex : ∃ (s : Finset ℤ) (f : ℤ → Fin r → PolyS N),
        (∀ e ∈ s, f e ∈ F.gr e) ∧ c = ∑ e ∈ s, f e := F.is_sum c
    obtain ⟨s, f, hf, hsum⟩ := hsum_ex
    refine ⟨grComp N F d c, grComp_mem N F d c, ?_⟩
    have hπs : ∑ e ∈ s, π (f e) = ∑ e ∈ ({d} : Finset ℤ), (if e = d then m else 0) := by
      rw [← map_sum, ← hsum]; simpa [π] using hc
    have hcm : (grComp N F d c : Fin r → PolyS N) = if d ∈ s then f d else 0 := by
      rw [hsum]; exact grComp_of_sum N (G := F) (f := f) hf d
    rw [hcm]
    have heq := gr_eq_of_sum N
      (f₁ := fun e => π (f e)) (f₂ := fun e => if e = d then m else 0)
      (fun e he => hπ_hom e (f e) (hf e he))
      (fun e he => by rw [Finset.mem_singleton.mp he]; simpa using hm)
      hπs d
    simpa [apply_ite π] using heq
  have hcomp_ker : ∀ (c : Fin r → PolyS N) (d : ℤ), c ∈ Ksub → (grComp N F d c : Fin r → PolyS N) ∈ Ksub := by
    intro c d hc
    have hsum_ex : ∃ (s : Finset ℤ) (f : ℤ → Fin r → PolyS N),
        (∀ e ∈ s, f e ∈ F.gr e) ∧ c = ∑ e ∈ s, f e := F.is_sum c
    obtain ⟨s, f, hf, hsum⟩ := hsum_ex
    have hπ0 : ∑ e ∈ s, π (f e) = 0 := by
      have h0 : π c = 0 := hc
      rw [hsum, map_sum] at h0; exact h0
    have hc' : grComp N F d (∑ e ∈ s, f e) = if d ∈ s then f d else 0 :=
      grComp_of_sum N (G := F) (f := f) hf d
    have hsum' : c = (∑ e ∈ s, f e : F.M) := hsum
    rw [hsum']
    change (grComp N F d (∑ e ∈ s, f e) : Fin r → PolyS N) ∈ Ksub
    rw [hc']
    split_ifs with hd
    · exact G.is_indep s (fun e => π (f e)) (fun e he => hπ_hom e (f e) (hf e he)) hπ0 d hd
    · exact Ksub.zero_mem
  have hnoeth : IsNoetherian (PolyS N) (Fin r → PolyS N) := inferInstance
  obtain ⟨S, hS⟩ := hnoeth.noetherian Ksub
  let gens : Finset (ℤ × Ksub) := S.biUnion fun c =>
    (F.is_sum c).choose.image fun d =>
      (d, if h : c ∈ Ksub then ⟨grComp N F d c, hcomp_ker c d h⟩ else 0)
  let e : Fin gens.card ≃ gens := gens.equivFin.symm
  let K : GrMod N := {
    M := Ksub
    gr := fun d => {
      carrier := {y | y.1 ∈ F.gr d}
      zero_mem' := (F.gr d).zero_mem
      add_mem' := fun h₁ h₂ => (F.gr d).add_mem h₁ h₂
      smul_mem' := fun t _ h => (F.gr d).smul_mem t h }
    smul_hom := fun hd hp hm => F.smul_hom hd hp hm
    is_sum := fun y => by
      have hsum_ex : ∃ (s : Finset ℤ) (f : ℤ → Fin r → PolyS N),
          (∀ e ∈ s, f e ∈ F.gr e) ∧ y.1 = ∑ e ∈ s, f e := F.is_sum y.1
      obtain ⟨s, f, hf, hsum⟩ := hsum_ex
      have hfm (d : ℤ) (hd : d ∈ s) : f d ∈ Ksub := by
        have hk := hcomp_ker y.1 d y.2
        have heq : (grComp N F d y.1 : Fin r → PolyS N) = f d := by
          have hc' : grComp N F d (∑ e ∈ s, f e) = if d ∈ s then f d else 0 :=
            grComp_of_sum N (G := F) (f := f) hf d
          have hsum' : y.1 = (∑ e ∈ s, f e : F.M) := hsum
          rw [hsum', hc', if_pos hd]
        exact heq ▸ hk
      refine ⟨s, fun d => if h : d ∈ s then ⟨f d, hfm d h⟩ else 0, ?_, ?_⟩
      · intro d _
        dsimp only []
        by_cases h : d ∈ s
        · rw [dif_pos h]; exact hf d h
        · rw [dif_neg h]; exact (F.gr d).zero_mem
      · apply Subtype.ext
        rw [hsum, Submodule.coe_sum]
        apply Finset.sum_congr rfl; intro d hd; simp [hd]
    is_indep := fun s f hf hsum d hd => Subtype.ext <|
      F.is_indep s (fun e => ((f e).1 : F.M)) hf
        (by have hh := congrArg Subtype.val hsum; rw [Submodule.coe_sum, Submodule.coe_zero] at hh; exact hh) d hd
    fg := ⟨gens.card, fun j => (e j).1.1, fun j => (e j).1.2,
      fun j => by
        dsimp only []
        obtain ⟨c, _, hc'⟩ := Finset.mem_biUnion.mp (e j).2
        obtain ⟨d, _, hd'⟩ := Finset.mem_image.mp hc'
        have hd_eq : (e j).1.1 = d := (congrArg Prod.fst hd').symm
        have hy_eq : (e j).1.2 = if h : c ∈ Ksub then ⟨grComp N F d c, hcomp_ker c d h⟩ else 0 :=
          (congrArg Prod.snd hd').symm
        change ((e j).1.2 : Ksub).1 ∈ F.gr (e j).1.1
        rw [hd_eq, hy_eq]
        split_ifs with h
        · exact grComp_mem N F d c
        · exact (F.gr d).zero_mem,
      by
        rw [eq_top_iff]; intro y _
        have hy : y.1 ∈ Submodule.span (PolyS N) (S : Set (Fin r → PolyS N)) := by rw [hS]; exact y.2
        have hlift : ∀ (c : Fin r → PolyS N), c ∈ Submodule.span (PolyS N) (S : Set (Fin r → PolyS N)) →
            ∀ hcK : c ∈ Ksub, (⟨c, hcK⟩ : Ksub) ∈ Submodule.span (PolyS N) (Set.range fun j : Fin gens.card => (e j).1.2) := by
          intro c hc
          induction hc using Submodule.span_induction with
          | mem c hc =>
            intro hcK
            have hce : (⟨c, hcK⟩ : Ksub) =
                ∑ d ∈ (F.is_sum c).choose, ⟨grComp N F d c, hcomp_ker c d hcK⟩ := by
              apply Subtype.ext
              rw [Submodule.coe_sum]
              have hf : ∀ d ∈ (F.is_sum c).choose, (F.is_sum c).choose_spec.choose d ∈ F.gr d :=
                (F.is_sum c).choose_spec.choose_spec.1
              have hsum : (c : F.M) = ∑ d ∈ (F.is_sum c).choose, (F.is_sum c).choose_spec.choose d :=
                (F.is_sum c).choose_spec.choose_spec.2
              have heq (d : ℤ) (hd : d ∈ (F.is_sum c).choose) :
                  grComp N F d c = (F.is_sum c).choose_spec.choose d := by
                have h1 := congrArg (grComp N F d) hsum
                rw [grComp_of_sum N (G := F) hf d, if_pos hd] at h1
                exact h1
              exact hsum.trans (Finset.sum_congr rfl fun d hd => (heq d hd).symm)
            rw [hce]
            apply Submodule.sum_mem; intro d hd
            have hmem_g : (d, (⟨grComp N F d c, hcomp_ker c d hcK⟩ : Ksub)) ∈ gens :=
              Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr ⟨d, hd, by simp [hcK]⟩⟩
            exact Submodule.subset_span ⟨e.symm ⟨_, hmem_g⟩, by simp⟩
          | zero => intro _; exact Submodule.zero_mem _
          | add x y hx hy ihx ihy =>
            intro hxy
            have hxK : x ∈ Ksub := hS ▸ hx
            have hyK : y ∈ Ksub := hS ▸ hy
            exact (show (⟨x + y, hxy⟩ : Ksub) = ⟨x, hxK⟩ + ⟨y, hyK⟩ from rfl) ▸
              Submodule.add_mem _ (ihx hxK) (ihy hyK)
          | smul t x hx ihx =>
            intro htx
            have hxK : x ∈ Ksub := hS ▸ hx
            exact (show (⟨t • x, htx⟩ : Ksub) = t • ⟨x, hxK⟩ from rfl) ▸
              Submodule.smul_mem _ t (ihx hxK)
        exact hlift y.1 hy y.2⟩ }
  refine ⟨r, a, K, Ksub.subtype, π, Subtype.val_injective, ?_,
    fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩,
    fun _ _ => Iff.rfl, hπ_hom, hπ_surj_gr⟩
  intro m
  obtain ⟨s, f, hf, hsum⟩ := G.is_sum m
  choose c hc hcm using fun d hd => hπ_surj_gr d (f d) (hf d hd)
  refine ⟨∑ d ∈ s.attach, c d.1 d.2, ?_⟩
  rw [map_sum, hsum, ← Finset.sum_attach s f]
  apply Finset.sum_congr rfl; intro d _; exact (hcm d.1 d.2)
/-- `H^{q'+1}(Č•(G)_n) = 0` for all `q' : ℕ` and all sufficiently large `n : ℤ`. -/
theorem cech_vanish_general :
    ∀ (k : ℕ) (G : GrMod N) (q' : ℕ), N - q' ≤ k →
      ∃ n₀ : ℤ, ∀ n ≥ n₀, ∀ c : Cech G n (q' + 1),
        cechDiff G n (q' + 1) c = 0 → ∃ b : Cech G n q', cechDiff G n q' b = c := by
  intro k
  induction k with
  | zero =>
    intro G q' hk
    by_cases hgt : N < q' + 1
    · refine ⟨0, fun n _ c _ => ?_⟩
      have hempty : IsEmpty (Simp N (q' + 1)) := ⟨fun A => by
        have := Finset.card_le_univ A.1; rw [A.2, Fintype.card_fin] at this; omega⟩
      exact ⟨0, funext fun A => hempty.elim A⟩
    · have hqN : q' = N := by omega
      subst q'
      obtain ⟨r, a, K, ι, π, _, _, _, _, hπ_gr, hπ_surj⟩ := G.sesOfFg N
      let F := GrMod.freeProd N r a
      let nF : ℤ := ((Finset.univ.sup fun j : Fin r => (a j).toNat) : ℕ)
      refine ⟨nF, fun n hn c hc => ?_⟩
      let πLoc (A : Finset (Fin (N + 1))) : F.loc A n →ₗ[ℂ] G.loc A n :=
        let g := LocalizedModule.map (Submonoid.powers (ProdX N A)) π
        { toFun := fun z => ⟨g z.1, by
            have hz_ex : ∃ (x : Fin r → PolyS N) (m : ℕ),
                x ∈ F.gr (n + (m : ℤ) * (A.card : ℤ)) ∧
                  z.1 = LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) x (powEl N A m) := z.2
            obtain ⟨x, m, hx, hz⟩ := hz_ex
            exact ⟨π x, m, hπ_gr _ x hx, by rw [hz]; exact locMap_mk A π x (powEl N A m)⟩⟩
          map_add' := fun x y => Subtype.ext (g.map_add x.1 y.1)
          map_smul' := fun t x => Subtype.ext (locMap_csmul A π t x.1) }
      have hπ_lsurj (A : Finset (Fin (N + 1))) : Function.Surjective (πLoc A) := by
        intro z
        obtain ⟨m, m_k, hm, hz⟩ := z.2
        obtain ⟨x, hx, hxm⟩ := hπ_surj _ m hm
        exact ⟨⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) x (powEl N A m_k), ⟨x, m_k, hx, rfl⟩⟩,
          Subtype.ext (by rw [hz]; exact (locMap_mk A π x (powEl N A m_k)).trans (by rw [hxm]))⟩
      have hπ_res {A A' : Finset (Fin (N + 1))} (hsub : A ⊆ A') (x : F.loc A n) :
          πLoc A' (F.locRes hsub n x) = G.locRes hsub n (πLoc A x) := by
        apply Subtype.ext
        have hx_ex : ∃ (v : Fin r → PolyS N) (vk : ℕ),
            v ∈ F.gr (n + (vk : ℤ) * (A.card : ℤ)) ∧
              x.1 = LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) v (powEl N A vk) := x.2
        obtain ⟨v, vk, hv, hx⟩ := hx_ex
        have hx' : x = ⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) v (powEl N A vk), ⟨v, vk, hv, rfl⟩⟩ := Subtype.ext hx
        rw [hx']
        have h1 := F.locRes_mk hsub n v vk hv
        have h2 := G.locRes_mk hsub n (π v) vk (hπ_gr _ v hv)
        have hpa : πLoc A ⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) v (powEl N A vk), ⟨v, vk, hv, rfl⟩⟩ =
            ⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) (π v) (powEl N A vk), ⟨π v, vk, hπ_gr _ v hv, rfl⟩⟩ :=
          Subtype.ext (locMap_mk _ _ _ _)
        rw [hpa]
        dsimp only [πLoc, LinearMap.coe_mk, AddHom.coe_mk]
        rw [h1, h2]; exact (locMap_mk A' π _ (powEl N A' vk)).trans (congrArg (fun w => LocalizedModule.mk w (powEl N A' vk)) (π.map_smul _ _))
      choose f hf using fun A : Simp N (N + 1) => hπ_lsurj A.1 (c A)
      have hempty : IsEmpty (Simp N (N + 2)) := ⟨fun A => by
        have := Finset.card_le_univ A.1; rw [A.2, Fintype.card_fin] at this; omega⟩
      obtain ⟨bF, hbF⟩ := cech_vanish_freeProd N r a
        (fun j => by
          have hle : (a j).toNat ≤ Finset.univ.sup (fun j : Fin r => (a j).toNat) :=
            Finset.le_sup (f := fun j : Fin r => (a j).toNat) (Finset.mem_univ j)
          omega)
        f (funext fun A => hempty.elim A)
      refine ⟨fun A => πLoc A.1 (bF A), funext fun A => ?_⟩
      have h1 : cechDiff G n N (fun A => πLoc A.1 (bF A)) A = πLoc A.1 (cechDiff F n N bF A) := by
        rw [cechDiff, cechDiff, map_sum]
        apply Finset.sum_congr rfl; intro j _; rw [map_smul, hπ_res]
      rw [h1, congrFun hbF A, hf A]
  | succ k ih =>
    intro G q' hk
    by_cases hgt : N < q' + 1
    · refine ⟨0, fun n _ c _ => ?_⟩
      have hempty : IsEmpty (Simp N (q' + 1)) := ⟨fun A => by
        have := Finset.card_le_univ A.1; rw [A.2, Fintype.card_fin] at this; omega⟩
      exact ⟨0, funext fun A => hempty.elim A⟩
    obtain ⟨r, a, K, ι, π, hι, _, hexact, hι_gr, hπ_gr, hπ_surj⟩ := G.sesOfFg N
    obtain ⟨nK, hnK⟩ := ih K (q' + 1) (by omega)
    let F := GrMod.freeProd N r a
    let nF : ℤ := ((Finset.univ.sup fun j : Fin r => (a j).toNat) : ℕ)
    refine ⟨max nK nF, fun n hn c hc => ?_⟩
    let ιLoc (A : Finset (Fin (N + 1))) : K.loc A n →ₗ[ℂ] F.loc A n :=
      let g := LocalizedModule.map (Submonoid.powers (ProdX N A)) ι
      { toFun := fun z => ⟨g z.1, by
          obtain ⟨y, m, hy, hz⟩ := z.2
          exact ⟨ι y, m, (hι_gr _ y).mp hy, by rw [hz]; exact locMap_mk A ι y (powEl N A m)⟩⟩
        map_add' := fun x y => Subtype.ext (g.map_add x.1 y.1)
        map_smul' := fun t x => Subtype.ext (locMap_csmul A ι t x.1) }
    let πLoc (A : Finset (Fin (N + 1))) : F.loc A n →ₗ[ℂ] G.loc A n :=
      let g := LocalizedModule.map (Submonoid.powers (ProdX N A)) π
      { toFun := fun z => ⟨g z.1, by
          have hz_ex : ∃ (x : Fin r → PolyS N) (m : ℕ),
              x ∈ F.gr (n + (m : ℤ) * (A.card : ℤ)) ∧
                z.1 = LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) x (powEl N A m) := z.2
          obtain ⟨x, m, hx, hz⟩ := hz_ex
          exact ⟨π x, m, hπ_gr _ x hx, by rw [hz]; exact locMap_mk A π x (powEl N A m)⟩⟩
        map_add' := fun x y => Subtype.ext (g.map_add x.1 y.1)
        map_smul' := fun t x => Subtype.ext (locMap_csmul A π t x.1) }
    have hι_inj (A : Finset (Fin (N + 1))) : Function.Injective (ιLoc A) := fun x y h =>
      Subtype.ext (LocalizedModule.map_injective _ ι hι (congrArg Subtype.val h))
    have hπ_lsurj (A : Finset (Fin (N + 1))) : Function.Surjective (πLoc A) := by
      intro z
      obtain ⟨m, m_k, hm, hz⟩ := z.2
      obtain ⟨x, hx, hxm⟩ := hπ_surj _ m hm
      exact ⟨⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) x (powEl N A m_k), ⟨x, m_k, hx, rfl⟩⟩,
        Subtype.ext (by rw [hz]; exact (locMap_mk A π x (powEl N A m_k)).trans (by rw [hxm]))⟩
    have h_ex (A : Finset (Fin (N + 1))) (x : F.loc A n) :
        πLoc A x = 0 ↔ ∃ y : K.loc A n, ιLoc A y = x := by
      constructor
      · intro h0
        have hx_ex : ∃ (u : Fin r → PolyS N) (u_k : ℕ),
            u ∈ F.gr (n + (u_k : ℤ) * (A.card : ℤ)) ∧
              x.1 = LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) u (powEl N A u_k) := x.2
        obtain ⟨u, u_k, hu, hx⟩ := hx_ex
        have h0' : LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) (π u) (powEl N A u_k) = 0 := by
          have := congrArg Subtype.val h0
          dsimp only [πLoc, LinearMap.coe_mk, AddHom.coe_mk] at this
          rw [hx, locMap_mk] at this; exact this
        rw [← LocalizedModule.zero_mk (S := Submonoid.powers (ProdX N A)) (powEl N A u_k), LocalizedModule.mk_eq] at h0'
        obtain ⟨⟨s, l, rfl⟩, hs⟩ := h0'
        have hker : π (((ProdX N A) ^ (u_k + l) : PolyS N) • u) = 0 := by
          have hsm : π (((ProdX N A) ^ (u_k + l) : PolyS N) • u) =
              ((ProdX N A) ^ (u_k + l) : PolyS N) • π u := π.map_smul _ _
          rw [hsm, add_comm u_k l, pow_add, mul_smul]
          simpa only [Submonoid.smul_def, smul_zero, powEl] using hs
        obtain ⟨y, hy⟩ := (hexact _).mp hker
        have hy_gr : y ∈ K.gr (n + ((u_k + (u_k + l) : ℕ) : ℤ) * (A.card : ℤ)) := by
          rw [hι_gr, hy]
          have h := F.smul_hom (Int.natCast_nonneg ((u_k + l) * A.card))
            (by rw [Int.toNat_natCast]; exact prodX_pow_isHomogeneous N A (u_k + l)) hu
          have hdeg : (((u_k + l) * A.card : ℕ) : ℤ) + (n + (u_k : ℤ) * (A.card : ℤ)) =
              n + ((u_k + (u_k + l) : ℕ) : ℤ) * (A.card : ℤ) := by push_cast; ring
          rw [hdeg] at h; exact h
        refine ⟨⟨LocalizedModule.mk y (powEl N A (u_k + (u_k + l))), ⟨y, u_k + (u_k + l), hy_gr, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        dsimp only [ιLoc, LinearMap.coe_mk, AddHom.coe_mk]
        rw [locMap_mk, hx, hy]
        show LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) (((ProdX N A) ^ (u_k + l)) • u) (powEl N A (u_k + (u_k + l))) =
          LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) u (powEl N A u_k)
        rw [LocalizedModule.mk_eq]
        exact ⟨1, by simp [Submonoid.smul_def, powEl, pow_add, smul_smul]⟩
      · rintro ⟨y, rfl⟩
        apply Subtype.ext
        obtain ⟨v, _, _, hy⟩ := y.2
        dsimp only [πLoc, ιLoc, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hy, locMap_mk, locMap_mk, (hexact _).mpr ⟨v, rfl⟩]
        exact LocalizedModule.zero_mk _
    have hι_res {A A' : Finset (Fin (N + 1))} (hsub : A ⊆ A') (y : K.loc A n) :
        ιLoc A' (K.locRes hsub n y) = F.locRes hsub n (ιLoc A y) := by
      apply Subtype.ext
      obtain ⟨v, vk, hv, hy⟩ := y.2
      have hy' : y = ⟨LocalizedModule.mk v (powEl N A vk), ⟨v, vk, hv, rfl⟩⟩ := Subtype.ext hy
      rw [hy']
      have h1 := K.locRes_mk hsub n v vk hv
      have h2 := F.locRes_mk hsub n (ι v) vk ((hι_gr _ v).mp hv)
      have hia : ιLoc A ⟨LocalizedModule.mk v (powEl N A vk), ⟨v, vk, hv, rfl⟩⟩ =
          ⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) (ι v) (powEl N A vk),
            ⟨ι v, vk, (hι_gr _ v).mp hv, rfl⟩⟩ := Subtype.ext (locMap_mk _ _ _ _)
      rw [hia]
      dsimp only [ιLoc, LinearMap.coe_mk, AddHom.coe_mk]
      rw [h1, h2]; exact (locMap_mk A' ι _ (powEl N A' vk)).trans (congrArg (fun w => LocalizedModule.mk w (powEl N A' vk)) (ι.map_smul _ _))
    have hπ_res {A A' : Finset (Fin (N + 1))} (hsub : A ⊆ A') (x : F.loc A n) :
        πLoc A' (F.locRes hsub n x) = G.locRes hsub n (πLoc A x) := by
      apply Subtype.ext
      have hx_ex : ∃ (v : Fin r → PolyS N) (vk : ℕ),
          v ∈ F.gr (n + (vk : ℤ) * (A.card : ℤ)) ∧
            x.1 = LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) v (powEl N A vk) := x.2
      obtain ⟨v, vk, hv, hx⟩ := hx_ex
      have hx' : x = ⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) v (powEl N A vk), ⟨v, vk, hv, rfl⟩⟩ := Subtype.ext hx
      rw [hx']
      have h1 := F.locRes_mk hsub n v vk hv
      have h2 := G.locRes_mk hsub n (π v) vk (hπ_gr _ v hv)
      have hpa : πLoc A ⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) v (powEl N A vk), ⟨v, vk, hv, rfl⟩⟩ =
          ⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) (π v) (powEl N A vk), ⟨π v, vk, hπ_gr _ v hv, rfl⟩⟩ :=
        Subtype.ext (locMap_mk _ _ _ _)
      rw [hpa]
      dsimp only [πLoc, LinearMap.coe_mk, AddHom.coe_mk]
      rw [h1, h2]; exact (locMap_mk A' π _ (powEl N A' vk)).trans (congrArg (fun w => LocalizedModule.mk w (powEl N A' vk)) (π.map_smul _ _))
    choose f hf using fun A : Simp N (q' + 1) => hπ_lsurj A.1 (c A)
    have hdf_ker (A : Simp N (q' + 2)) : πLoc A.1 (cechDiff F n (q' + 1) f A) = 0 := by
      have : πLoc A.1 (cechDiff F n (q' + 1) f A) = cechDiff G n (q' + 1) c A := by
        rw [cechDiff, cechDiff, map_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [map_smul, hπ_res]; exact congrArg (fun z => sgn A.1 j.1 • G.locRes (Finset.erase_subset j.1 A.1) n z) (hf ⟨A.1.erase j.1, card_erase_eq A.2 j.2⟩)
      rw [this, congrFun hc A, Pi.zero_apply]
    choose k1 hk1 using fun A : Simp N (q' + 2) => (h_ex A.1 _).mp (hdf_ker A)
    have hdk1 : cechDiff K n (q' + 2) k1 = 0 := by
      funext A; apply hι_inj A.1
      rw [Pi.zero_apply, map_zero]
      have : ιLoc A.1 (cechDiff K n (q' + 2) k1 A) = cechDiff F n (q' + 2) (cechDiff F n (q' + 1) f) A := by
        rw [cechDiff, cechDiff, map_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [map_smul, hι_res]; exact congrArg (fun z => sgn A.1 j.1 • F.locRes (Finset.erase_subset j.1 A.1) n z) (hk1 ⟨A.1.erase j.1, card_erase_eq A.2 j.2⟩)
      rw [this]; exact congrFun (cechDiff_sq_zero F n (q' + 1) f) A
    obtain ⟨k0, hk0⟩ := hnK n (le_trans (le_max_left _ _) hn) k1 hdk1
    let f' : Cech F n (q' + 1) := fun A => f A - ιLoc A.1 (k0 A)
    have hdf' : cechDiff F n (q' + 1) f' = 0 := by
      funext A
      simp only [cechDiff, f', map_sub, smul_sub, Finset.sum_sub_distrib, ← hι_res]
      have hsum_k : ∑ j ∈ A.1.attach, sgn A.1 j.1 • ιLoc A.1 (K.locRes (Finset.erase_subset j.1 A.1) n
          (k0 ⟨A.1.erase j.1, card_erase_eq A.2 j.2⟩)) = ιLoc A.1 (cechDiff K n (q' + 1) k0 A) := by
        simp only [cechDiff, map_sum, map_smul]
      rw [hsum_k, congrFun hk0 A, hk1 A]
      exact sub_self _
    obtain ⟨bF, hbF⟩ := cech_vanish_freeProd N r a
      (fun j => by
        have hle : (a j).toNat ≤ Finset.univ.sup (fun j : Fin r => (a j).toNat) :=
          Finset.le_sup (f := fun j : Fin r => (a j).toNat) (Finset.mem_univ j)
        have hmax : nF ≤ n := le_trans (le_max_right _ _) hn
        omega) f' hdf'
    refine ⟨fun A => πLoc A.1 (bF A), funext fun A => ?_⟩
    have h1 : cechDiff G n q' (fun A => πLoc A.1 (bF A)) A = πLoc A.1 (cechDiff F n q' bF A) := by
      rw [cechDiff, cechDiff, map_sum]
      apply Finset.sum_congr rfl; intro j _; rw [map_smul, hπ_res]
    rw [h1, congrFun hbF A]
    change πLoc A.1 (f A - ιLoc A.1 (k0 A)) = c A
    rw [map_sub, hf A, (h_ex A.1 _).mpr ⟨k0 A, rfl⟩, sub_zero]
end DownwardInduction
section HomogeneousIdealCor
noncomputable local instance {n : ℕ} : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) := MvPolynomial.gradedAlgebra
variable (N : ℕ)
/-- Any homogeneous ideal `I ⊆ PolyS N` as a `GrMod N`. -/
public noncomputable def GrMod.ofIdeal (I : Ideal (PolyS N))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)) : GrMod N where
  M := I
  gr d := {
    carrier := {y | y.1 ∈ (GrMod.poly N).gr d}
    zero_mem' := ((GrMod.poly N).gr d).zero_mem
    add_mem' := fun h₁ h₂ => ((GrMod.poly N).gr d).add_mem h₁ h₂
    smul_mem' := fun t _ h => ((GrMod.poly N).gr d).smul_mem t h }
  smul_hom := fun hd hp hm => (GrMod.poly N).smul_hom hd hp hm
  is_sum := fun y => by
    have hsum_ex : ∃ (s : Finset ℤ) (f : ℤ → PolyS N),
        (∀ e ∈ s, f e ∈ (GrMod.poly N).gr e) ∧ y.1 = ∑ e ∈ s, f e := (GrMod.poly N).is_sum y.1
    obtain ⟨s, f, hf, hsum⟩ := hsum_ex
    have hfm (d : ℤ) (hd : d ∈ s) : f d ∈ I := by
      have hd_eq : f d = if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat y.1 else 0 := by
        rw [hsum]
        split_ifs with hd0
        · rw [map_sum, Finset.sum_eq_single d]
          · have hfd := hf d hd
            change f d ∈ if 0 ≤ d then MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d.toNat else ⊥ at hfd
            rw [if_pos hd0] at hfd
            simpa using (MvPolynomial.homogeneousComponent_of_mem (m := d.toNat) hfd).symm
          · intro e he hne
            have hfe := hf e he
            change f e ∈ if 0 ≤ e then MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ e.toNat else ⊥ at hfe
            split_ifs at hfe with he0
            · simpa [show d.toNat ≠ e.toNat by omega] using (MvPolynomial.homogeneousComponent_of_mem (m := d.toNat) hfe)
            · simp only [Submodule.mem_bot] at hfe; simp [hfe]
          · intro h; exact absurd hd h
        · have hfd := hf d hd
          change f d ∈ if 0 ≤ d then MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d.toNat else ⊥ at hfd
          rw [if_neg hd0] at hfd
          exact hfd
      rw [hd_eq]; split_ifs with hd0
      · exact (MvPolynomial.mem_iff_homogeneousComponent_mem hI y.1).mp y.2 d.toNat
      · exact I.zero_mem
    refine ⟨s, fun d => if h : d ∈ s then ⟨f d, hfm d h⟩ else 0,
      fun d _ => by
        dsimp only []
        by_cases h : d ∈ s
        · rw [dif_pos h]; exact hf d h
        · rw [dif_neg h]; exact ((GrMod.poly N).gr d).zero_mem,
      Subtype.ext (by rw [hsum, Submodule.coe_sum]; apply Finset.sum_congr rfl; intro d hd; simp [hd])⟩
  is_indep := fun s f hf hsum d hd => Subtype.ext <|
    (GrMod.poly N).is_indep s (fun e => ((f e).1 : (GrMod.poly N).M)) hf
      (by have hh := congrArg Subtype.val hsum; rw [Submodule.coe_sum, Submodule.coe_zero] at hh; exact hh) d hd
  fg := by
    classical
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian I
    let gens : Finset (ℕ × I) := S.biUnion fun p =>
      (Finset.range (p.totalDegree + 1)).image fun k =>
        (k, if h : p ∈ I then ⟨MvPolynomial.homogeneousComponent k p, (MvPolynomial.mem_iff_homogeneousComponent_mem hI p).mp h k⟩ else 0)
    let e : Fin gens.card ≃ gens := gens.equivFin.symm
    refine ⟨gens.card, fun j => ((e j).1.1 : ℤ), fun j => (e j).1.2,
      fun j => by
        dsimp only []
        obtain ⟨p, _, hp'⟩ := Finset.mem_biUnion.mp (e j).2
        obtain ⟨k, _, hk'⟩ := Finset.mem_image.mp hp'
        have h1 : (e j).1.1 = k := (congrArg Prod.fst hk').symm
        have h2 : (e j).1.2 = if h : p ∈ I then ⟨MvPolynomial.homogeneousComponent k p, (MvPolynomial.mem_iff_homogeneousComponent_mem hI p).mp h k⟩ else 0 := (congrArg Prod.snd hk').symm
        change ((e j).1.2 : I).1 ∈ (GrMod.poly N).gr ((e j).1.1 : ℤ)
        rw [h1, h2]
        split_ifs with h
        · change MvPolynomial.homogeneousComponent k p ∈
            if 0 ≤ (k : ℤ) then MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ (k : ℤ).toNat else ⊥
          rw [if_pos (Int.natCast_nonneg k), Int.toNat_natCast]
          exact MvPolynomial.homogeneousComponent_isHomogeneous k p
        · exact ((GrMod.poly N).gr (k : ℤ)).zero_mem,
      by
        rw [eq_top_iff]; intro y _
        have hy : y.1 ∈ Submodule.span (PolyS N) (S : Set (PolyS N)) := by rw [hS]; exact y.2
        have hlift : ∀ (p : PolyS N), p ∈ Submodule.span (PolyS N) (S : Set (PolyS N)) →
            ∀ hpI : p ∈ I, (⟨p, hpI⟩ : I) ∈ Submodule.span (PolyS N) (Set.range fun j : Fin gens.card => (e j).1.2) := by
          intro p hp
          induction hp using Submodule.span_induction with
          | mem p hp =>
            intro hpI
            have hpe : (⟨p, hpI⟩ : I) =
                ∑ k ∈ Finset.range (p.totalDegree + 1), ⟨MvPolynomial.homogeneousComponent k p, (MvPolynomial.mem_iff_homogeneousComponent_mem hI p).mp hpI k⟩ :=
              Subtype.ext (by rw [Submodule.coe_sum]; exact (MvPolynomial.sum_homogeneousComponent p).symm)
            rw [hpe]
            apply Submodule.sum_mem; intro k hk
            have hmg : (k, (⟨MvPolynomial.homogeneousComponent k p, (MvPolynomial.mem_iff_homogeneousComponent_mem hI p).mp hpI k⟩ : I)) ∈ gens :=
              Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨k, hk, by simp [hpI]⟩⟩
            exact Submodule.subset_span ⟨e.symm ⟨_, hmg⟩, by simp⟩
          | zero => intro _; exact Submodule.zero_mem _
          | add x y hx hy ihx ihy =>
            intro hxy
            have hxI : x ∈ I := hS ▸ hx
            have hyI : y ∈ I := hS ▸ hy
            exact (show (⟨x + y, hxy⟩ : I) = ⟨x, hxI⟩ + ⟨y, hyI⟩ from rfl) ▸
              Submodule.add_mem _ (ihx hxI) (ihy hyI)
          | smul t x hx ihx =>
            intro htx
            have hxI : x ∈ I := hS ▸ hx
            exact (show (⟨t • x, htx⟩ : I) = t • ⟨x, hxI⟩ from rfl) ▸
              Submodule.smul_mem _ t (ihx hxI)
        exact hlift y.1 hy y.2⟩
/-- Main corollary: for any `N ≥ 1` and homogeneous ideal `I ⊆ ℂ[x₀,…,x_N]`,
for all sufficiently large `n : ℕ`, every Čech 0-cocycle of `S / I` in degree `n`
lifts to a global homogeneous polynomial `F ∈ S_n`. -/
theorem exists_surj_homogeneous_to_cech_H0 (hN : 1 ≤ N)
    (I : Ideal (PolyS N))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ t : Cech (GrMod.poly N) n 0,
        (∀ A : Simp N 1, ∃ u : (GrMod.ofIdeal N I hI).loc A.1 n,
          LocalizedModule.map (Submonoid.powers (ProdX N A.1)) I.subtype u.1 =
            (cechDiff (GrMod.poly N) n 0 t A).1) →
        ∃ F : PolyS N, F.IsHomogeneous n ∧
          ∀ A : Simp N 0, ∃ v : (GrMod.ofIdeal N I hI).loc A.1 n,
            toLaur N F - polyLocToLaur N A.1 n (t A) =
              polyLocToLaur N A.1 n ⟨LocalizedModule.map (Submonoid.powers (ProdX N A.1)) I.subtype v.1, by
                obtain ⟨y, k, hy, hv⟩ := v.2; exact ⟨y.1, k, hy, by rw [hv]; exact locMap_mk A.1 I.subtype y (powEl N A.1 k)⟩⟩ := by
  obtain ⟨n₀, hn₀⟩ := cech_vanish_general N N (GrMod.ofIdeal N I hI) 0 (by omega)
  refine ⟨n₀.toNat, fun n hn t hcompat => ?_⟩
  have hn' : n₀ ≤ (n : ℤ) := by omega
  let G := GrMod.ofIdeal N I hI
  let P := GrMod.poly N
  let ιLoc (A : Finset (Fin (N + 1))) : G.loc A n →ₗ[ℂ] P.loc A n :=
    let g := LocalizedModule.map (Submonoid.powers (ProdX N A)) I.subtype
    { toFun := fun z => ⟨g z.1, by
        obtain ⟨y, k, hy, hz⟩ := z.2
        exact ⟨y.1, k, hy, by rw [hz]; exact locMap_mk A I.subtype y (powEl N A k)⟩⟩
      map_add' := fun x y => Subtype.ext (g.map_add x.1 y.1)
      map_smul' := fun c x => Subtype.ext (locMap_csmul A I.subtype c x.1) }
  have hι_inj (A : Finset (Fin (N + 1))) : Function.Injective (ιLoc A) := fun x y h =>
    Subtype.ext (LocalizedModule.map_injective _ I.subtype Subtype.val_injective (congrArg Subtype.val h))
  have hι_res {A A' : Finset (Fin (N + 1))} (hsub : A ⊆ A') (y : G.loc A n) :
      ιLoc A' (G.locRes hsub n y) = P.locRes hsub n (ιLoc A y) := by
    apply Subtype.ext
    obtain ⟨v, vk, hv, hy⟩ := y.2
    have hy' : y = ⟨LocalizedModule.mk v (powEl N A vk), ⟨v, vk, hv, rfl⟩⟩ := Subtype.ext hy
    rw [hy']
    have h1 := G.locRes_mk hsub n v vk hv
    have h2 := P.locRes_mk hsub n v.1 vk hv
    have hia : ιLoc A ⟨LocalizedModule.mk v (powEl N A vk), ⟨v, vk, hv, rfl⟩⟩ =
        ⟨LocalizedModule.mk (S := Submonoid.powers (ProdX N A)) v.1 (powEl N A vk),
          ⟨v.1, vk, hv, rfl⟩⟩ := Subtype.ext (locMap_mk _ _ _ _)
    rw [hia]
    dsimp only [ιLoc, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h1, h2]; exact locMap_mk A' I.subtype _ (powEl N A' vk)
  choose u hu using hcompat
  have hu' (A : Simp N 1) : ιLoc A.1 (u A) = cechDiff P n 0 t A := Subtype.ext (hu A)
  have hdu : cechDiff G n 1 u = 0 := by
    funext A; apply hι_inj A.1
    rw [Pi.zero_apply, map_zero]
    have : ιLoc A.1 (cechDiff G n 1 u A) = cechDiff P n 1 (cechDiff P n 0 t) A := by
      rw [cechDiff, cechDiff, map_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [map_smul, hι_res]; exact congrArg (fun z => sgn A.1 j.1 • P.locRes (Finset.erase_subset j.1 A.1) n z) (hu' ⟨A.1.erase j.1, card_erase_eq A.2 j.2⟩)
    rw [this]; exact congrFun (cechDiff_sq_zero P n 0 t) A
  obtain ⟨v, hv⟩ := hn₀ n hn' u hdu
  let t' : Cech P n 0 := fun A => t A - ιLoc A.1 (v A)
  have hdt' : cechDiff P n 0 t' = 0 := by
    funext A
    simp only [cechDiff, t', map_sub, smul_sub, Finset.sum_sub_distrib, ← hι_res]
    have hsum : ∑ j ∈ A.1.attach, sgn A.1 j.1 • ιLoc A.1 (G.locRes (Finset.erase_subset j.1 A.1) n
        (v ⟨A.1.erase j.1, card_erase_eq A.2 j.2⟩)) = ιLoc A.1 (cechDiff G n 0 v A) := by
      simp only [cechDiff, map_sum, map_smul]
    rw [hsum, congrFun hv A, hu' A]
    exact sub_self _
  obtain ⟨F, hF, hFt⟩ := cech_H0_poly N hN n t' hdt'
  refine ⟨F, hF, fun A => ⟨-v A, ?_⟩⟩
  rw [← hFt A]
  change polyLocToLaur N A.1 n (t A - ιLoc A.1 (v A)) - polyLocToLaur N A.1 n (t A) =
    polyLocToLaur N A.1 n (ιLoc A.1 (-v A))
  rw [map_sub, map_neg, map_neg]; abel
end HomogeneousIdealCor
end CechSerre
/-!
Elementary Hilbert–Samuel multiplicity formula in `ℂ[x₀, x₁] / (x₀, x₁)^n`:
if `f ∈ MvPowerSeries (Fin 2) ℂ` has order `m`, then for every `n ≥ m`,
`finrank ℂ (P_n ⧸ Ideal.span {trunc_n f}) = m * n - m * (m - 1) / 2`,
so dividing by `n` converges to `m`.
-/
namespace Colength2D
open scoped BigOperators
open Filter Topology
public abbrev Poly2 := MvPolynomial (Fin 2) ℂ
public noncomputable abbrev Vars2 : Ideal Poly2 := Ideal.span (Set.range (MvPolynomial.X : Fin 2 → Poly2))
public abbrev Trunc2 (n : ℕ) := Poly2 ⧸ Vars2 ^ n
lemma deg2 (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  change ∑ i ∈ d.support, d i = d 0 + d 1
  rw [Finset.sum_subset (Finset.subset_univ _) (fun _ _ h => Finsupp.notMem_support_iff.mp h), Fin.sum_univ_two]
lemma mem_vars2_pow_iff (p : Poly2) (n : ℕ) :
    p ∈ Vars2 ^ n ↔ ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < n → p.coeff d = 0 := by
  rw [show Vars2 = MvPolynomial.idealOfVars (Fin 2) ℂ from rfl,
    MvPolynomial.mem_pow_idealOfVars_iff']
  constructor
  · intro h d hd
    exact h d (by rwa [deg2])
  · intro h d hd
    exact h d (by rw [deg2] at hd; exact hd)
/-- Monomial exponents `(a, b)` with `a + b < n`. -/
public noncomputable def expSet (n : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter (fun p => p.1 + p.2 < n)
    |>.image (fun p => Finsupp.single 0 p.1 + Finsupp.single 1 p.2)
lemma mem_expSet_iff (n : ℕ) (d : Fin 2 →₀ ℕ) :
    d ∈ expSet n ↔ d 0 + d 1 < n := by
  classical
  simp only [expSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨_, hab⟩, rfl⟩
    simpa using hab
  · intro h
    refine ⟨(d 0, d 1), ⟨⟨by omega, by omega⟩, h⟩, ?_⟩
    ext i; fin_cases i <;> simp
lemma card_expSet (n : ℕ) : (expSet n).card = n * (n + 1) / 2 := by
  classical
  have hinj : Set.InjOn (fun p : ℕ × ℕ => Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2)
      ((((Finset.range n) ×ˢ (Finset.range n)).filter (fun p => p.1 + p.2 < n)) : Set (ℕ × ℕ)) := by
    intro p₁ _ p₂ _ h
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
    have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    simp at h0 h1
    exact Prod.ext h0 h1
  rw [expSet, Finset.card_image_of_injOn hinj]
  clear hinj
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit :
        (((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter (fun p => p.1 + p.2 < k + 1)) =
        (((Finset.range k) ×ˢ (Finset.range k)).filter (fun p => p.1 + p.2 < k)) ∪
        ((Finset.range (k + 1)).image (fun a => (a, k - a))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hlt : a + b < k
        · left; exact ⟨⟨by omega, by omega⟩, hlt⟩
        · right; exact ⟨a, ha, Prod.ext rfl (by omega)⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨a', ha', heq⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨ha', by omega⟩, by omega⟩
    rw [hsplit, Finset.card_union_of_disjoint]
    · rw [ih, Finset.card_image_of_injOn (fun x _ y _ h => (Prod.mk.inj h).1), Finset.card_range]
      have hd : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
      rw [show (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) by ring, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    · rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at h1 h2
      obtain ⟨a', ha', heq⟩ := h2
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      omega
lemma finrank_trunc2 (n : ℕ) : Module.Finite ℂ (Trunc2 n) ∧ Module.finrank ℂ (Trunc2 n) = n * (n + 1) / 2 := by
  classical
  let φ : (expSet n → ℂ) →ₗ[ℂ] Trunc2 n :=
    { toFun := fun c => Ideal.Quotient.mk (Vars2 ^ n)
        (∑ d : expSet n, MvPolynomial.monomial d.1 (c d))
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, map_add]
      map_smul' := fun t c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        change Ideal.Quotient.mk _ (∑ d : expSet n, MvPolynomial.monomial d.1 (t * c d)) =
          t • Ideal.Quotient.mk _ (∑ d : expSet n, MvPolynomial.monomial d.1 (c d))
        have : ∑ d : expSet n, MvPolynomial.monomial d.1 (t * c d) =
            MvPolynomial.C t * ∑ d : expSet n, MvPolynomial.monomial d.1 (c d) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _
          rw [MvPolynomial.C_mul_monomial]
        rw [this, map_mul]; exact (Algebra.smul_def (R := ℂ) (A := Trunc2 n) t _).symm }
  have hbij : Function.Bijective φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c hc
      change Ideal.Quotient.mk (Vars2 ^ n) _ = 0 at hc
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_vars2_pow_iff] at hc
      funext d
      have h0 := hc d.1 ((mem_expSet_iff n d.1).mp d.2)
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single d] at h0
      · simpa using h0
      · intro e _ hne
        simp [MvPolynomial.coeff_monomial, show e.1 ≠ d.1 from fun h => hne (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ d) h
    · intro z
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine ⟨fun d => p.coeff d.1, ?_⟩
      change Ideal.Quotient.mk (Vars2 ^ n) _ = Ideal.Quotient.mk (Vars2 ^ n) p
      rw [Ideal.Quotient.eq, mem_vars2_pow_iff]
      intro d hd
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, Finset.sum_eq_single ⟨d, (mem_expSet_iff n d).mpr hd⟩]
      · simp
      · intro e _ hne
        simp [MvPolynomial.coeff_monomial, show e.1 ≠ d from fun h => hne (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨Module.Finite.equiv (LinearEquiv.ofBijective φ hbij), ?_⟩
  rw [← (LinearEquiv.ofBijective φ hbij).finrank_eq, Module.finrank_pi, Fintype.card_coe, card_expSet]
theorem finrank_trunc2_quot_principal (f : MvPowerSeries (Fin 2) ℂ) (m n : ℕ)
    (hord : f.order = (m : ℕ∞)) (hmn : m ≤ n) :
    let g : Trunc2 n := Ideal.Quotient.mk (Vars2 ^ n) (MvPowerSeries.truncTotal n f)
    Module.finrank ℂ (Trunc2 n ⧸ Ideal.span {g}) = m * n - m * (m - 1) / 2 := by
  classical
  dsimp only
  have hker_q (k : ℕ) (h : MvPowerSeries (Fin 2) ℂ) :
      Ideal.Quotient.mk (Vars2 ^ k) (MvPowerSeries.truncTotal k h) = 0 ↔ (k : ℕ∞) ≤ h.order := by
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_vars2_pow_iff]
    constructor
    · intro hz
      apply MvPowerSeries.nat_le_order; intro d hd
      have hd' : d 0 + d 1 < k := by rwa [deg2] at hd
      have := hz d hd'
      rwa [MvPowerSeries.coeff_truncTotal h hd] at this
    · intro hle d hd
      have hd' : d.degree < k := by rwa [deg2]
      rw [MvPowerSeries.coeff_truncTotal h hd']
      exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd') hle)
  let g : Trunc2 n := Ideal.Quotient.mk (Vars2 ^ n) (MvPowerSeries.truncTotal n f)
  let liftPoly (p : Poly2) : MvPowerSeries (Fin 2) ℂ := (p : MvPowerSeries (Fin 2) ℂ)
  let μ_raw : Poly2 →ₗ[ℂ] Trunc2 n :=
    { toFun := fun p => g * Ideal.Quotient.mk (Vars2 ^ n) p
      map_add' := fun _ _ => by simp [mul_add]
      map_smul' := fun c p => by
        change g * Ideal.Quotient.mk _ (c • p) =
          c • (g * Ideal.Quotient.mk _ p)
        rw [show (c • p : Poly2) = MvPolynomial.C c * p from MvPolynomial.smul_eq_C_mul p c, map_mul, mul_left_comm]; change algebraMap ℂ (Trunc2 n) c * _ = _; exact (Algebra.smul_def (R := ℂ) (A := Trunc2 n) c _).symm }
  have htrunc_mul (h : MvPowerSeries (Fin 2) ℂ) :
      Ideal.Quotient.mk (Vars2 ^ n) (MvPowerSeries.truncTotal n (f * h)) =
      g * Ideal.Quotient.mk (Vars2 ^ n) (MvPowerSeries.truncTotal n h) := by
    change Ideal.Quotient.mk (Vars2 ^ n) _ = Ideal.Quotient.mk (Vars2 ^ n) (_ * _)
    rw [Ideal.Quotient.eq, mem_vars2_pow_iff]
    intro d hd
    have hd' : d.degree < n := by rwa [deg2]
    rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncTotal _ hd', MvPowerSeries.coeff_mul,
      MvPolynomial.coeff_mul]
    apply sub_eq_zero.mpr; apply Finset.sum_congr rfl; intro p hp
    have hsum : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h1 : p.1.degree < n := by
      have : p.1 0 + p.1 1 ≤ d 0 + d 1 := by
        have := congrArg (fun x : Fin 2 →₀ ℕ => x 0) hsum
        have := congrArg (fun x : Fin 2 →₀ ℕ => x 1) hsum
        simp at *; omega
      rw [deg2]; exact lt_of_le_of_lt this hd
    have h2 : p.2.degree < n := by
      have : p.2 0 + p.2 1 ≤ d 0 + d 1 := by
        have := congrArg (fun x : Fin 2 →₀ ℕ => x 0) hsum
        have := congrArg (fun x : Fin 2 →₀ ℕ => x 1) hsum
        simp at *; omega
      rw [deg2]; exact lt_of_le_of_lt this hd
    rw [MvPowerSeries.coeff_truncTotal f h1, MvPowerSeries.coeff_truncTotal h h2]
  have hker_μ : (Vars2 ^ (n - m)).restrictScalars ℂ ≤ LinearMap.ker μ_raw := by
    intro p hp
    change g * Ideal.Quotient.mk (Vars2 ^ n) p = 0
    have hp_ord : ((n - m : ℕ) : ℕ∞) ≤ (p : MvPowerSeries (Fin 2) ℂ).order := by
      apply MvPowerSeries.nat_le_order; intro d hd
      rw [MvPolynomial.coeff_coe]
      exact (mem_vars2_pow_iff p (n - m)).mp hp d (by rw [← deg2]; exact hd)
    have hprod_ord : (n : ℕ∞) ≤ (f * (p : MvPowerSeries (Fin 2) ℂ)).order := by
      rw [MvPowerSeries.order_mul, hord]
      calc (n : ℕ∞) = (m : ℕ∞) + ((n - m : ℕ) : ℕ∞) := by exact_mod_cast (Nat.add_sub_cancel' hmn).symm
        _ ≤ _ := add_le_add_right hp_ord _
    have h0 := (hker_q n (f * (p : MvPowerSeries (Fin 2) ℂ))).mpr hprod_ord
    rw [htrunc_mul] at h0
    have hpe : Ideal.Quotient.mk (Vars2 ^ n) (MvPowerSeries.truncTotal n (p : MvPowerSeries (Fin 2) ℂ)) =
        Ideal.Quotient.mk (Vars2 ^ n) p := by
      rw [Ideal.Quotient.eq, mem_vars2_pow_iff]; intro d hd
      rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncTotal _ (by rwa [deg2]),
        MvPolynomial.coeff_coe, sub_self]
    rwa [hpe] at h0
  let μ : Trunc2 (n - m) →ₗ[ℂ] Trunc2 n := Submodule.liftQ (Vars2 ^ (n - m) |>.restrictScalars ℂ) μ_raw hker_μ
  have hμ_inj : Function.Injective μ := by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change g * Ideal.Quotient.mk (Vars2 ^ n) p = 0 at hx
    have hpe : Ideal.Quotient.mk (Vars2 ^ n) (MvPowerSeries.truncTotal n (p : MvPowerSeries (Fin 2) ℂ)) =
        Ideal.Quotient.mk (Vars2 ^ n) p := by
      rw [Ideal.Quotient.eq, mem_vars2_pow_iff]; intro d hd
      rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncTotal _ (by rwa [deg2]),
        MvPolynomial.coeff_coe, sub_self]
    rw [← hpe, ← htrunc_mul, hker_q, MvPowerSeries.order_mul, hord] at hx
    have hp_ord : ((n - m : ℕ) : ℕ∞) ≤ (p : MvPowerSeries (Fin 2) ℂ).order := by
      cases hp0 : (p : MvPowerSeries (Fin 2) ℂ).order with
      | top => exact le_top
      | coe k =>
        rw [hp0, ← Nat.cast_add] at hx
        have : n ≤ m + k := by exact_mod_cast hx
        exact_mod_cast (by omega : n - m ≤ k)
    change Ideal.Quotient.mk (Vars2 ^ (n - m)) p = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_vars2_pow_iff]
    intro d hd
    have hd' : d.degree < n - m := by rwa [deg2]
    rw [← MvPolynomial.coeff_coe]
    exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd') hp_ord)
  have hrange : LinearMap.range μ = (Ideal.span {g}).restrictScalars ℂ := by
    ext z; constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change g * Ideal.Quotient.mk (Vars2 ^ n) p ∈ Ideal.span {g}
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · intro hz
      rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hz
      obtain ⟨q, rfl⟩ := hz
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨Ideal.Quotient.mk (Vars2 ^ (n - m)) p, rfl⟩
  haveI : Module.Finite ℂ (Trunc2 n) := (finrank_trunc2 n).1
  have hdim_sub : Module.finrank ℂ (Trunc2 n ⧸ (Ideal.span {g}).restrictScalars ℂ) +
      Module.finrank ℂ ((Ideal.span {g}).restrictScalars ℂ) =
      Module.finrank ℂ (Trunc2 n) :=
    Submodule.finrank_quotient_add_finrank _
  have hdim_ran : Module.finrank ℂ (LinearMap.range μ) = Module.finrank ℂ (Trunc2 (n - m)) :=
    (LinearEquiv.ofInjective μ hμ_inj).symm.finrank_eq
  rw [hrange] at hdim_ran
  rw [(finrank_trunc2 n).2] at hdim_sub
  rw [(finrank_trunc2 (n - m)).2] at hdim_ran
  have harith : n * (n + 1) / 2 - (n - m) * (n - m + 1) / 2 = m * n - m * (m - 1) / 2 := by
    have hdiv (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    have hdivm : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
      cases m with
      | zero => simp
      | succ k => exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd)
    have hsub1 : (n - m) * (n - m + 1) / 2 ≤ n * (n + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le n m) (by omega))
    have hsub2 : m * (m - 1) / 2 ≤ m * n :=
      (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left m ((Nat.sub_le m 1).trans hmn))
    have hmul : 2 * (n * (n + 1) / 2 - (n - m) * (n - m + 1) / 2) = 2 * (m * n - m * (m - 1) / 2) := by
      have h1 : (2 : ℤ) * ↑(n * (n + 1) / 2) = (n : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast hdiv n
      have h2 : (2 : ℤ) * ↑((n - m) * (n - m + 1) / 2) = ((n : ℤ) - (m : ℤ)) * ((n : ℤ) - (m : ℤ) + 1) := by
        have h' : (2 : ℤ) * ↑((n - m) * (n - m + 1) / 2) = ↑(n - m) * (↑(n - m) + 1) := by exact_mod_cast hdiv (n - m)
        rw [Nat.cast_sub hmn] at h'; exact h'
      have h3 : (2 : ℤ) * ↑(m * (m - 1) / 2) = (m : ℤ) * ((m : ℤ) - 1) := by
        cases m with
        | zero => simp
        | succ k =>
          have h' : (2 : ℤ) * ↑((k + 1) * ((k + 1) - 1) / 2) = ↑(k + 1) * ↑k := by exact_mod_cast hdivm
          rw [h']; push_cast; ring
      have hz : (2 : ℤ) * (↑(n * (n + 1) / 2) - ↑((n - m) * (n - m + 1) / 2)) =
          (2 : ℤ) * (↑(m * n) - ↑(m * (m - 1) / 2)) := by
        rw [Nat.cast_mul]; linarith
      rw [← Nat.cast_sub hsub1, ← Nat.cast_sub hsub2] at hz
      exact_mod_cast hz
    omega
  rw [hdim_ran] at hdim_sub
  rw [← harith]
  have hle_tot : (n - m) * (n - m + 1) / 2 ≤ n * (n + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le n m) (by omega))
  exact Nat.eq_sub_of_add_eq hdim_sub
theorem tendsto_multiplicity_of_trunc2_quot (m : ℕ) :
    Tendsto (fun n : ℕ => ((m * n - m * (m - 1) / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (m : ℝ)) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      ((m * n - m * (m - 1) / 2 : ℕ) : ℝ) / (n : ℝ) =
      (m : ℝ) - ((m * (m - 1) / 2 : ℕ) : ℝ) / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (max m 1)] with n hn
    have hnm : m ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)
    have hle : m * (m - 1) / 2 ≤ m * n := by
      calc m * (m - 1) / 2 ≤ m * (m - 1) := Nat.div_le_self _ _
        _ ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
        _ ≤ m * n := Nat.mul_le_mul_left m hnm
    rw [Nat.cast_sub hle, sub_div, Nat.cast_mul, mul_div_cancel_right₀ _ hn1.ne']
  rw [tendsto_congr' hev]
  have h0 : Tendsto (fun n : ℕ => (m : ℝ) - ((m * (m - 1) / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 ((m : ℝ) - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  simpa using h0
end Colength2D
/-!
Bridges 1–3 for `wp-nagata-biran-conjecture`:
- Bridge 1: `Smooth f` + `IsIntegral X` + `topologicalKrullDim X = 2` ⇒
  `SmoothOfRelativeDimension 2 f` (for `f : X ⟶ Spec ℂ`).
-/
namespace NagataSurface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped AlgebraicGeometry BigOperators
noncomputable section
variable [_hR2_2 : Fact OMA.R_wp_nagata_biran_conjecture_R2.H2]
/-- Any `Algebra.IsStandardSmooth R S` has some relative dimension `n : ℕ`. -/
lemma exists_relDim_of_isStandardSmooth {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [h : Algebra.IsStandardSmooth R S] :
    ∃ n : ℕ, Algebra.IsStandardSmoothOfRelativeDimension n R S := by
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := h.out
  letI := hσ
  haveI := hι
  exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩
/-- Every maximal ideal of a finite-type `ℂ`-algebra has residue field `ℂ`, realized by a
`ℂ`-algebra homomorphism `ρ : A →ₐ[ℂ] ℂ` with `ker ρ = M`. -/
lemma exists_algHom_ker_eq_of_isMaximal {A : Type} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (M : Ideal A) [hM : M.IsMaximal] :
    ∃ ρ : A →ₐ[ℂ] ℂ, RingHom.ker ρ = M := by
  letI : Field (A ⧸ M) := Ideal.Quotient.field M
  have hsurj : Function.Surjective ((Ideal.Quotient.mkₐ ℂ M) : A →ₐ[ℂ] A ⧸ M) :=
    Ideal.Quotient.mk_surjective
  obtain ⟨S, hS⟩ := (inferInstance : Algebra.FiniteType ℂ A).out
  let π : MvPolynomial S ℂ →ₐ[ℂ] A := MvPolynomial.aeval (Subtype.val : S → A)
  have hπ : Function.Surjective π := by
    rw [← AlgHom.range_eq_top, eq_top_iff]
    rw [← hS]
    refine Algebra.adjoin_le fun a ha => ?_
    exact ⟨MvPolynomial.X ⟨a, ha⟩, by simp [π]⟩
  have hcomp : Function.Surjective ((Ideal.Quotient.mkₐ ℂ M).comp π : MvPolynomial S ℂ →+* A ⧸ M) :=
    hsurj.comp hπ
  letI : Finite S := S.finite_toSet
  have hint : (((Ideal.Quotient.mkₐ ℂ M).comp π).toRingHom.comp MvPolynomial.C).IsIntegral :=
    MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing _ hcomp
  have halg_eq : ((Ideal.Quotient.mkₐ ℂ M).comp π).toRingHom.comp MvPolynomial.C = algebraMap ℂ (A ⧸ M) := by
    ext c; simp [MvPolynomial.algebraMap_eq]
  have halg : Algebra.IsAlgebraic ℂ (A ⧸ M) := by
    rw [Algebra.isAlgebraic_iff_isIntegral]
    exact ⟨fun x => by
      have hx := hint x
      rwa [halg_eq] at hx⟩
  let φ : (A ⧸ M) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  refine ⟨φ.comp (Ideal.Quotient.mkₐ ℂ M), ?_⟩
  ext a
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk, map_eq_zero_iff φ φ.injective, Ideal.Quotient.eq_zero_iff_mem]
/-- Standard prime chain `0 < (X 0) < (X 0, X 1) < ... < (X 0, ..., X (n-1))` in `ℂ[X_0,...,X_{n-1}]`. -/
lemma exists_mvPoly_idealOfVars_chain (n : ℕ) :
    ∃ s : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) ℂ)),
      s.length = n ∧ s.last.asIdeal = MvPolynomial.idealOfVars (Fin n) ℂ := by
  let P := MvPolynomial (Fin n) ℂ
  let I (k : ℕ) : Ideal P := Ideal.span ((MvPolynomial.X : Fin n → P) '' {i : Fin n | i.1 < k})
  have hprime (k : ℕ) : (I k).IsPrime := by
    let ev : P →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
      MvPolynomial.aeval fun i : Fin n => if i.1 < k then 0 else MvPolynomial.X i
    have hker : RingHom.ker ev = I k := by
      apply le_antisymm
      · intro p hp
        have hsum := MvPolynomial.as_sum p
        rw [hsum]
        apply Ideal.sum_mem
        intro d hd
        by_cases hhit : ∃ i : Fin n, i.1 < k ∧ 0 < d i
        · obtain ⟨i, hi, hdi⟩ := hhit
          have hdvd : MvPolynomial.X i ∣ MvPolynomial.monomial d (p.coeff d) :=
            ⟨MvPolynomial.monomial (d - Finsupp.single i 1) (p.coeff d), by
              rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
                add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hdi)]⟩
          obtain ⟨q, hq⟩ := hdvd
          rw [hq]
          exact Ideal.mul_mem_right q _ (Ideal.subset_span ⟨i, hi, rfl⟩)
        · push Not at hhit
          have hcoeff : (ev p).coeff d = p.coeff d := by
            have heq_m (e : Fin n →₀ ℕ) :
                ev (MvPolynomial.monomial e (p.coeff e)) =
                if ∀ i : Fin n, i.1 < k → e i = 0 then MvPolynomial.monomial e (p.coeff e) else 0 := by
              rw [MvPolynomial.aeval_monomial]
              by_cases h0 : ∀ i : Fin n, i.1 < k → e i = 0
              · rw [if_pos h0]
                have hprod : e.prod (fun i c => (if i.1 < k then (0 : P) else MvPolynomial.X i) ^ c) =
                    e.prod (fun i c => (MvPolynomial.X i : P) ^ c) := by
                  apply Finset.prod_congr rfl; intro i hi
                  have hge : ¬ i.1 < k := fun hlt => (Finsupp.mem_support_iff.mp hi) (h0 i hlt)
                  simp [hge]
                rw [hprod, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
              · rw [if_neg h0]; push Not at h0
                obtain ⟨i, hi, hei⟩ := h0
                have hprod : e.prod (fun j c => (if j.1 < k then (0 : P) else MvPolynomial.X j) ^ c) = 0 :=
                  Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hei) (by simp [hi, hei])
                rw [hprod, mul_zero]
            change MvPolynomial.coeff d (ev p) = p.coeff d
            rw [hsum, map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single d]
            · rw [heq_m d, if_pos (fun i hi => Nat.eq_zero_of_le_zero (hhit i hi)), MvPolynomial.coeff_monomial, if_pos rfl]
              exact congrArg (MvPolynomial.coeff d) hsum
            · intro e _ hne
              rw [heq_m e]; split_ifs with h0
              · simp [MvPolynomial.coeff_monomial, hne]
              · simp
            · intro h; exact absurd hd h
          have : p.coeff d = 0 := by
            have hev0 : ev p = 0 := hp
            have hc := congrArg (MvPolynomial.coeff d) hev0
            rwa [MvPolynomial.coeff_zero, hcoeff] at hc
          exact absurd this (MvPolynomial.mem_support_iff.mp hd)
      · rw [Ideal.span_le]
        rintro _ ⟨i, hi, rfl⟩
        have hi' : i.1 < k := hi
        change ev (MvPolynomial.X i) = 0
        rw [MvPolynomial.aeval_X, if_pos hi']
    rw [← hker]
    exact RingHom.ker_isPrime ev.toRingHom
  have hlt (k : ℕ) (hk : k < n) : I k < I (k + 1) := by
    refine lt_of_le_of_ne (Ideal.span_mono (Set.image_mono fun i (hi : i.1 < k) => Nat.lt_succ_of_lt hi)) ?_
    intro heq
    have hmem : (MvPolynomial.X ⟨k, hk⟩ : P) ∈ I k := by
      rw [heq]; exact Ideal.subset_span ⟨⟨k, hk⟩, by show k < k + 1; omega, rfl⟩
    let ev : P →ₐ[ℂ] ℂ :=
      MvPolynomial.aeval fun i : Fin n => if i.1 < k then 0 else 1
    have h0 : ev (MvPolynomial.X ⟨k, hk⟩) = 0 := by
      have : I k ≤ RingHom.ker ev := by
        rw [Ideal.span_le]; rintro _ ⟨i, hi, rfl⟩
        have hi' : i.1 < k := hi
        change ev (MvPolynomial.X i) = 0
        rw [MvPolynomial.aeval_X, if_pos hi']
      exact this hmem
    change MvPolynomial.aeval (fun i : Fin n => if i.1 < k then (0 : ℂ) else 1) (MvPolynomial.X ⟨k, hk⟩) = 0 at h0
    rw [MvPolynomial.aeval_X, if_neg (lt_irrefl k)] at h0
    exact one_ne_zero h0
  let s : LTSeries (PrimeSpectrum P) :=
    { length := n
      toFun := fun j => ⟨I j.1, hprime j.1⟩
      step := fun j => hlt j.1 j.2 }
  refine ⟨s, rfl, ?_⟩
  change I n = MvPolynomial.idealOfVars (Fin n) ℂ
  unfold I MvPolynomial.idealOfVars
  congr 1; ext p; simp [Fin.is_lt]
/-- For a standard-smooth `ℂ`-algebra `A` of relative dimension `n`, every maximal ideal `M`
has height exactly `n`. -/
lemma height_eq_of_isStandardSmooth_of_isMaximal (n : ℕ) {A : Type} [CommRing A] [Algebra ℂ A]
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ A] (M : Ideal A) [hM : M.IsMaximal] :
    M.height = (n : ℕ∞) := by
  haveI : Algebra.IsStandardSmooth ℂ A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  haveI : Algebra.FiniteType ℂ A := inferInstance
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  obtain ⟨ρ, hρ⟩ := exists_algHom_ker_eq_of_isMaximal M
  obtain ⟨x, hx0, hxet⟩ := (Fact.out (p := OMA.R_wp_nagata_biran_conjecture_R2.H2)).1 n ρ
  let P := MvPolynomial (Fin n) ℂ
  let φ : P →ₐ[ℂ] A := MvPolynomial.aeval x
  letI : Algebra P A := φ.toRingHom.toAlgebra
  haveI : IsScalarTower ℂ P A := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  haveI : Algebra.Etale P A := by
    constructor
    · exact hxet.formallyEtale
    · exact hxet.finitePresentation
  have hunder : M.under P = MvPolynomial.idealOfVars (Fin n) ℂ := by
    ext p
    rw [Ideal.mem_under, ← hρ, RingHom.mem_ker]
    change ρ (φ p) = 0 ↔ p ∈ MvPolynomial.idealOfVars (Fin n) ℂ
    have hcomp : ρ.comp φ = MvPolynomial.aeval (0 : Fin n → ℂ) := by
      ext i; simp [φ, hx0 i]
    have : ρ (φ p) = MvPolynomial.aeval (0 : Fin n → ℂ) p := congrArg (fun g => g p) hcomp
    rw [this, show MvPolynomial.idealOfVars (Fin n) ℂ = MvPolynomial.idealOfVars (Fin n) ℂ ^ 1 from (pow_one _).symm,
      MvPolynomial.mem_pow_idealOfVars_iff']
    rw [MvPolynomial.aeval_eq_eval]
    constructor
    · intro h0 d hd
      have hd0 : d = 0 := Finsupp.ext fun i => by
        by_contra hnz
        have hpos : 0 < d i := Nat.pos_of_ne_zero hnz
        have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr hnz
        have hle1 : d i ≤ d.degree := by
          change d i ≤ ∑ j ∈ d.support, d j
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        omega
      subst hd0
      change MvPolynomial.coeff 0 p = 0
      rw [← MvPolynomial.constantCoeff_eq, show MvPolynomial.constantCoeff p = MvPolynomial.eval 0 p from (congrArg (fun g => g p) MvPolynomial.eval_zero).symm]
      exact h0
    · intro hc
      rw [MvPolynomial.eval_zero]; exact hc 0 (by simp)
  have hle : M.height ≤ (n : ℕ∞) := by
    have hkrull : (M.height : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime M) :=
      (IsLocalization.AtPrime.ringKrullDim_eq_height M (Localization.AtPrime M)).symm
    have hbound : ringKrullDim (Localization.AtPrime M) ≤
        ((IsLocalRing.maximalIdeal (Localization.AtPrime M)).spanFinrank : WithBot ℕ∞) :=
      ringKrullDim_le_spanFinrank_maximalIdeal (Localization.AtPrime M)
    have hgen : IsLocalRing.maximalIdeal (Localization.AtPrime M) =
        Ideal.span (Set.range fun i : Fin n => algebraMap A (Localization.AtPrime M) (x i)) := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M (Localization.AtPrime M)]
      rw [← (Fact.out (p := OMA.R_wp_nagata_biran_conjecture_R2.H2)).2.1 (R := P) M]
      rw [hunder, MvPolynomial.idealOfVars, Ideal.map_span]
      congr 1; ext y
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      refine exists_congr fun i => ?_
      change algebraMap P (Localization.AtPrime M) (MvPolynomial.X i) = y ↔
        algebraMap A (Localization.AtPrime M) (x i) = y
      rw [IsScalarTower.algebraMap_apply P A (Localization.AtPrime M)]
      change (algebraMap A (Localization.AtPrime M)) (φ (MvPolynomial.X i)) = y ↔
        (algebraMap A (Localization.AtPrime M)) (x i) = y
      rw [show φ (MvPolynomial.X i) = x i from MvPolynomial.aeval_X x i]
    have hfin : (IsLocalRing.maximalIdeal (Localization.AtPrime M)).spanFinrank ≤ n := by
      rw [hgen]
      calc (Ideal.span (Set.range fun i : Fin n => algebraMap A (Localization.AtPrime M) (x i))).spanFinrank
          ≤ (Set.range fun i : Fin n => algebraMap A (Localization.AtPrime M) (x i)).ncard :=
            Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)
        _ ≤ n := by
            have := Set.ncard_image_le (s := (Set.univ : Set (Fin n))) (f := fun i => algebraMap A (Localization.AtPrime M) (x i))
            simpa using this
    have hle' : (M.height : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) :=
      hkrull.le.trans (hbound.trans (by exact_mod_cast hfin))
    exact WithBot.coe_le_coe.mp hle'
  have hge : (n : ℕ∞) ≤ M.height := by
    haveI : Algebra.HasGoingDown P A := Algebra.HasGoingDown.of_flat
    obtain ⟨l, hllen, hllast⟩ := exists_mvPoly_idealOfVars_chain n
    haveI : M.LiesOver l.last.asIdeal := ⟨by rw [hllast, hunder]⟩
    obtain ⟨l', hl'len, hl'last, _⟩ :=
      Ideal.exists_ltSeries_of_hasGoingDown (R := P) (S := A) l M
    calc (n : ℕ∞) = (l.length : ℕ∞) := by rw [hllen]
      _ = (l'.length : ℕ∞) := by rw [hl'len]
      _ ≤ Order.height l'.last := Order.length_le_height (p := l') le_rfl
      _ = l'.last.asIdeal.height := (PrimeSpectrum.height_eq_orderHeight l'.last).symm
      _ = M.height := by rw [hl'last]
  exact le_antisymm hle hge
/-- A nontrivial standard-smooth `ℂ`-algebra of relative dimension `n` has `ringKrullDim A = n`. -/
lemma ringKrullDim_eq_of_isStandardSmooth (n : ℕ) {A : Type} [CommRing A] [Nontrivial A]
    [Algebra ℂ A] [Algebra.IsStandardSmoothOfRelativeDimension n ℂ A] :
    ringKrullDim A = (n : WithBot ℕ∞) := by
  rw [← Ideal.sup_isMaximal_height_eq_ringKrullDim]
  apply congrArg (fun x : ℕ∞ => (x : WithBot ℕ∞))
  apply le_antisymm
  · refine iSup₂_le fun M hM => ?_
    haveI := hM
    exact (height_eq_of_isStandardSmooth_of_isMaximal n M).le
  · obtain ⟨M, hM⟩ := Ideal.exists_maximal A
    haveI := hM
    refine le_iSup₂_of_le M hM ?_
    exact (height_eq_of_isStandardSmooth_of_isMaximal n M).ge
/-- For an integral scheme covered by opens `V x` all of topological Krull dimension `n`,
we have `topologicalKrullDim X = n`. -/
lemma topologicalKrullDim_eq_of_open_cover {X : Type*} [TopologicalSpace X] [Nonempty X]
    {ι : Type*} (V : ι → Opens X) (hcov : ∀ x : X, ∃ i : ι, x ∈ V i) (n : ℕ)
    (hdim : ∀ i : ι, topologicalKrullDim (V i) = (n : WithBot ℕ∞)) :
    topologicalKrullDim X = (n : WithBot ℕ∞) := by
  apply le_antisymm
  · refine iSup_le fun s => ?_
    obtain ⟨x, hx⟩ := s.head.isIrreducible.nonempty
    obtain ⟨i, hi⟩ := hcov x
    have hcl_eq (Z : IrreducibleCloseds X) (hxZ : x ∈ Z.carrier) :
        closure (Z.carrier ∩ (V i : Set X)) = Z.carrier := by
      apply Set.Subset.antisymm
      · exact closure_minimal Set.inter_subset_left Z.isClosed
      · intro y hy
        rw [mem_closure_iff]
        intro W hW hyW
        have hne := Z.isIrreducible.isPreirreducible W (V i) hW (V i).isOpen ⟨y, hy, hyW⟩ ⟨x, hxZ, hi⟩
        obtain ⟨z, hzZ, hzW, hzV⟩ := hne
        exact ⟨z, hzW, hzZ, hzV⟩
    have hmem_head (j : Fin (s.length + 1)) : x ∈ (s.toFun j).carrier :=
      (s.head_le j) hx
    let f (j : Fin (s.length + 1)) : IrreducibleCloseds (V i) :=
      { carrier := Subtype.val ⁻¹' (s.toFun j).carrier
        isIrreducible' := by
          constructor
          · exact ⟨⟨x, hi⟩, hmem_head j⟩
          · intro U₁ U₂ hU₁ hU₂ hne₁ hne₂
            rw [isOpen_induced_iff] at hU₁ hU₂
            obtain ⟨W₁, hW₁, rfl⟩ := hU₁
            obtain ⟨W₂, hW₂, rfl⟩ := hU₂
            obtain ⟨⟨a₁, ha₁V⟩, ha₁Z, ha₁W⟩ := hne₁
            obtain ⟨⟨a₂, ha₂V⟩, ha₂Z, ha₂W⟩ := hne₂
            have h := (s.toFun j).isIrreducible.isPreirreducible (W₁ ∩ V i) (W₂ ∩ V i)
              (hW₁.inter (V i).isOpen) (hW₂.inter (V i).isOpen)
              ⟨a₁, ha₁Z, ha₁W, ha₁V⟩ ⟨a₂, ha₂Z, ha₂W, ha₂V⟩
            obtain ⟨z, hzZ, ⟨hzW₁, hzV⟩, ⟨hzW₂, _⟩⟩ := h
            exact ⟨⟨z, hzV⟩, hzZ, hzW₁, hzW₂⟩
        isClosed' := (s.toFun j).isClosed.preimage continuous_subtype_val }
    have hf_step (j : Fin s.length) : f j.castSucc < f j.succ := by
      have hst : s.toFun j.castSucc < s.toFun j.succ := s.step j
      refine lt_of_le_of_ne (fun p hp => hst.le hp) ?_
      intro heq
      have hsub_eq : (s.toFun j.castSucc).carrier ∩ (V i : Set X) =
          (s.toFun j.succ).carrier ∩ (V i : Set X) := by
        ext z; constructor
        · rintro ⟨hz, hzV⟩
          have : (⟨z, hzV⟩ : V i) ∈ (f j.castSucc).carrier := hz
          rw [heq] at this; exact ⟨this, hzV⟩
        · rintro ⟨hz, hzV⟩
          have : (⟨z, hzV⟩ : V i) ∈ (f j.succ).carrier := hz
          rw [← heq] at this; exact ⟨this, hzV⟩
      have hceq : (s.toFun j.castSucc).carrier = (s.toFun j.succ).carrier := by
        rw [← hcl_eq _ (hmem_head j.castSucc), ← hcl_eq _ (hmem_head j.succ), hsub_eq]
      exact (s.step j).ne (IrreducibleCloseds.ext hceq)
    let s' : LTSeries (IrreducibleCloseds (V i)) :=
      { length := s.length
        toFun := f
        step := hf_step }
    calc (s.length : WithBot ℕ∞) = (s'.length : WithBot ℕ∞) := rfl
      _ ≤ topologicalKrullDim (V i) := le_iSup (fun t : LTSeries (IrreducibleCloseds (V i)) => (t.length : WithBot ℕ∞)) s'
      _ = (n : WithBot ℕ∞) := hdim i
  · obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨i, _⟩ := hcov x
    rw [← hdim i]
    exact topologicalKrullDim_subspace_le X (V i)
/-- **Bridge 1:** An integral complex scheme `X` smooth over `Spec ℂ` with
`topologicalKrullDim X = 2` is `SmoothOfRelativeDimension 2`. -/
theorem smoothOfRelDimTwo_of_smooth_dim2
    (X : Scheme) [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of ℂ))
    [Smooth f] (hdim : topologicalKrullDim X = 2) :
    SmoothOfRelativeDimension 2 f := by
  have htop_aff : IsAffineOpen (⊤ : (Spec (CommRingCat.of ℂ)).Opens) := isAffineOpen_top _
  let isoC : CommRingCat.of ℂ ≅ Γ(Spec (CommRingCat.of ℂ), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm
  letI algOf (V : X.Opens) : Algebra ℂ Γ(X, V) :=
    (isoC.hom ≫ f.appLE ⊤ V le_top).hom.toAlgebra
  have hcover (x : X) : ∃ (V : X.Opens) (_ : IsAffineOpen V) (_ : x ∈ V) (n : ℕ),
      @Algebra.IsStandardSmoothOfRelativeDimension n ℂ Γ(X, V) _ _ (algOf V) := by
    obtain ⟨U, _, V, hV, hxV, e, hstd⟩ := Smooth.exists_isStandardSmooth f x
    have hUtop : U = ⊤ := by
      have hne : (U : Set (Spec (CommRingCat.of ℂ))).Nonempty := ⟨f x, e hxV⟩
      ext q; constructor
      · intro _; trivial
      · intro _
        obtain ⟨q₀, hq₀⟩ := hne
        exact (Subsingleton.elim q q₀) ▸ hq₀
    subst hUtop
    have hcomp : (isoC.hom ≫ f.appLE ⊤ V le_top).hom.IsStandardSmooth :=
      (RingHom.isStandardSmooth_respectsIso).right (f.appLE ⊤ V le_top).hom isoC.commRingCatIsoToRingEquiv hstd
    letI := algOf V
    haveI : Algebra.IsStandardSmooth ℂ Γ(X, V) := hcomp
    obtain ⟨n, hn⟩ := exists_relDim_of_isStandardSmooth (R := ℂ) (S := Γ(X, V))
    exact ⟨V, hV, hxV, n, hn⟩
  choose V hV hxV n hn using hcover
  have hne_V (x : X) : Nonempty (V x) := ⟨⟨x, hxV x⟩⟩
  have hnt_open (W : X.Opens) (hW : IsAffineOpen W) (hne : Nonempty W) : Nontrivial Γ(X, W) := by
    have : Nonempty (PrimeSpectrum Γ(X, W)) := ⟨hW.isoSpec.hom hne.some⟩
    exact PrimeSpectrum.nonempty_iff_nontrivial.mp this
  have hdim_V (x : X) : topologicalKrullDim (V x) = (n x : WithBot ℕ∞) := by
    letI := algOf (V x)
    haveI := hn x
    haveI := hnt_open (V x) (hV x) (hne_V x)
    rw [IsHomeomorph.topologicalKrullDim_eq _ (hV x).isoSpec.hom.homeomorph.isHomeomorph]
    change topologicalKrullDim (PrimeSpectrum Γ(X, V x)) = _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact ringKrullDim_eq_of_isStandardSmooth (n x)
  have hall_eq (x₁ x₂ : X) : n x₁ = n x₂ := by
    have hinter : ((V x₁ ⊓ V x₂ : X.Opens) : Set X).Nonempty := by
      have h := PreirreducibleSpace.isPreirreducible_univ (X := X) (V x₁) (V x₂)
        (V x₁).isOpen (V x₂).isOpen ⟨x₁, trivial, hxV x₁⟩ ⟨x₂, trivial, hxV x₂⟩
      obtain ⟨z, _, hz₁, hz₂⟩ := h
      exact ⟨z, hz₁, hz₂⟩
    obtain ⟨z, hz₁, hz₂⟩ := hinter
    obtain ⟨f₁, hf₁sub, hzf₁⟩ := (hV x₁).exists_basicOpen_le (V := V x₁ ⊓ V x₂) ⟨z, hz₁, hz₂⟩ hz₁
    have hD₁_aff : IsAffineOpen (X.basicOpen f₁) := (hV x₁).basicOpen f₁
    obtain ⟨f₂, hf₂sub, hzf₂⟩ := (hV x₂).exists_basicOpen_le (V := X.basicOpen f₁) ⟨z, hzf₁⟩ hz₂
    have hD₂_aff : IsAffineOpen (X.basicOpen f₂) := (hV x₂).basicOpen f₂
    have hne_D₂ : Nonempty (X.basicOpen f₂) := ⟨⟨z, hzf₂⟩⟩
    haveI : Nontrivial Γ(X, X.basicOpen f₂) := hnt_open _ hD₂_aff hne_D₂
    have hstd₁ : @Algebra.IsStandardSmoothOfRelativeDimension (n x₁) ℂ Γ(X, X.basicOpen f₁) _ _ (algOf (X.basicOpen f₁)) := by
      haveI : IsLocalization.Away f₁ Γ(X, X.basicOpen f₁) := (hV x₁).isLocalization_basicOpen f₁
      letI := algOf (V x₁)
      haveI := hn x₁
      letI : Algebra Γ(X, V x₁) Γ(X, X.basicOpen f₁) := (X.presheaf.map (homOfLE (X.basicOpen_le f₁)).op).hom.toAlgebra
      haveI : IsScalarTower ℂ Γ(X, V x₁) Γ(X, X.basicOpen f₁) := IsScalarTower.of_algebraMap_eq' (by
        change (isoC.hom ≫ f.appLE ⊤ (X.basicOpen f₁) le_top).hom =
          (isoC.hom ≫ f.appLE ⊤ (V x₁) le_top ≫ X.presheaf.map (homOfLE (X.basicOpen_le f₁)).op).hom
        congr 1; congr 1; exact (Scheme.Hom.appLE_map f le_top (homOfLE (X.basicOpen_le f₁)).op).symm)
      haveI : Algebra.IsStandardSmoothOfRelativeDimension 0 Γ(X, V x₁) Γ(X, X.basicOpen f₁) :=
        (RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway (R := Γ(X, V x₁)) (Rᵣ := Γ(X, X.basicOpen f₁)) f₁).toAlgebra
      exact (zero_add (n x₁)) ▸ Algebra.IsStandardSmoothOfRelativeDimension.trans (n x₁) 0 (R := ℂ) (S := Γ(X, V x₁)) (T := Γ(X, X.basicOpen f₁))
    have hstd₂ : @Algebra.IsStandardSmoothOfRelativeDimension (n x₂) ℂ Γ(X, X.basicOpen f₂) _ _ (algOf (X.basicOpen f₂)) := by
      haveI : IsLocalization.Away f₂ Γ(X, X.basicOpen f₂) := (hV x₂).isLocalization_basicOpen f₂
      letI := algOf (V x₂)
      haveI := hn x₂
      letI : Algebra Γ(X, V x₂) Γ(X, X.basicOpen f₂) := (X.presheaf.map (homOfLE (X.basicOpen_le f₂)).op).hom.toAlgebra
      haveI : IsScalarTower ℂ Γ(X, V x₂) Γ(X, X.basicOpen f₂) := IsScalarTower.of_algebraMap_eq' (by
        change (isoC.hom ≫ f.appLE ⊤ (X.basicOpen f₂) le_top).hom =
          (isoC.hom ≫ f.appLE ⊤ (V x₂) le_top ≫ X.presheaf.map (homOfLE (X.basicOpen_le f₂)).op).hom
        congr 1; congr 1; exact (Scheme.Hom.appLE_map f le_top (homOfLE (X.basicOpen_le f₂)).op).symm)
      haveI : Algebra.IsStandardSmoothOfRelativeDimension 0 Γ(X, V x₂) Γ(X, X.basicOpen f₂) :=
        (RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway (R := Γ(X, V x₂)) (Rᵣ := Γ(X, X.basicOpen f₂)) f₂).toAlgebra
      exact (zero_add (n x₂)) ▸ Algebra.IsStandardSmoothOfRelativeDimension.trans (n x₂) 0 (R := ℂ) (S := Γ(X, V x₂)) (T := Γ(X, X.basicOpen f₂))
    letI := algOf (X.basicOpen f₁)
    letI := algOf (X.basicOpen f₂)
    haveI := hstd₁; haveI := hstd₂
    haveI : Algebra.FiniteType ℂ Γ(X, X.basicOpen f₂) := by
      haveI := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (n x₂) (R := ℂ) (S := Γ(X, X.basicOpen f₂))
      infer_instance
    obtain ⟨M₂, hM₂⟩ := Ideal.exists_maximal Γ(X, X.basicOpen f₂)
    haveI := hM₂
    obtain ⟨ρ₂, hρ₂⟩ := exists_algHom_ker_eq_of_isMaximal M₂
    let y : X := hD₂_aff.fromSpec ⟨M₂, hM₂.isPrime⟩
    have hy₂ : y ∈ X.basicOpen f₂ := by
      have hmem : y ∈ Set.range hD₂_aff.fromSpec := Set.mem_range_self _
      rwa [hD₂_aff.range_fromSpec] at hmem
    have hy₁ : y ∈ X.basicOpen f₁ := hf₂sub hy₂
    let res : Γ(X, X.basicOpen f₁) →ₐ[ℂ] Γ(X, X.basicOpen f₂) :=
      { toRingHom := (X.presheaf.map (homOfLE hf₂sub).op).hom
        commutes' := fun c => by
          have heq : isoC.hom ≫ f.appLE ⊤ (X.basicOpen f₁) le_top ≫ X.presheaf.map (homOfLE hf₂sub).op =
              isoC.hom ≫ f.appLE ⊤ (X.basicOpen f₂) le_top :=
            congrArg (isoC.hom ≫ ·) (Scheme.Hom.appLE_map f le_top (homOfLE hf₂sub).op)
          exact congrArg (fun g => g c) heq }
    let M₁ : Ideal Γ(X, X.basicOpen f₁) := RingHom.ker (ρ₂.comp res)
    have hM₁_max : M₁.IsMaximal := by
      rw [Ideal.isMaximal_iff]
      refine ⟨fun h1 => by change (ρ₂.comp res) 1 = 0 at h1; simp at h1, ?_⟩
      intro I a hMI haM haI
      have hc : (ρ₂.comp res) a ≠ 0 := fun h => haM h
      let b : Γ(X, X.basicOpen f₁) := a - algebraMap ℂ _ ((ρ₂.comp res) a)
      have hbM : b ∈ M₁ := by
        change (ρ₂.comp res) (a - algebraMap ℂ _ ((ρ₂.comp res) a)) = 0
        simp [AlgHom.commutes]
      have h1 : algebraMap ℂ Γ(X, X.basicOpen f₁) ((ρ₂.comp res) a) ∈ I := by
        have := I.sub_mem haI (hMI hbM)
        simpa [b] using this
      have h2 := I.mul_mem_left (algebraMap ℂ Γ(X, X.basicOpen f₁) ((ρ₂.comp res) a)⁻¹) h1
      rwa [← map_mul, inv_mul_cancel₀ hc, map_one] at h2
    haveI := hM₁_max
    have hp₂ : (hD₂_aff.primeIdealOf ⟨y, hy₂⟩).asIdeal = M₂ := by
      have hinv : hD₂_aff.isoSpec.hom ⟨y, hy₂⟩ = ⟨M₂, hM₂.isPrime⟩ :=
        congrArg (fun g => g ⟨M₂, hM₂.isPrime⟩) hD₂_aff.isoSpec.inv_hom_id
      exact congrArg PrimeSpectrum.asIdeal hinv
    have hM₁_eq : (hD₁_aff.primeIdealOf ⟨y, hy₁⟩).asIdeal = M₁ := by
      have hcomap := IsAffineOpen.comap_primeIdealOf_appLE (f := 𝟙 X) (X.basicOpen f₁) hD₁_aff (X.basicOpen f₂) hD₂_aff hf₂sub hy₂
      have : (hD₁_aff.primeIdealOf ⟨y, hy₁⟩).asIdeal =
          ((hD₂_aff.primeIdealOf ⟨y, hy₂⟩).asIdeal).comap res.toRingHom :=
        (congrArg PrimeSpectrum.asIdeal hcomap).symm
      rw [this, hp₂, ← hρ₂]; rfl
    have hstalkDim (W : X.Opens) (hW : IsAffineOpen W) (hyW : y ∈ W) :
        ringKrullDim (Localization.AtPrime (hW.primeIdealOf ⟨y, hyW⟩).asIdeal) =
          ringKrullDim (X.presheaf.stalk y) := by
      let p : Spec Γ(X, W) := hW.primeIdealOf ⟨y, hyW⟩
      have hfy : hW.fromSpec p = y := by
        have h := congrArg (fun g => g ⟨y, hyW⟩) hW.isoSpec.hom_inv_id
        exact congrArg Subtype.val h
      haveI : IsIso (hW.fromSpec.stalkMap p) := inferInstance
      let e1 : (Spec Γ(X, W)).presheaf.stalk p ≅ CommRingCat.of (Localization.AtPrime p.asIdeal) :=
        Spec.stalkIso Γ(X, W) p
      let e2 : X.presheaf.stalk y ≅ (Spec Γ(X, W)).presheaf.stalk p :=
        (X.presheaf.stalkCongr (Inseparable.of_eq hfy.symm)).trans (asIso (hW.fromSpec.stalkMap p))
      exact (ringKrullDim_eq_of_ringEquiv (e2 ≪≫ e1).commRingCatIsoToRingEquiv).symm
    have hloc_dim_eq {A : Type} [CommRing A] {p q : Ideal A} [p.IsPrime] [q.IsPrime] (hpq : p = q) :
        ringKrullDim (Localization.AtPrime p) = ringKrullDim (Localization.AtPrime q) := by
      subst hpq; rfl
    have heq₁ : ((n x₁ : ℕ∞) : WithBot ℕ∞) = ringKrullDim (X.presheaf.stalk y) := by
      have hh : (n x₁ : ℕ∞) = M₁.height := (height_eq_of_isStandardSmooth_of_isMaximal (n x₁) M₁).symm
      rw [hh, ← IsLocalization.AtPrime.ringKrullDim_eq_height M₁ (Localization.AtPrime M₁),
        hloc_dim_eq hM₁_eq.symm]
      exact hstalkDim (X.basicOpen f₁) hD₁_aff hy₁
    have heq₂ : ((n x₂ : ℕ∞) : WithBot ℕ∞) = ringKrullDim (X.presheaf.stalk y) := by
      have hh : (n x₂ : ℕ∞) = M₂.height := (height_eq_of_isStandardSmooth_of_isMaximal (n x₂) M₂).symm
      rw [hh, ← IsLocalization.AtPrime.ringKrullDim_eq_height M₂ (Localization.AtPrime M₂),
        hloc_dim_eq hp₂.symm]
      exact hstalkDim (X.basicOpen f₂) hD₂_aff hy₂
    exact_mod_cast heq₁.trans heq₂.symm
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hn0 : n x₀ = 2 := by
    have h := topologicalKrullDim_eq_of_open_cover V (fun x => ⟨x, hxV x⟩) (n x₀)
      (fun x => by rw [← hall_eq x x₀]; exact hdim_V x)
    rw [hdim] at h
    exact_mod_cast h.symm
  refine ⟨fun x => ?_⟩
  refine ⟨⊤, htop_aff, V x, hV x, hxV x, le_top, ?_⟩
  have h1 : RingHom.IsStandardSmoothOfRelativeDimension 2 (isoC.hom ≫ f.appLE ⊤ (V x) le_top).hom := by
    change @Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ Γ(X, V x) _ _ (algOf (V x))
    rw [← hn0, ← hall_eq x x₀]; exact hn x
  have h2 := (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 2)).right
    (isoC.hom ≫ f.appLE ⊤ (V x) le_top).hom isoC.symm.commRingCatIsoToRingEquiv h1
  convert h2 using 1
  ext r; change (f.appLE ⊤ (V x) le_top).hom r = (isoC.symm.hom ≫ isoC.hom ≫ f.appLE ⊤ (V x) le_top).hom r
  rw [Iso.symm_hom, Iso.inv_hom_id_assoc]
end
end NagataSurface
/-!
Bridge 2 for `wp-nagata-biran-conjecture`:
Given an integral scheme `Z` with a closed immersion `e : Z ⟶ ℙ^N_ℂ`,
construct the twisting line bundles `O_Z(n)` (`n : ℤ`) as Cartier subsheaves
of the constant sheaf of the function field `Z.functionField`, prove:
- `O_Z(1)` is ample (`O1_isAmple`),
- `O_Z(1).pow n ≅ O_Z(n)` (`O1PowIso`),
- pullback along a closed immersion `j : C ↪ Z` gives `O_Z(1).pullback j ≅ O_C(1)`.
-/
namespace NagataTwist
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OAI.MaximalSeshadri.Geometry
open scoped AlgebraicGeometry BigOperators Classical
noncomputable section
variable [_hR2_1 : Fact OMA.R_wp_nagata_biran_conjecture_R2.H1]
private lemma inter_nonempty {Z : Scheme} [IsIntegral Z] (U V : Z.Opens)
    (hU : Nonempty U) (hV : Nonempty V) : Nonempty (U ⊓ V : Z.Opens) := by
  have h := PreirreducibleSpace.isPreirreducible_univ (X := Z) U V U.isOpen V.isOpen
    ⟨hU.some.1, trivial, hU.some.2⟩ ⟨hV.some.1, trivial, hV.some.2⟩
  obtain ⟨z, _, hzU, hzV⟩ := h
  exact ⟨⟨z, hzU, hzV⟩⟩
private lemma subsingleton_sections_of_not_nonempty {Z : Scheme} {W : Z.Opens} (hW : ¬ Nonempty W) :
    Subsingleton Γ(Z, W) := by
  have hbot : W = ⊥ := Opens.ext (by
    ext z; simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    exact fun hz => hW ⟨⟨z, hz⟩⟩)
  subst hbot
  exact (Z.sheaf.isTerminalOfEmpty.uniqueUpToIso CommRingCat.punitIsTerminal).commRingCatIsoToRingEquiv.toEquiv.subsingleton
public abbrev PGrading (N : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
noncomputable local instance {n : ℕ} : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) := MvPolynomial.gradedAlgebra
/-- The standard open chart `D_+(X k)` on `ℙ^N_ℂ`. -/
public def projChart (N : ℕ) (k : Fin (N + 1)) : (complexProjectiveSpace N).Opens :=
  Proj.basicOpen (PGrading N) (MvPolynomial.X k)
lemma isAffineOpen_projChart (N : ℕ) (k : Fin (N + 1)) :
    IsAffineOpen (projChart N k) :=
  Proj.isAffineOpen_basicOpen (PGrading N) (MvPolynomial.X k)
    (MvPolynomial.isHomogeneous_X ℂ k) Nat.zero_lt_one
lemma iSup_projChart (N : ℕ) : (⨆ k : Fin (N + 1), projChart N k) = ⊤ := by
  rw [eq_top_iff]; intro x _
  apply Opens.mem_iSup.mpr
  by_contra h
  push Not at h
  apply x.not_irrelevant_le
  intro p hp
  change HomogeneousIdeal.irrelevant (PGrading N) |> fun _ => _
  rw [show p = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) from MvPolynomial.as_sum p]
  apply Ideal.sum_mem
  intro d hd
  have hne0 : d ≠ 0 := by
    intro hd0; subst hd0
    have hc : MvPolynomial.constantCoeff p = 0 := by
      have h0 := (HomogeneousIdeal.mem_irrelevant_iff (PGrading N) p).mp hp
      change (DirectSum.decompose (PGrading N) p 0 : MvPolynomial (Fin (N + 1)) ℂ) = 0 at h0
      have hc0 : MvPolynomial.coeff 0 p = 0 := by
        have hsum := DirectSum.sum_support_decompose (PGrading N) p
        rw [← hsum, MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero; intro k _
        by_cases hk0 : k = 0
        · subst hk0; rw [h0, MvPolynomial.coeff_zero]
        · have hhom : ((DirectSum.decompose (PGrading N) p k : MvPolynomial (Fin (N + 1)) ℂ)).IsHomogeneous k :=
            (DirectSum.decompose (PGrading N) p k).2
          by_contra hnz
          have := hhom hnz
          simp at this
          exact hk0 this.symm
      rwa [MvPolynomial.constantCoeff_eq]
    exact (MvPolynomial.mem_support_iff.mp hd) (by rwa [← MvPolynomial.constantCoeff_eq])
  have hex : ∃ k : Fin (N + 1), 0 < d k := by
    by_contra hc; push Not at hc
    exact hne0 (Finsupp.ext fun k => Nat.eq_zero_of_le_zero (hc k))
  obtain ⟨k, hk⟩ := hex
  have hdvd : MvPolynomial.X k ∣ MvPolynomial.monomial d (p.coeff d) :=
    ⟨MvPolynomial.monomial (d - Finsupp.single k 1) (p.coeff d), by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
        add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hk)]⟩
  obtain ⟨q, hq⟩ := hdvd
  rw [hq]
  exact Ideal.mul_mem_right q _ (by
    have := h k
    change MvPolynomial.X k ∈ x.asHomogeneousIdeal
    by_contra hn; exact this hn)
/-- The homogeneous fraction `X_j / X_k` in `A⁰_{X_k}`. -/
public def homRatio (N : ℕ) (j k : Fin (N + 1)) :
    HomogeneousLocalization.Away (PGrading N) (MvPolynomial.X k) :=
  HomogeneousLocalization.mk
    ⟨1, ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X ℂ j⟩,
      ⟨MvPolynomial.X k, MvPolynomial.isHomogeneous_X ℂ k⟩,
      Submonoid.mem_powers _⟩
/-- The section `X_j / X_k ∈ Γ(ℙ^N_ℂ, D_+(X_k))`. -/
public def projRatio (N : ℕ) (j k : Fin (N + 1)) : Γ(complexProjectiveSpace N, projChart N k) :=
  ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k) (homRatio N j k)
lemma projChart_mul_le (N : ℕ) (j k : Fin (N + 1)) :
    Proj.basicOpen (PGrading N) (MvPolynomial.X j * MvPolynomial.X k) ≤
      projChart N j ⊓ projChart N k := by
  intro x hx
  have h := (Proj.basicOpen_mul (PGrading N) (MvPolynomial.X j) (MvPolynomial.X k)).le hx
  exact h
lemma projRatio_mul_inv (N : ℕ) (j k : Fin (N + 1)) :
    let W : (complexProjectiveSpace N).Opens := projChart N j ⊓ projChart N k
    (complexProjectiveSpace N).presheaf.map (homOfLE (inf_le_right : W ≤ projChart N k)).op (projRatio N j k) *
    (complexProjectiveSpace N).presheaf.map (homOfLE (inf_le_left : W ≤ projChart N j)).op (projRatio N k j) = 1 := by
  intro W
  apply Subtype.ext
  funext p
  apply HomogeneousLocalization.val_injective
  let p0 : ProjectiveSpectrum (PGrading N) := p.1
  haveI : p0.asHomogeneousIdeal.toIdeal.IsPrime := p0.isPrime
  have h1 := ProjectiveSpectrum.Proj.awayToSection_apply (PGrading N) (MvPolynomial.X k) (homRatio N j k)
    ⟨p0, p.2.2⟩
  have h2 := ProjectiveSpectrum.Proj.awayToSection_apply (PGrading N) (MvPolynomial.X j) (homRatio N k j)
    ⟨p0, p.2.1⟩
  have hmul : (((projRatio N j k).val ⟨p0, p.2.2⟩) * ((projRatio N k j).val ⟨p0, p.2.1⟩)).val =
      ((projRatio N j k).val ⟨p0, p.2.2⟩).val * ((projRatio N k j).val ⟨p0, p.2.1⟩).val :=
    HomogeneousLocalization.val_mul _ _
  have hone : (1 : HomogeneousLocalization.AtPrime (PGrading N) p0.asHomogeneousIdeal.toIdeal).val = 1 :=
    HomogeneousLocalization.val_one
  refine hmul.trans (Eq.trans ?_ hone.symm)
  refine (congrArg₂ (· * ·) h1 h2).trans ?_
  dsimp [homRatio, HomogeneousLocalization.val_mk]
  rw [Localization.mk_eq_mk', Localization.mk_eq_mk', IsLocalization.map_mk', IsLocalization.map_mk',
    ← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq_mul, one_mul]
  simp only [Submonoid.coe_mul, RingHom.id_apply, mul_comm (MvPolynomial.X k : MvPolynomial (Fin (N + 1)) ℂ)]
variable {Z : Scheme} [IsIntegral Z] {N : ℕ} (e : Z ⟶ complexProjectiveSpace N) [IsClosedImmersion e]
/-- Chart `U_k = e⁻¹(D_+(X_k))` on `Z`. -/
public def chart (k : Fin (N + 1)) : Z.Opens := e ⁻¹ᵁ projChart N k
omit [IsIntegral Z] in
lemma isAffineOpen_chart (k : Fin (N + 1)) : IsAffineOpen (chart e k) :=
  (isAffineOpen_projChart N k).preimage e
omit [IsIntegral Z] [IsClosedImmersion e] in
lemma iSup_chart : (⨆ k : Fin (N + 1), chart e k) = ⊤ := by
  rw [eq_top_iff]; intro z _
  have hz : e z ∈ ⨆ k : Fin (N + 1), projChart N k := by rw [iSup_projChart]; trivial
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hz
  exact Opens.mem_iSup.mpr ⟨k, hk⟩
omit [IsClosedImmersion e] in
lemma exists_generic_chart : ∃ i₀ : Fin (N + 1), genericPoint Z ∈ chart e i₀ := by
  have hz : genericPoint Z ∈ ⨆ k : Fin (N + 1), chart e k := by rw [iSup_chart]; trivial
  exact Opens.mem_iSup.mp hz
/-- Pullback of `X_j / X_k` to `Γ(Z, U_k)`. -/
public def chartRatio (j k : Fin (N + 1)) : Γ(Z, chart e k) :=
  e.appLE (projChart N k) (chart e k) le_rfl (projRatio N j k)
/-- For a fixed base chart `i₀` with `η_Z ∈ U_{i₀}`, the transition unit `r_k = germ(X_{i₀} / X_k) ∈ K(Z)ˣ`
for every nonempty chart `U_k`. -/
public def transUnit (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀)
    (k : Fin (N + 1)) (hk : Nonempty (chart e k)) : Z.functionFieldˣ := by
  letI : Nonempty (chart e k) := hk
  letI : Nonempty (chart e i₀) := ⟨⟨genericPoint Z, hi₀⟩⟩
  have hval : Z.germToFunctionField (chart e k) (chartRatio e i₀ k) *
      Z.germToFunctionField (chart e i₀) (chartRatio e k i₀) = 1 := by
    let W : Z.Opens := chart e i₀ ⊓ chart e k
    have hWne : Nonempty W :=
      inter_nonempty (chart e i₀) (chart e k) inferInstance inferInstance
    letI := hWne
    have hsub1 : W ≤ chart e k := inf_le_right
    have hsub2 : W ≤ chart e i₀ := inf_le_left
    have he1 : Z.germToFunctionField (chart e k) (chartRatio e i₀ k) =
        Z.germToFunctionField W (Z.presheaf.map (homOfLE hsub1).op (chartRatio e i₀ k)) := by
      simp [Scheme.germToFunctionField]
    have he2 : Z.germToFunctionField (chart e i₀) (chartRatio e k i₀) =
        Z.germToFunctionField W (Z.presheaf.map (homOfLE hsub2).op (chartRatio e k i₀)) := by
      simp [Scheme.germToFunctionField]
    rw [he1, he2, ← map_mul]
    have hmul : Z.presheaf.map (homOfLE hsub1).op (chartRatio e i₀ k) *
        Z.presheaf.map (homOfLE hsub2).op (chartRatio e k i₀) = 1 := by
      have hp := congrArg (e.appLE (projChart N i₀ ⊓ projChart N k) W (fun _ hx => hx))
        (projRatio_mul_inv N i₀ k)
      rw [map_mul, map_one] at hp
      have ha : e.appLE (projChart N i₀ ⊓ projChart N k) W (fun _ hx => hx)
          ((complexProjectiveSpace N).presheaf.map (homOfLE inf_le_right).op (projRatio N i₀ k)) =
          Z.presheaf.map (homOfLE hsub1).op (chartRatio e i₀ k) := by
        dsimp only [chartRatio]
        have heq := (Scheme.Hom.map_appLE e (le_rfl : W ≤ e ⁻¹ᵁ (projChart N i₀ ⊓ projChart N k)) (homOfLE (inf_le_right : projChart N i₀ ⊓ projChart N k ≤ projChart N k)).op).trans
          (Scheme.Hom.appLE_map e (le_rfl : chart e k ≤ e ⁻¹ᵁ projChart N k) (homOfLE hsub1).op).symm
        exact congrArg (fun g => g (projRatio N i₀ k)) heq
      have hb : e.appLE (projChart N i₀ ⊓ projChart N k) W (fun _ hx => hx)
          ((complexProjectiveSpace N).presheaf.map (homOfLE inf_le_left).op (projRatio N k i₀)) =
          Z.presheaf.map (homOfLE hsub2).op (chartRatio e k i₀) := by
        dsimp only [chartRatio]
        have heq := (Scheme.Hom.map_appLE e (le_rfl : W ≤ e ⁻¹ᵁ (projChart N i₀ ⊓ projChart N k)) (homOfLE (inf_le_left : projChart N i₀ ⊓ projChart N k ≤ projChart N i₀)).op).trans
          (Scheme.Hom.appLE_map e (le_rfl : chart e i₀ ≤ e ⁻¹ᵁ projChart N i₀) (homOfLE hsub2).op).symm
        exact congrArg (fun g => g (projRatio N k i₀)) heq
      rwa [ha, hb] at hp
    rw [hmul, map_one]
  exact Units.mkOfMulEqOne _ _ hval
/-- Sections of `O_Z(n)` over an open `V ⊆ Z`, realized as elements of `K(Z)`. -/
public structure TwistSec (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀)
    (n : ℤ) (V : Z.Opens) where
  val : Z.functionField
  val_eq_zero : ¬ Nonempty V → val = 0
  mem_chart : ∀ (k : Fin (N + 1)) (hk : Nonempty (V ⊓ chart e k : Z.Opens)),
    haveI : Nonempty (chart e k) := ⟨⟨hk.some.1, hk.some.2.2⟩⟩
    val * ((transUnit e i₀ hi₀ k inferInstance : Z.functionFieldˣ) : Z.functionField) ^ n ∈
      Set.range (Z.germToFunctionField (V ⊓ chart e k))
lemma TwistSec.ext {Z : Scheme} [IsIntegral Z] {N : ℕ} {e : Z ⟶ complexProjectiveSpace N}
    {i₀ : Fin (N + 1)} {hi₀ : genericPoint Z ∈ chart e i₀} {n : ℤ} {V : Z.Opens}
    {s t : TwistSec e i₀ hi₀ n V} (h : s.val = t.val) : s = t := by
  cases s; cases t; cases h; rfl
public instance (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) (n : ℤ) (V : Z.Opens) :
    AddCommGroup (TwistSec e i₀ hi₀ n V) where
  zero := ⟨0, fun _ => rfl, fun k hk => ⟨0, by simp⟩⟩
  add a b := ⟨a.val + b.val, fun h => by simp [a.val_eq_zero h, b.val_eq_zero h],
    fun k hk => by
      obtain ⟨sa, hsa⟩ := a.mem_chart k hk
      obtain ⟨sb, hsb⟩ := b.mem_chart k hk
      exact ⟨sa + sb, by rw [map_add, hsa, hsb, add_mul]⟩⟩
  neg a := ⟨-a.val, fun h => by simp [a.val_eq_zero h],
    fun k hk => by
      obtain ⟨sa, hsa⟩ := a.mem_chart k hk
      exact ⟨-sa, by rw [map_neg, hsa, neg_mul]⟩⟩
  add_assoc a b c := TwistSec.ext (add_assoc _ _ _)
  zero_add a := TwistSec.ext (zero_add _)
  add_zero a := TwistSec.ext (add_zero _)
  add_comm a b := TwistSec.ext (add_comm _ _)
  neg_add_cancel a := TwistSec.ext (neg_add_cancel _)
  sub a b := ⟨a.val - b.val, fun h => by simp [a.val_eq_zero h, b.val_eq_zero h],
    fun k hk => by
      obtain ⟨sa, hsa⟩ := a.mem_chart k hk
      obtain ⟨sb, hsb⟩ := b.mem_chart k hk
      exact ⟨sa - sb, by rw [map_sub, hsa, hsb, sub_mul]⟩⟩
  sub_eq_add_neg a b := TwistSec.ext (sub_eq_add_neg _ _)
  nsmul k a := ⟨k • a.val, fun h => by simp [a.val_eq_zero h],
    fun j hj => by
      obtain ⟨sa, hsa⟩ := a.mem_chart j hj
      exact ⟨k • sa, by rw [map_nsmul, hsa, nsmul_eq_mul, nsmul_eq_mul, mul_assoc]⟩⟩
  nsmul_zero a := TwistSec.ext (zero_nsmul _)
  nsmul_succ k a := TwistSec.ext (succ_nsmul _ _)
  zsmul k a := ⟨k • a.val, fun h => by simp [a.val_eq_zero h],
    fun j hj => by
      obtain ⟨sa, hsa⟩ := a.mem_chart j hj
      exact ⟨k • sa, by rw [map_zsmul, hsa, zsmul_eq_mul, zsmul_eq_mul, mul_assoc]⟩⟩
  zsmul_zero' a := TwistSec.ext (zero_zsmul _)
  zsmul_succ' k a := TwistSec.ext (by
    show (k.succ : ℤ) • a.val = (k : ℤ) • a.val + a.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' k a := TwistSec.ext (by
    show Int.negSucc k • a.val = -((k.succ : ℤ) • a.val)
    rw [negSucc_zsmul]; congr 1; simp [Nat.cast_succ, add_zsmul, one_zsmul, add_comm])
public instance (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) (n : ℤ) (V : Z.Opens) :
    Module Γ(Z, V) (TwistSec e i₀ hi₀ n V) where
  smul r a := ⟨if hV : Nonempty V then Z.germToFunctionField V r * a.val else 0,
    fun h => dif_neg h,
    fun k hk => by
      haveI : Nonempty V := ⟨⟨hk.some.1, hk.some.2.1⟩⟩
      obtain ⟨sa, hsa⟩ := a.mem_chart k hk
      refine ⟨Z.presheaf.map (homOfLE (inf_le_left : V ⊓ chart e k ≤ V)).op r * sa, ?_⟩
      simp only [dif_pos this, map_mul, hsa, mul_assoc]
      congr 1; simp [Scheme.germToFunctionField]⟩
  one_smul a := TwistSec.ext <| by
    change (if hV : Nonempty V then Z.germToFunctionField V 1 * a.val else 0) = a.val
    by_cases hV : Nonempty V
    · simp [hV]
    · simp [hV, a.val_eq_zero hV]
  mul_smul r s a := TwistSec.ext <| by
    change (if hV : Nonempty V then Z.germToFunctionField V (r * s) * a.val else 0) =
      (if hV : Nonempty V then Z.germToFunctionField V r *
        (if hV' : Nonempty V then Z.germToFunctionField V s * a.val else 0) else 0)
    by_cases hV : Nonempty V
    · simp [hV, map_mul, mul_assoc]
    · simp [hV]
  smul_zero r := TwistSec.ext <| by
    change (if hV : Nonempty V then Z.germToFunctionField V r * (0 : Z.functionField) else 0) = 0
    by_cases hV : Nonempty V <;> simp [hV]
  smul_add r a b := TwistSec.ext <| by
    change (if hV : Nonempty V then Z.germToFunctionField V r * (a.val + b.val) else 0) =
      (if hV : Nonempty V then Z.germToFunctionField V r * a.val else 0) +
      (if hV : Nonempty V then Z.germToFunctionField V r * b.val else 0)
    by_cases hV : Nonempty V <;> simp [hV, mul_add]
  add_smul r s a := TwistSec.ext <| by
    change (if hV : Nonempty V then Z.germToFunctionField V (r + s) * a.val else 0) =
      (if hV : Nonempty V then Z.germToFunctionField V r * a.val else 0) +
      (if hV : Nonempty V then Z.germToFunctionField V s * a.val else 0)
    by_cases hV : Nonempty V <;> simp [hV, map_add, add_mul]
  zero_smul a := TwistSec.ext <| by
    change (if hV : Nonempty V then Z.germToFunctionField V 0 * a.val else 0) = 0
    by_cases hV : Nonempty V <;> simp [hV]
public instance instModuleTwistSecObj (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀)
    (n : ℤ) (V : Z.Opensᵒᵖ) :
    Module (Z.ringCatSheaf.obj.obj V) (TwistSec e i₀ hi₀ n V.unop) :=
  show Module Γ(Z, V.unop) (TwistSec e i₀ hi₀ n V.unop) from inferInstance
/-- Presheaf of modules `O_Z(n)`. -/
public def twistPresheaf (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) (n : ℤ) :
    PresheafOfModules Z.ringCatSheaf.obj where
  obj V := ModuleCat.of (Z.ringCatSheaf.obj.obj V) (TwistSec e i₀ hi₀ n V.unop)
  map {V W} f :=
    letI : Module (Z.ringCatSheaf.obj.obj V) (TwistSec e i₀ hi₀ n W.unop) :=
      Module.compHom _ (Z.ringCatSheaf.obj.map f).hom
    ModuleCat.ofHom
      (X := ModuleCat.of (Z.ringCatSheaf.obj.obj V) (TwistSec e i₀ hi₀ n V.unop))
      (Y := (ModuleCat.restrictScalars (Z.ringCatSheaf.obj.map f).hom).obj
        (ModuleCat.of (Z.ringCatSheaf.obj.obj W) (TwistSec e i₀ hi₀ n W.unop)))
      { toFun := fun a =>
          ⟨if Nonempty W.unop then a.val else 0,
           fun h => if_neg h,
           fun k hk => by
             haveI hW : Nonempty W.unop := ⟨⟨hk.some.1, hk.some.2.1⟩⟩
             have hle : W.unop ⊓ chart e k ≤ V.unop ⊓ chart e k := inf_le_inf_right _ f.unop.le
             haveI hVk : Nonempty (V.unop ⊓ chart e k : Z.Opens) := ⟨⟨hk.some.1, hle hk.some.2⟩⟩
             obtain ⟨sa, hsa⟩ := a.mem_chart k hVk
             refine ⟨Z.presheaf.map (homOfLE hle).op sa, ?_⟩
             rw [if_pos hW]
             have heq : Z.germToFunctionField (W.unop ⊓ chart e k)
                 (Z.presheaf.map (homOfLE hle).op sa) =
                 Z.germToFunctionField (V.unop ⊓ chart e k) sa := by
               simp [Scheme.germToFunctionField]
             rw [heq, hsa]⟩
        map_add' := fun a b => TwistSec.ext <| by
          by_cases hW : Nonempty W.unop
          · simp only [if_pos hW]; rfl
          · simp only [if_neg hW]; exact (add_zero _).symm
        map_smul' := fun r a => TwistSec.ext <| by
          by_cases hW : Nonempty W.unop
          · have hV : Nonempty V.unop := ⟨⟨hW.some.1, f.unop.le hW.some.2⟩⟩
            letI := hW
            letI := hV
            show (if Nonempty W.unop then (if h : Nonempty V.unop then Z.germToFunctionField V.unop r * a.val else 0) else 0) =
              (if h : Nonempty W.unop then Z.germToFunctionField W.unop (Z.presheaf.map f r) *
                (if Nonempty W.unop then a.val else 0) else 0)
            simp only [if_pos hW, dif_pos hW, dif_pos hV]
            congr 1
            change Z.presheaf.germ V.unop (genericPoint Z) _ r =
              Z.presheaf.germ W.unop (genericPoint Z) _ (Z.presheaf.map f r)
            exact (TopCat.Presheaf.germ_res_apply Z.presheaf f.unop (genericPoint Z) _ r).symm
          · show (if Nonempty W.unop then _ else 0) =
              (if h : Nonempty W.unop then _ else 0)
            simp only [if_neg hW, dif_neg hW] }
  map_id V := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; apply TwistSec.ext
    change (if Nonempty V.unop then a.val else 0) = a.val
    by_cases hV : Nonempty V.unop
    · simp [hV]
    · simp [hV, a.val_eq_zero hV]
  map_comp {V₁ V₂ V₃} f g := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; apply TwistSec.ext
    dsimp only
    show (if Nonempty V₃.unop then a.val else 0) =
      if Nonempty V₃.unop then (if Nonempty V₂.unop then a.val else 0) else 0
    by_cases hW : Nonempty V₃.unop
    · have hV : Nonempty V₂.unop := ⟨⟨hW.some.1, g.unop.le hW.some.2⟩⟩
      simp [hW, hV]
    · simp [hW]
lemma twistPresheaf_isSheaf (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) (n : ℤ) :
    Presheaf.IsSheaf (Opens.grothendieckTopology Z) (twistPresheaf e i₀ hi₀ n).presheaf := by
  let F := (twistPresheaf e i₀ hi₀ n).presheaf
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing F).mpr ?_
  intro ι U sf hcompat
  let V : Z.Opens := ⨆ α : ι, U α
  by_cases hV : Nonempty V
  · have hex_α : ∃ α₀ : ι, Nonempty (U α₀) := by
      obtain ⟨z, hz⟩ := hV
      obtain ⟨α₀, hα₀⟩ := Opens.mem_iSup.mp hz
      exact ⟨α₀, ⟨⟨z, hα₀⟩⟩⟩
    obtain ⟨α₀, hα₀⟩ := hex_α
    let a₀ : Z.functionField := (sf α₀).val
    have hagree (α : ι) (hα : Nonempty (U α)) : (sf α).val = a₀ := by
      have hne : Nonempty (U α ⊓ U α₀ : Z.Opens) :=
        inter_nonempty (U α) (U α₀) hα hα₀
      have hc := hcompat α α₀
      have hv := congrArg TwistSec.val hc
      change (if Nonempty (U α ⊓ U α₀ : Z.Opens) then (sf α).val else 0) =
        (if Nonempty (U α ⊓ U α₀ : Z.Opens) then (sf α₀).val else 0) at hv
      simpa [hne] using hv
    have hmem (k : Fin (N + 1)) (hk : Nonempty (V ⊓ chart e k : Z.Opens)) :
        haveI : Nonempty (chart e k) := ⟨⟨hk.some.1, hk.some.2.2⟩⟩
        a₀ * ((transUnit e i₀ hi₀ k inferInstance : Z.functionFieldˣ) : Z.functionField) ^ n ∈
          Set.range (Z.germToFunctionField (V ⊓ chart e k)) := by
      letI : Nonempty (chart e k) := ⟨⟨hk.some.1, hk.some.2.2⟩⟩
      let uval : Z.functionField := ((transUnit e i₀ hi₀ k inferInstance : Z.functionFieldˣ) : Z.functionField) ^ n
      have hcov : (⨆ α : ι, U α ⊓ chart e k) = V ⊓ chart e k := by
        dsimp [V]; rw [iSup_inf_eq]
      let W (α : ι) : Z.Opens := U α ⊓ chart e k
      have hex_t (α : ι) : ∃ t : Γ(Z, W α),
          ∀ hW : Nonempty (W α),
            letI := hW
            Z.germToFunctionField (W α) t = a₀ * uval := by
        by_cases hW : Nonempty (W α)
        · have hα : Nonempty (U α) := ⟨⟨hW.some.1, hW.some.2.1⟩⟩
          obtain ⟨t, ht⟩ := (sf α).mem_chart k hW
          exact ⟨t, fun _ => by rw [ht, hagree α hα]⟩
        · exact ⟨0, fun h => absurd h hW⟩
      choose t ht using hex_t
      have htc : TopCat.Presheaf.IsCompatible Z.presheaf W t := by
        intro α β
        by_cases hWab : Nonempty (W α ⊓ W β : Z.Opens)
        · letI := hWab
          have hWa : Nonempty (W α) := ⟨⟨hWab.some.1, hWab.some.2.1⟩⟩
          have hWb : Nonempty (W β) := ⟨⟨hWab.some.1, hWab.some.2.2⟩⟩
          letI := hWa
          letI := hWb
          apply Z.germToFunctionField_injective (W α ⊓ W β)
          have h1 : Z.germToFunctionField (W α ⊓ W β)
              (Z.presheaf.map (Opens.infLELeft (W α) (W β)).op (t α)) =
              Z.germToFunctionField (W α) (t α) := by simp [Scheme.germToFunctionField]
          have h2 : Z.germToFunctionField (W α ⊓ W β)
              (Z.presheaf.map (Opens.infLERight (W α) (W β)).op (t β)) =
              Z.germToFunctionField (W β) (t β) := by simp [Scheme.germToFunctionField]
          rw [h1, h2, ht α hWa, ht β hWb]
        · haveI : Subsingleton Γ(Z, W α ⊓ W β) :=
            subsingleton_sections_of_not_nonempty hWab
          exact Subsingleton.elim _ _
      obtain ⟨g, hg, _⟩ := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing Z.presheaf).mp Z.sheaf.property W t htc
      refine ⟨Z.presheaf.map (eqToHom hcov.symm).op g, ?_⟩
      obtain ⟨z, hzV, hzk⟩ := hk
      obtain ⟨β, hβ⟩ := Opens.mem_iSup.mp hzV
      have hWβ : Nonempty (W β) := ⟨⟨z, hβ, hzk⟩⟩
      letI := hWβ
      letI : Nonempty (V ⊓ chart e k : Z.Opens) := ⟨⟨z, hzV, hzk⟩⟩
      have hres := hg β
      have hgen_mem (U₀ : Z.Opens) [Nonempty U₀] : genericPoint Z ∈ U₀ := by
        have hspec : IsGenericPoint (genericPoint Z) Set.univ := genericPoint_spec Z
        have hne : (Set.univ ∩ (U₀ : Set Z)).Nonempty :=
          ⟨(inferInstance : Nonempty U₀).some.1, trivial, (inferInstance : Nonempty U₀).some.2⟩
        exact (hspec.mem_open_set_iff U₀.isOpen).mpr hne
      calc Z.germToFunctionField (V ⊓ chart e k) (Z.presheaf.map (eqToHom hcov.symm).op g)
          = Z.germToFunctionField (W β)
              (Z.presheaf.map (Opens.leSupr W β).op g) := by
            have h1 := TopCat.Presheaf.germ_res_apply Z.presheaf (eqToHom hcov.symm) (genericPoint Z)
              (hgen_mem (V ⊓ chart e k)) g
            have h2 := TopCat.Presheaf.germ_res_apply Z.presheaf (Opens.leSupr W β) (genericPoint Z)
              (hgen_mem (W β)) g
            exact h1.trans h2.symm
        _ = Z.germToFunctionField (W β) (t β) := by rw [hres]
        _ = a₀ * uval := ht β hWβ
    let s : TwistSec e i₀ hi₀ n V := ⟨a₀, fun h => absurd hV h, hmem⟩
    refine ⟨s, fun α => TwistSec.ext ?_, fun s' hs' => TwistSec.ext ?_⟩
    · change (if Nonempty (U α) then a₀ else 0) = (sf α).val
      by_cases hα : Nonempty (U α)
      · rw [if_pos hα, hagree α hα]
      · rw [if_neg hα, (sf α).val_eq_zero hα]
    · have h0 := congrArg TwistSec.val (hs' α₀)
      change (if Nonempty (U α₀) then s'.val else 0) = a₀ at h0
      simpa [hα₀] using h0
  · refine ⟨0, fun α => TwistSec.ext ?_, fun s' _ => TwistSec.ext ?_⟩
    · have hα : ¬ Nonempty (U α) := fun h => hV ⟨⟨h.some.1, Opens.mem_iSup.mpr ⟨α, h.some.2⟩⟩⟩
      change (if Nonempty (U α) then (0 : Z.functionField) else 0) = (sf α).val
      simp [(sf α).val_eq_zero hα]
    · exact s'.val_eq_zero hV
/-- The twisting line bundle sheaf `O_Z(n)` on `Z`. -/
public def twistSheaf (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) (n : ℤ) : Z.Modules :=
  ⟨twistPresheaf e i₀ hi₀ n, twistPresheaf_isSheaf e i₀ hi₀ n⟩
/-- Helper: `germ(X_j / X_k) = (u_j)⁻¹ * u_k` in `K(Z)`. -/
lemma chartRatio_germ_eq (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀)
    (j k : Fin (N + 1)) (hj : Nonempty (chart e j)) (hk : Nonempty (chart e k)) :
    letI : Nonempty (chart e k) := hk
    Z.germToFunctionField (chart e k) (chartRatio e j k) =
      ((transUnit e i₀ hi₀ j hj : Z.functionFieldˣ)⁻¹ : Z.functionField) *
      ((transUnit e i₀ hi₀ k hk : Z.functionFieldˣ) : Z.functionField) := by
  letI : Nonempty (chart e i₀) := ⟨⟨genericPoint Z, hi₀⟩⟩
  letI : Nonempty (chart e j) := hj
  letI : Nonempty (chart e k) := hk
  have h1 : (transUnit e i₀ hi₀ j hj : Z.functionField) *
      Z.germToFunctionField (chart e k) (chartRatio e j k) =
      (transUnit e i₀ hi₀ k hk : Z.functionField) := by
    let W : Z.Opens := chart e i₀ ⊓ chart e j ⊓ chart e k
    have hW12 : Nonempty (chart e i₀ ⊓ chart e j : Z.Opens) :=
      inter_nonempty (chart e i₀) (chart e j) inferInstance inferInstance
    have hW : Nonempty W :=
      inter_nonempty (chart e i₀ ⊓ chart e j) (chart e k) hW12 inferInstance
    letI := hW
    have h_l1 : (transUnit e i₀ hi₀ j hj : Z.functionField) =
        Z.germToFunctionField W (Z.presheaf.map (homOfLE (inf_le_left.trans inf_le_right : W ≤ chart e j)).op (chartRatio e i₀ j)) :=
      (TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE (inf_le_left.trans inf_le_right)) (genericPoint Z) _ _).symm
    have h_l2 : Z.germToFunctionField (chart e k) (chartRatio e j k) =
        Z.germToFunctionField W (Z.presheaf.map (homOfLE (inf_le_right : W ≤ chart e k)).op (chartRatio e j k)) :=
      (TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE inf_le_right) (genericPoint Z) _ _).symm
    have h_r : (transUnit e i₀ hi₀ k hk : Z.functionField) =
        Z.germToFunctionField W (Z.presheaf.map (homOfLE (inf_le_right : W ≤ chart e k)).op (chartRatio e i₀ k)) :=
      (TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE inf_le_right) (genericPoint Z) _ _).symm
    rw [h_l1, h_l2, h_r, ← map_mul]
    congr 1
    let WP : (complexProjectiveSpace N).Opens := projChart N i₀ ⊓ projChart N j ⊓ projChart N k
    have hp : (complexProjectiveSpace N).presheaf.map (homOfLE (inf_le_left.trans inf_le_right : WP ≤ projChart N j)).op (projRatio N i₀ j) *
        (complexProjectiveSpace N).presheaf.map (homOfLE (inf_le_right : WP ≤ projChart N k)).op (projRatio N j k) =
        (complexProjectiveSpace N).presheaf.map (homOfLE (inf_le_right : WP ≤ projChart N k)).op (projRatio N i₀ k) := by
      apply Subtype.ext; funext p; apply HomogeneousLocalization.val_injective
      let p0 : ProjectiveSpectrum (PGrading N) := p.1
      haveI : p0.asHomogeneousIdeal.toIdeal.IsPrime := p0.isPrime
      have h1 := ProjectiveSpectrum.Proj.awayToSection_apply (PGrading N) (MvPolynomial.X j) (homRatio N i₀ j)
        ⟨p0, p.2.1.2⟩
      have h2 := ProjectiveSpectrum.Proj.awayToSection_apply (PGrading N) (MvPolynomial.X k) (homRatio N j k)
        ⟨p0, p.2.2⟩
      have h3 := ProjectiveSpectrum.Proj.awayToSection_apply (PGrading N) (MvPolynomial.X k) (homRatio N i₀ k)
        ⟨p0, p.2.2⟩
      refine (HomogeneousLocalization.val_mul _ _).trans ?_
      refine (congrArg₂ (· * ·) h1 h2).trans (Eq.trans ?_ h3.symm)
      dsimp only [homRatio, HomogeneousLocalization.val_mk]
      simp only [Localization.mk_eq_mk', IsLocalization.map_mk', ← IsLocalization.mk'_mul,
        RingHom.id_apply]
      rw [IsLocalization.mk'_eq_iff_eq_mul]
      change algebraMap (MvPolynomial (Fin (N + 1)) ℂ)
          (Localization p0.asHomogeneousIdeal.toIdeal.primeCompl)
          (MvPolynomial.X i₀ * MvPolynomial.X j) =
        IsLocalization.mk' (Localization p0.asHomogeneousIdeal.toIdeal.primeCompl)
          (MvPolynomial.X i₀) ⟨MvPolynomial.X k, p.2.2⟩ *
          algebraMap (MvPolynomial (Fin (N + 1)) ℂ)
            (Localization p0.asHomogeneousIdeal.toIdeal.primeCompl)
            (MvPolynomial.X j * MvPolynomial.X k)
      have hcomm : algebraMap (MvPolynomial (Fin (N + 1)) ℂ)
          (Localization p0.asHomogeneousIdeal.toIdeal.primeCompl)
          (MvPolynomial.X j * MvPolynomial.X k) =
          algebraMap (MvPolynomial (Fin (N + 1)) ℂ)
            (Localization p0.asHomogeneousIdeal.toIdeal.primeCompl)
            (MvPolynomial.X k) *
          algebraMap (MvPolynomial (Fin (N + 1)) ℂ)
            (Localization p0.asHomogeneousIdeal.toIdeal.primeCompl)
            (MvPolynomial.X j) := by
        rw [← map_mul, mul_comm]
      rw [hcomm, ← mul_assoc, IsLocalization.mk'_spec, ← map_mul]
    have he := congrArg (e.appLE WP W (fun _ hx => hx)) hp
    have hmap (U₁ U₂ : (complexProjectiveSpace N).Opens) (hU : U₁ ≤ U₂) (V₁ : Z.Opens)
        (hV : V₁ ≤ e ⁻¹ᵁ U₁) (hV' : V₁ ≤ e ⁻¹ᵁ U₂) (s : Γ(complexProjectiveSpace N, U₂)) :
        e.appLE U₁ V₁ hV ((complexProjectiveSpace N).presheaf.map (homOfLE hU).op s) =
        Z.presheaf.map (homOfLE (by intro z hz; exact hV' hz : V₁ ≤ e ⁻¹ᵁ U₂)).op
          (e.appLE U₂ (e ⁻¹ᵁ U₂) le_rfl s) :=
      congrArg (fun g => g s)
        ((Scheme.Hom.map_appLE e hV (homOfLE hU).op).trans
          (Scheme.Hom.appLE_map e (le_rfl : e ⁻¹ᵁ U₂ ≤ e ⁻¹ᵁ U₂) (homOfLE (fun _ hz => hV' hz)).op).symm)
    rw [map_mul, hmap WP (projChart N j) (inf_le_left.trans inf_le_right) W (fun _ hx => hx) (fun _ hx => hx.1.2),
      hmap WP (projChart N k) inf_le_right W (fun _ hx => hx) (fun _ hx => hx.2),
      hmap WP (projChart N k) inf_le_right W (fun _ hx => hx) (fun _ hx => hx.2)] at he
    exact he
  have hinv : ((transUnit e i₀ hi₀ j hj : Z.functionFieldˣ)⁻¹ : Z.functionField) *
      (transUnit e i₀ hi₀ j hj : Z.functionField) = 1 :=
    inv_mul_cancel₀ (Units.ne_zero (transUnit e i₀ hi₀ j hj))
  calc Z.germToFunctionField (chart e k) (chartRatio e j k)
      = 1 * Z.germToFunctionField (chart e k) (chartRatio e j k) := (one_mul _).symm
    _ = ((transUnit e i₀ hi₀ j hj : Z.functionFieldˣ)⁻¹ : Z.functionField) *
          ((transUnit e i₀ hi₀ j hj : Z.functionField) *
            Z.germToFunctionField (chart e k) (chartRatio e j k)) := by rw [← hinv, mul_assoc]
    _ = _ := by rw [h1]
/-- `chartRatio j k` restricted to `U j ⊓ U k` is a unit with inverse `chartRatio k j`. -/
public def chartRatioUnit (j k : Fin (N + 1)) : Γ(Z, chart e j ⊓ chart e k)ˣ := by
  let W : Z.Opens := chart e j ⊓ chart e k
  let r1 : Γ(Z, W) := Z.presheaf.map (homOfLE (inf_le_right : W ≤ chart e k)).op (chartRatio e j k)
  let r2 : Γ(Z, W) := Z.presheaf.map (homOfLE (inf_le_left : W ≤ chart e j)).op (chartRatio e k j)
  have hmul : r1 * r2 = 1 := by
    have hp := congrArg (e.appLE (projChart N j ⊓ projChart N k) W (fun _ hx => hx))
      (projRatio_mul_inv N j k)
    rw [map_mul, map_one] at hp
    have ha : e.appLE (projChart N j ⊓ projChart N k) W (fun _ hx => hx)
        ((complexProjectiveSpace N).presheaf.map (homOfLE inf_le_right).op (projRatio N j k)) = r1 :=
      congrArg (fun g => g (projRatio N j k))
        ((Scheme.Hom.map_appLE e (le_rfl : W ≤ e ⁻¹ᵁ (projChart N j ⊓ projChart N k)) (homOfLE (inf_le_right : projChart N j ⊓ projChart N k ≤ projChart N k)).op).trans
          (Scheme.Hom.appLE_map e (le_rfl : chart e k ≤ e ⁻¹ᵁ projChart N k) (homOfLE (inf_le_right : W ≤ chart e k)).op).symm)
    have hb : e.appLE (projChart N j ⊓ projChart N k) W (fun _ hx => hx)
        ((complexProjectiveSpace N).presheaf.map (homOfLE inf_le_left).op (projRatio N k j)) = r2 :=
      congrArg (fun g => g (projRatio N k j))
        ((Scheme.Hom.map_appLE e (le_rfl : W ≤ e ⁻¹ᵁ (projChart N j ⊓ projChart N k)) (homOfLE (inf_le_left : projChart N j ⊓ projChart N k ≤ projChart N j)).op).trans
          (Scheme.Hom.appLE_map e (le_rfl : chart e j ≤ e ⁻¹ᵁ projChart N j) (homOfLE (inf_le_left : W ≤ chart e j)).op).symm)
    rw [ha, hb] at hp; exact hp
  exact Units.mkOfMulEqOne r1 r2 hmul
/-- Local trivialization `O_Z(n)|_{U_j} ≅ 𝒪_{U_j}` on every nonempty chart `U_j`. -/
public def twistFrame (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) (n : ℤ)
    (j : Fin (N + 1)) (hj : Nonempty (chart e j)) :
    (twistSheaf e i₀ hi₀ n).restrict (chart e j).ι ≅
      SheafOfModules.unit (chart e j).toScheme.ringCatSheaf := by
  let Uj := chart e j
  let uj : Z.functionFieldˣ := transUnit e i₀ hi₀ j hj
  let toFun (V : Uj.toScheme.Opens) (a : TwistSec e i₀ hi₀ n (Uj.ι ''ᵁ V)) : Γ(Z, Uj.ι ''ᵁ V) :=
    if hV : Nonempty V then
      have hW : Nonempty (Uj.ι ''ᵁ V : Z.Opens) := ⟨⟨(Uj.ι hV.some.1), ⟨hV.some.1, hV.some.2, rfl⟩⟩⟩
      have hsub : Uj.ι ''ᵁ V ≤ Uj := by rintro _ ⟨x, _, rfl⟩; exact x.2
      have heq : (Uj.ι ''ᵁ V) ⊓ Uj = Uj.ι ''ᵁ V := inf_eq_left.mpr hsub
      have hmem := a.mem_chart j (heq.symm ▸ hW)
      Z.presheaf.map (eqToHom heq.symm).op hmem.choose
    else 0
  have htoFun_germ (V : Uj.toScheme.Opens) (a : TwistSec e i₀ hi₀ n (Uj.ι ''ᵁ V))
      (hV : Nonempty V) :
      haveI : Nonempty (Uj.ι ''ᵁ V : Z.Opens) := ⟨⟨(Uj.ι hV.some.1), ⟨hV.some.1, hV.some.2, rfl⟩⟩⟩
      Z.germToFunctionField (Uj.ι ''ᵁ V) (toFun V a) = a.val * ((uj ^ n : Z.functionFieldˣ) : Z.functionField) := by
    haveI hW : Nonempty (Uj.ι ''ᵁ V : Z.Opens) := ⟨⟨(Uj.ι hV.some.1), ⟨hV.some.1, hV.some.2, rfl⟩⟩⟩
    have hsub : Uj.ι ''ᵁ V ≤ Uj := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have heq : (Uj.ι ''ᵁ V) ⊓ Uj = Uj.ι ''ᵁ V := inf_eq_left.mpr hsub
    dsimp only [toFun]; rw [dif_pos hV]
    have hmem := a.mem_chart j (heq.symm ▸ hW)
    have hspec := hmem.choose_spec
    haveI : Nonempty ((Uj.ι ''ᵁ V) ⊓ Uj : Z.Opens) := heq.symm ▸ hW
    have hg : Z.germToFunctionField (Uj.ι ''ᵁ V) (Z.presheaf.map (eqToHom heq.symm).op hmem.choose) =
        Z.germToFunctionField ((Uj.ι ''ᵁ V) ⊓ Uj) hmem.choose := by
      exact TopCat.Presheaf.germ_res_apply Z.presheaf (eqToHom heq.symm) (genericPoint Z) _ hmem.choose
    simpa [Units.val_zpow_eq_zpow_val] using hg.trans hspec
  let invFun (V : Uj.toScheme.Opens) (t : Γ(Z, Uj.ι ''ᵁ V)) : TwistSec e i₀ hi₀ n (Uj.ι ''ᵁ V) :=
    if hV : Nonempty V then
      letI : Nonempty (Uj.ι ''ᵁ V : Z.Opens) := ⟨⟨(Uj.ι hV.some.1), ⟨hV.some.1, hV.some.2, rfl⟩⟩⟩
      ⟨Z.germToFunctionField (Uj.ι ''ᵁ V) t * ((uj ^ (-n) : Z.functionFieldˣ) : Z.functionField),
       fun h => absurd ‹_› h,
       fun k hk => by
         haveI hk' : Nonempty (chart e k) := ⟨⟨hk.some.1, hk.some.2.2⟩⟩
         let W : Z.Opens := (Uj.ι ''ᵁ V) ⊓ chart e k
         have hsub_jk : W ≤ chart e j ⊓ chart e k :=
           inf_le_inf_right _ (by rintro _ ⟨x, _, rfl⟩; exact x.2)
         let rU : Γ(Z, W)ˣ := Units.map (Z.presheaf.map (homOfLE hsub_jk).op).hom.toMonoidHom (chartRatioUnit e j k)
         refine ⟨Z.presheaf.map (homOfLE (inf_le_left : W ≤ Uj.ι ''ᵁ V)).op t *
             ((rU ^ n : Γ(Z, W)ˣ) : Γ(Z, W)), ?_⟩
         letI : Nonempty W := hk
         have hg_t : Z.germToFunctionField W
             (Z.presheaf.map (homOfLE (inf_le_left : W ≤ Uj.ι ''ᵁ V)).op t) =
             Z.germToFunctionField (Uj.ι ''ᵁ V) t := by simp [Scheme.germToFunctionField]
         have hg_r : Z.germToFunctionField W (rU : Γ(Z, W)) =
             ((uj⁻¹ * transUnit e i₀ hi₀ k hk' : Z.functionFieldˣ) : Z.functionField) := by
           have h0 : Z.germToFunctionField W (rU : Γ(Z, W)) =
               Z.germToFunctionField (chart e k) (chartRatio e j k) := by
             simp [rU, chartRatioUnit, Scheme.germToFunctionField]
           rw [h0, Units.val_mul, Units.val_inv_eq_inv_val]
           exact chartRatio_germ_eq e i₀ hi₀ j k hj hk'
         have hru_eq : Units.map (Z.germToFunctionField W).hom.toMonoidHom rU =
             uj⁻¹ * transUnit e i₀ hi₀ k hk' := Units.ext hg_r
         have hg_rn : Z.germToFunctionField W ((rU ^ n : Γ(Z, W)ˣ) : Γ(Z, W)) =
             (((uj⁻¹ * transUnit e i₀ hi₀ k hk') ^ n : Z.functionFieldˣ) : Z.functionField) := by
           have hm := congrArg Units.val (map_zpow (Units.map (Z.germToFunctionField W).hom.toMonoidHom) rU n)
           rw [hru_eq] at hm
           exact hm
         rw [map_mul, hg_t, hg_rn, mul_assoc]
         congr 1
         rw [mul_zpow, inv_zpow, ← zpow_neg, Units.val_mul, Units.val_zpow_eq_zpow_val,
           Units.val_zpow_eq_zpow_val]⟩
    else 0
  have hto_inv (V : Uj.toScheme.Opens) (t : Γ(Z, Uj.ι ''ᵁ V)) : toFun V (invFun V t) = t := by
    by_cases hV : Nonempty V
    · haveI hW : Nonempty (Uj.ι ''ᵁ V : Z.Opens) := ⟨⟨(Uj.ι hV.some.1), ⟨hV.some.1, hV.some.2, rfl⟩⟩⟩
      apply Z.germToFunctionField_injective (Uj.ι ''ᵁ V)
      rw [htoFun_germ V _ hV]
      dsimp only [invFun]; rw [dif_pos hV]
      rw [mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one]
    · have hW : ¬ Nonempty (Uj.ι ''ᵁ V : Z.Opens) := by
        rintro ⟨_, x, hx, _⟩; exact hV ⟨⟨x, hx⟩⟩
      haveI : Subsingleton Γ(Z, Uj.ι ''ᵁ V) := subsingleton_sections_of_not_nonempty hW
      exact Subsingleton.elim _ _
  have hinv_to (V : Uj.toScheme.Opens) (a : TwistSec e i₀ hi₀ n (Uj.ι ''ᵁ V)) : invFun V (toFun V a) = a := by
    apply TwistSec.ext
    by_cases hV : Nonempty V
    · haveI hW : Nonempty (Uj.ι ''ᵁ V : Z.Opens) := ⟨⟨(Uj.ι hV.some.1), ⟨hV.some.1, hV.some.2, rfl⟩⟩⟩
      have h1 := htoFun_germ V a hV
      have hinv_val : (invFun V (toFun V a)).val =
          Z.germToFunctionField (Uj.ι ''ᵁ V) (toFun V a) *
            ((uj ^ (-n) : Z.functionFieldˣ) : Z.functionField) := by
        dsimp only [invFun]; rw [dif_pos hV]
      rw [hinv_val, h1, mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one, mul_one]
    · have hW : ¬ Nonempty (Uj.ι ''ᵁ V : Z.Opens) := by
        rintro ⟨_, x, hx, _⟩; exact hV ⟨⟨x, hx⟩⟩
      dsimp only [invFun]; rw [dif_neg hV]; exact (a.val_eq_zero hW).symm
  have hto_add (V : Uj.toScheme.Opens) (a b : TwistSec e i₀ hi₀ n (Uj.ι ''ᵁ V)) :
      toFun V (a + b) = toFun V a + toFun V b := by
    by_cases hV : Nonempty V
    · haveI hW : Nonempty (Uj.ι ''ᵁ V : Z.Opens) := ⟨⟨(Uj.ι hV.some.1), ⟨hV.some.1, hV.some.2, rfl⟩⟩⟩
      apply Z.germToFunctionField_injective (Uj.ι ''ᵁ V)
      rw [map_add, htoFun_germ V _ hV, htoFun_germ V a hV, htoFun_germ V b hV]
      change (a.val + b.val) * _ = _; ring
    · have hW : ¬ Nonempty (Uj.ι ''ᵁ V : Z.Opens) := by
        rintro ⟨_, x, hx, _⟩; exact hV ⟨⟨x, hx⟩⟩
      haveI : Subsingleton Γ(Z, Uj.ι ''ᵁ V) := subsingleton_sections_of_not_nonempty hW
      exact Subsingleton.elim _ _
  have hto_smul (V : Uj.toScheme.Opens) (r : Γ(Z, Uj.ι ''ᵁ V)) (a : TwistSec e i₀ hi₀ n (Uj.ι ''ᵁ V)) :
      toFun V (r • a) = r * toFun V a := by
    by_cases hV : Nonempty V
    · haveI hW : Nonempty (Uj.ι ''ᵁ V : Z.Opens) := ⟨⟨(Uj.ι hV.some.1), ⟨hV.some.1, hV.some.2, rfl⟩⟩⟩
      apply Z.germToFunctionField_injective (Uj.ι ''ᵁ V)
      rw [map_mul, htoFun_germ V _ hV, htoFun_germ V a hV]
      change (if h : Nonempty (Uj.ι ''ᵁ V : Z.Opens) then Z.germToFunctionField _ r * a.val else 0) * _ = _
      rw [dif_pos hW, mul_assoc]
    · have hW : ¬ Nonempty (Uj.ι ''ᵁ V : Z.Opens) := by
        rintro ⟨_, x, hx, _⟩; exact hV ⟨⟨x, hx⟩⟩
      haveI : Subsingleton Γ(Z, Uj.ι ''ᵁ V) := subsingleton_sections_of_not_nonempty hW
      exact Subsingleton.elim _ _
  have hhom_nat {V W : Uj.toScheme.Opens} (f : W ⟶ V) (a : TwistSec e i₀ hi₀ n (Uj.ι ''ᵁ V)) :
      toFun W ((twistPresheaf e i₀ hi₀ n).map (homOfLE (Set.image_mono f.le)).op a) =
        Z.presheaf.map (homOfLE (Set.image_mono f.le)).op (toFun V a) := by
    by_cases hW : Nonempty W
    · haveI hV : Nonempty V := ⟨⟨hW.some.1, f.le hW.some.2⟩⟩
      haveI hWI : Nonempty (Uj.ι ''ᵁ W : Z.Opens) := ⟨⟨Uj.ι hW.some.1, ⟨hW.some.1, hW.some.2, rfl⟩⟩⟩
      haveI hVI : Nonempty (Uj.ι ''ᵁ V : Z.Opens) := ⟨⟨Uj.ι hV.some.1, ⟨hV.some.1, hV.some.2, rfl⟩⟩⟩
      apply Z.germToFunctionField_injective (Uj.ι ''ᵁ W)
      let a' : TwistSec e i₀ hi₀ n (Uj.ι ''ᵁ W) :=
        (twistPresheaf e i₀ hi₀ n).map (homOfLE (Set.image_mono f.le)).op a
      change Z.germToFunctionField (Uj.ι ''ᵁ W) (toFun W a') = _
      rw [htoFun_germ W a' hW]
      have hres : Z.germToFunctionField (Uj.ι ''ᵁ W)
          (Z.presheaf.map (homOfLE (show Uj.ι ''ᵁ W ≤ Uj.ι ''ᵁ V from Set.image_mono f.le)).op (toFun V a)) =
          Z.germToFunctionField (Uj.ι ''ᵁ V) (toFun V a) :=
        TopCat.Presheaf.germ_res_apply Z.presheaf
          (homOfLE (show Uj.ι ''ᵁ W ≤ Uj.ι ''ᵁ V from Set.image_mono f.le))
          (genericPoint Z)
          ((genericPoint_spec Z).mem_open_set_iff (Uj.ι ''ᵁ W).isOpen |>.mpr
            ⟨hWI.some.1, trivial, hWI.some.2⟩) (toFun V a)
      have hV_g := htoFun_germ V a hV
      have ha_val : a'.val = a.val := by
        change (if Nonempty (Uj.ι ''ᵁ W : Z.Opens) then a.val else 0) = a.val
        rw [if_pos hWI]
      exact (congrArg (· * ((uj ^ n : Z.functionFieldˣ) : Z.functionField)) ha_val).trans
        (hV_g.symm.trans hres.symm)
    · have hWI : ¬ Nonempty (Uj.ι ''ᵁ W : Z.Opens) := by
        rintro ⟨_, x, hx, _⟩; exact hW ⟨⟨x, hx⟩⟩
      haveI : Subsingleton Γ(Z, Uj.ι ''ᵁ W) := subsingleton_sections_of_not_nonempty hWI
      exact Subsingleton.elim _ _
  refine {
    hom := ⟨{
      app := fun V => ModuleCat.ofHom
        (X := ((twistSheaf e i₀ hi₀ n).restrict Uj.ι).val.obj V)
        (Y := (SheafOfModules.unit Uj.toScheme.ringCatSheaf).val.obj V)
        { toFun := fun a => (Uj.ι.appIso V.unop).hom (toFun V.unop a)
          map_add' := fun a b => by
            change (Uj.ι.appIso V.unop).hom (toFun V.unop (a + b)) = _
            exact (congrArg (Uj.ι.appIso V.unop).hom (hto_add V.unop a b)).trans (map_add _ _ _)
          map_smul' := fun r a => by
            let r' : Γ(Z, Uj.ι ''ᵁ V.unop) := (Uj.ι.appIso V.unop).inv r
            have hs := hto_smul V.unop r' a
            have hr' : (Uj.ι.appIso V.unop).hom r' = r := (Uj.ι.appIso V.unop).inv_hom_id_apply r
            exact (congrArg (Uj.ι.appIso V.unop).hom hs).trans
              ((map_mul (Uj.ι.appIso V.unop).hom.hom r' (toFun V.unop a)).trans
                (congrArg (· * (Uj.ι.appIso V.unop).hom (toFun V.unop a)) hr')) }
      naturality := fun {V W} f => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
        apply (ConcreteCategory.bijective_of_isIso (Uj.ι.appIso W.unop).inv).1
        change (Uj.ι.appIso W.unop).inv ((Uj.ι.appIso W.unop).hom (toFun W.unop _)) =
          (Uj.ι.appIso W.unop).inv (Uj.toScheme.presheaf.map f ((Uj.ι.appIso V.unop).hom (toFun V.unop a)))
        rw [(Uj.ι.appIso W.unop).hom_inv_id_apply]
        have happ : (Uj.ι.appIso V.unop).hom ≫ Uj.toScheme.presheaf.map f ≫ (Uj.ι.appIso W.unop).inv =
            Z.presheaf.map (homOfLE (Set.image_mono f.unop.le)).op := by
          rw [← Category.assoc, ← Uj.ι.appIso_hom_naturality f, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          rfl
        calc toFun W.unop _ = Z.presheaf.map (homOfLE (Set.image_mono f.unop.le)).op (toFun V.unop a) :=
              hhom_nat f.unop a
          _ = _ := (congrArg (fun g => g (toFun V.unop a)) happ).symm }⟩
    inv := ⟨{
      app := fun V => ModuleCat.ofHom
        (X := (SheafOfModules.unit Uj.toScheme.ringCatSheaf).val.obj V)
        (Y := ((twistSheaf e i₀ hi₀ n).restrict Uj.ι).val.obj V)
        { toFun := fun r => invFun V.unop ((Uj.ι.appIso V.unop).inv r)
          map_add' := fun r s => by
            have h1 := hto_add V.unop (invFun V.unop ((Uj.ι.appIso V.unop).inv r))
              (invFun V.unop ((Uj.ι.appIso V.unop).inv s))
            rw [hto_inv, hto_inv] at h1
            have h2 := congrArg (invFun V.unop) ((map_add (Uj.ι.appIso V.unop).inv.hom r s).trans h1.symm)
            exact h2.trans (hinv_to V.unop _)
          map_smul' := fun r s => by
            have h1 := hto_smul V.unop ((Uj.ι.appIso V.unop).inv r)
              (invFun V.unop ((Uj.ι.appIso V.unop).inv s))
            rw [hto_inv] at h1
            have h2 := congrArg (invFun V.unop) ((map_mul (Uj.ι.appIso V.unop).inv.hom r s).trans h1.symm)
            exact h2.trans (hinv_to V.unop _) }
      naturality := fun {V W} f => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro r; apply TwistSec.ext
        by_cases hW : Nonempty W.unop
        · haveI hV : Nonempty V.unop := ⟨⟨hW.some.1, f.unop.le hW.some.2⟩⟩
          haveI hWI : Nonempty (Uj.ι ''ᵁ W.unop : Z.Opens) := ⟨⟨Uj.ι hW.some.1, ⟨hW.some.1, hW.some.2, rfl⟩⟩⟩
          haveI hVI : Nonempty (Uj.ι ''ᵁ V.unop : Z.Opens) := ⟨⟨Uj.ι hV.some.1, ⟨hV.some.1, hV.some.2, rfl⟩⟩⟩
          change (invFun W.unop ((Uj.ι.appIso W.unop).inv (Uj.toScheme.presheaf.map f r))).val =
            (if Nonempty (Uj.ι ''ᵁ W.unop : Z.Opens) then (invFun V.unop ((Uj.ι.appIso V.unop).inv r)).val else 0)
          simp only [invFun, dif_pos hV, dif_pos hW, if_pos hWI]
          congr 1
          have happ : Uj.toScheme.presheaf.map f ≫ (Uj.ι.appIso W.unop).inv =
              (Uj.ι.appIso V.unop).inv ≫ Z.presheaf.map (homOfLE (show Uj.ι ''ᵁ W.unop ≤ Uj.ι ''ᵁ V.unop from Set.image_mono f.unop.le)).op := by
            have hmap : Z.presheaf.map ((Scheme.Hom.opensFunctor Uj.ι).map f.unop).op =
                Z.presheaf.map (homOfLE (show Uj.ι ''ᵁ W.unop ≤ Uj.ι ''ᵁ V.unop from Set.image_mono f.unop.le)).op :=
              congrArg (fun (g : Uj.ι ''ᵁ W.unop ⟶ Uj.ι ''ᵁ V.unop) => Z.presheaf.map g.op)
                (Subsingleton.elim _ _)
            rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
            calc (Uj.ι.appIso V.unop).hom ≫ Uj.toScheme.presheaf.map f
                = Z.presheaf.map ((Scheme.Hom.opensFunctor Uj.ι).map f.unop).op ≫ (Uj.ι.appIso W.unop).hom :=
                  (Uj.ι.appIso_hom_naturality f).symm
              _ = Z.presheaf.map (homOfLE (show Uj.ι ''ᵁ W.unop ≤ Uj.ι ''ᵁ V.unop from Set.image_mono f.unop.le)).op ≫ (Uj.ι.appIso W.unop).hom := by
                  rw [hmap]
          rw [show (Uj.ι.appIso W.unop).inv (Uj.toScheme.presheaf.map f r) =
            Z.presheaf.map (homOfLE (show Uj.ι ''ᵁ W.unop ≤ Uj.ι ''ᵁ V.unop from Set.image_mono f.unop.le)).op ((Uj.ι.appIso V.unop).inv r) from
            congrArg (fun g => g r) happ]
          exact TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE (show Uj.ι ''ᵁ W.unop ≤ Uj.ι ''ᵁ V.unop from Set.image_mono f.unop.le))
            (genericPoint Z)
            ((genericPoint_spec Z).mem_open_set_iff (Uj.ι ''ᵁ W.unop).isOpen |>.mpr
              ⟨hWI.some.1, trivial, hWI.some.2⟩) _
        · have hWI : ¬ Nonempty (Uj.ι ''ᵁ W.unop : Z.Opens) := by
            rintro ⟨_, x, hx, _⟩; exact hW ⟨⟨x, hx⟩⟩
          change (invFun W.unop ((Uj.ι.appIso W.unop).inv (Uj.toScheme.presheaf.map f r))).val =
            (if Nonempty (Uj.ι ''ᵁ W.unop : Z.Opens) then _ else 0)
          rw [if_neg hWI]; dsimp only [invFun]; rw [dif_neg hW]; rfl }⟩
    hom_inv_id := by
      apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      change invFun V.unop ((Uj.ι.appIso V.unop).inv ((Uj.ι.appIso V.unop).hom (toFun V.unop a))) = a
      rw [(Uj.ι.appIso V.unop).hom_inv_id_apply]
      exact hinv_to V.unop a
    inv_hom_id := by
      apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
      change (Uj.ι.appIso V.unop).hom (toFun V.unop (invFun V.unop ((Uj.ι.appIso V.unop).inv r))) = r
      rw [hto_inv]
      exact (Uj.ι.appIso V.unop).inv_hom_id_apply r }
/-- The ample line bundle `O_Z(1)` on `Z` induced by `e : Z ⟶ ℙ^N_ℂ`. -/
public def O1 (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) : LineBundle Z where
  sheaf := twistSheaf e i₀ hi₀ 1
  locallyRankOne x := by
    have hx : x ∈ ⨆ j : Fin (N + 1), chart e j := by rw [iSup_chart]; trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
    exact ⟨chart e j, hj, ⟨twistFrame e i₀ hi₀ 1 j ⟨⟨x, hj⟩⟩⟩⟩
/-- Helper: `transUnit i₀ i₀ = 1`. -/
lemma transUnit_self (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) :
    (transUnit e i₀ hi₀ i₀ ⟨⟨genericPoint Z, hi₀⟩⟩ : Z.functionField) = 1 := by
  letI : Nonempty (chart e i₀) := ⟨⟨genericPoint Z, hi₀⟩⟩
  change Z.germToFunctionField (chart e i₀) (chartRatio e i₀ i₀) = 1
  have hp : projRatio N i₀ i₀ = 1 := by
    apply Subtype.ext; funext p; apply HomogeneousLocalization.val_injective
    let p0 : ProjectiveSpectrum (PGrading N) := p.1
    haveI : p0.asHomogeneousIdeal.toIdeal.IsPrime := p0.isPrime
    have h1 := ProjectiveSpectrum.Proj.awayToSection_apply (PGrading N) (MvPolynomial.X i₀) (homRatio N i₀ i₀)
      ⟨p0, p.2⟩
    refine h1.trans (Eq.trans ?_ (HomogeneousLocalization.val_one (𝒜 := PGrading N)).symm)
    dsimp [homRatio, HomogeneousLocalization.val_mk]
    rw [Localization.mk_eq_mk', IsLocalization.map_mk', IsLocalization.mk'_eq_iff_eq_mul, one_mul]
  simp [chartRatio, hp]
/-- Helper: `chartRatio j k` lies in the prime ideal of `z ∈ chart e k` iff `z ∉ chart e j`. -/
lemma mem_primeIdeal_chartRatio_iff (j k : Fin (N + 1)) (z : Z) (hzk : z ∈ chart e k) :
    chartRatio e j k ∈ ((isAffineOpen_chart e k).primeIdealOf ⟨z, hzk⟩).asIdeal ↔ z ∉ chart e j := by
  let hUk := isAffineOpen_chart e k
  let hPk := isAffineOpen_projChart N k
  have hcomap := IsAffineOpen.comap_primeIdealOf_appLE (projChart N k) hPk (chart e k) hUk le_rfl hzk
  have hmem : chartRatio e j k ∈ (hUk.primeIdealOf ⟨z, hzk⟩).asIdeal ↔
      projRatio N j k ∈ (hPk.primeIdealOf ⟨e z, hzk⟩).asIdeal :=
    Iff.of_eq (congrArg (fun p => projRatio N j k ∈ p.asIdeal) hcomap)
  rw [hmem]
  have hproj := ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply (PGrading N) ⟨e z, hzk⟩
    ⟨1, ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X ℂ j⟩,
      ⟨MvPolynomial.X k, MvPolynomial.isHomogeneous_X ℂ k⟩, Submonoid.mem_powers _⟩
  have hgoal : z ∉ chart e j ↔ MvPolynomial.X j ∈ (e z).asHomogeneousIdeal := by
    change ¬ (e z ∈ ProjectiveSpectrum.basicOpen (PGrading N) (MvPolynomial.X j)) ↔
      MvPolynomial.X j ∈ (e z).asHomogeneousIdeal
    exact not_not
  rw [hgoal, ← hproj]
  have heq_p : (hPk.primeIdealOf ⟨e z, hzk⟩).comap
      (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)).hom =
      (ProjectiveSpectrum.Proj.toSpec (PGrading N) (MvPolynomial.X k)).base ⟨e z, hzk⟩ := by
    rw [hPk.primeIdealOf_eq_map_closedPoint ⟨e z, hzk⟩]
    refine Eq.trans ?_ (ProjectiveSpectrum.Proj.toSpec_base_apply_eq_comap (PGrading N) ⟨e z, hzk⟩).symm
    let x0 : ProjectiveSpectrum.top (PGrading N) := e z
    let eSt := (Proj.stalkIso' (PGrading N) x0).toCommRingCatIso.commRingCatIsoToRingEquiv
    letI : IsLocalRing ((ProjectiveSpectrum.Proj.structureSheaf (PGrading N)).presheaf.stalk x0) :=
      eSt.symm.isLocalRing
    have hg := ProjectiveSpectrum.Proj.awayToSection_germ (PGrading N) (MvPolynomial.X k) x0 hzk
    change PrimeSpectrum.comap
      ((ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k) ≫
        (ProjectiveSpectrum.Proj.structureSheaf (PGrading N)).presheaf.germ _ x0 hzk).hom)
      (IsLocalRing.closedPoint _) = _
    rw [hg, CommRingCat.hom_comp, PrimeSpectrum.comap_comp]
    have hcl : PrimeSpectrum.comap (Proj.stalkIso' (PGrading N) x0).toCommRingCatIso.inv.hom
        (IsLocalRing.closedPoint _) = IsLocalRing.closedPoint _ := by
      apply PrimeSpectrum.ext; ext a
      change eSt.symm a ∈ IsLocalRing.maximalIdeal _ ↔ a ∈ IsLocalRing.maximalIdeal _
      rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, mem_nonunits_iff]
      exact not_congr ⟨fun h => by simpa using h.map eSt.toRingHom, fun h => h.map eSt.symm.toRingHom⟩
    exact congrArg (PrimeSpectrum.comap (HomogeneousLocalization.mapId (PGrading N) _)) hcl
  exact Iff.of_eq (congrArg (fun p => homRatio N j k ∈ p.asIdeal) heq_p)
/-- If `chart e j` is empty, then `chartRatio e j k = 0`. -/
lemma chartRatio_eq_zero_of_empty (j k : Fin (N + 1)) (hj : ¬ Nonempty (chart e j)) :
    chartRatio e j k = 0 := by
  by_cases hk : Nonempty (chart e k)
  · letI := hk
    let hUk := isAffineOpen_chart e k
    haveI : IsDomain Γ(Z, chart e k) :=
      Function.Injective.isDomain (Z.germToFunctionField (chart e k)).hom (Z.germToFunctionField_injective _)
    have hbot : chartRatio e j k ∈ nilradical Γ(Z, chart e k) := by
      rw [nilradical_eq_sInf]
      apply Ideal.mem_sInf.mpr
      intro P hP
      haveI := hP
      let z : Z := hUk.fromSpec ⟨P, hP⟩
      have hzk : z ∈ chart e k := by
        have hm : z ∈ Set.range hUk.fromSpec := Set.mem_range_self _
        rwa [hUk.range_fromSpec] at hm
      have hp : (hUk.primeIdealOf ⟨z, hzk⟩).asIdeal = P :=
        congrArg PrimeSpectrum.asIdeal (congrArg (fun g => g ⟨P, hP⟩) hUk.isoSpec.inv_hom_id)
      rw [← hp]
      exact (mem_primeIdeal_chartRatio_iff e j k z hzk).mpr (fun hz => hj ⟨⟨z, hz⟩⟩)
    rw [nilradical_eq_zero] at hbot
    exact hbot
  · haveI : Subsingleton Γ(Z, chart e k) := subsingleton_sections_of_not_nonempty hk
    exact Subsingleton.elim _ _
/-- Value of the global section `s_j : O_Z ⟶ O_Z(1)` on an open set `U`. -/
public def O1SectionApp (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) (j : Fin (N + 1))
    (U : Z.Opens) (r : Γ(Z, U)) : TwistSec e i₀ hi₀ 1 U :=
  if hV : Nonempty U then
    letI : Nonempty (chart e i₀) := ⟨⟨genericPoint Z, hi₀⟩⟩
    ⟨Z.germToFunctionField U r * Z.germToFunctionField (chart e i₀) (chartRatio e j i₀),
     fun h => absurd hV h,
     fun k hk => by
       haveI hk' : Nonempty (chart e k) := ⟨⟨hk.some.1, hk.some.2.2⟩⟩
       let W : Z.Opens := U ⊓ chart e k
       haveI : Nonempty W := hk
       refine ⟨Z.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op r *
         Z.presheaf.map (homOfLE (inf_le_right : W ≤ chart e k)).op (chartRatio e j k), ?_⟩
       have hg1 : Z.germToFunctionField W
           (Z.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op r) =
           Z.germToFunctionField U r :=
         TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE inf_le_left) (genericPoint Z) _ _
       have hg2 : Z.germToFunctionField W
           (Z.presheaf.map (homOfLE (inf_le_right : W ≤ chart e k)).op (chartRatio e j k)) =
           Z.germToFunctionField (chart e k) (chartRatio e j k) :=
         TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE inf_le_right) (genericPoint Z) _ _
       rw [map_mul, hg1, hg2, zpow_one, mul_assoc]
       congr 1
       by_cases hj : Nonempty (chart e j)
       · rw [chartRatio_germ_eq e i₀ hi₀ j i₀ hj inferInstance,
           chartRatio_germ_eq e i₀ hi₀ j k hj hk',
           transUnit_self e i₀ hi₀, mul_one]
       · rw [chartRatio_eq_zero_of_empty e j i₀ hj, chartRatio_eq_zero_of_empty e j k hj,
           map_zero, map_zero, zero_mul]⟩
  else 0
/-- Global section `s_j : O_Z ⟶ O_Z(1)` corresponding to `X_j / X_{i₀}`. -/
public def O1Section (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) (j : Fin (N + 1)) :
    structureSheaf Z ⟶ twistSheaf e i₀ hi₀ 1 where
  val := {
    app := fun V => ModuleCat.ofHom
      { toFun := O1SectionApp e i₀ hi₀ j V.unop
        map_add' := fun r s => TwistSec.ext <| by
          by_cases hV : Nonempty V.unop
          · dsimp only [O1SectionApp]; simp only [dif_pos hV]
            have hadd : Z.germToFunctionField V.unop (r + s) =
                Z.germToFunctionField V.unop r + Z.germToFunctionField V.unop s :=
              map_add (Z.germToFunctionField V.unop).hom r s
            exact (congrArg (· * _) hadd).trans (add_mul _ _ _)
          · dsimp only [O1SectionApp]; simp [hV]
        map_smul' := fun r s => TwistSec.ext <| by
          by_cases hV : Nonempty V.unop
          · dsimp only [O1SectionApp]; simp only [dif_pos hV, smul_eq_mul, RingHom.id_apply]
            have hmul : Z.germToFunctionField V.unop (r * s) =
                Z.germToFunctionField V.unop r * Z.germToFunctionField V.unop s :=
              map_mul (Z.germToFunctionField V.unop).hom r s
            show Z.germToFunctionField V.unop (r * s) * _ =
              if h : Nonempty V.unop then Z.germToFunctionField V.unop r * _ else 0
            rw [dif_pos hV, hmul, mul_assoc]
          · dsimp only [O1SectionApp]; simp [hV] }
    naturality := fun {V W} f => by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro r; apply TwistSec.ext
      by_cases hW : Nonempty W.unop
      · have hV : Nonempty V.unop := ⟨⟨hW.some.1, f.unop.le hW.some.2⟩⟩
        have hg : Z.germToFunctionField W.unop (Z.presheaf.map f r) = Z.germToFunctionField V.unop r :=
          TopCat.Presheaf.germ_res_apply Z.presheaf f.unop (genericPoint Z) _ r
        change (O1SectionApp e i₀ hi₀ j W.unop (Z.presheaf.map f r)).val =
          if Nonempty W.unop then (O1SectionApp e i₀ hi₀ j V.unop r).val else 0
        dsimp only [O1SectionApp]
        rw [dif_pos hW, dif_pos hV, if_pos hW]
        letI : Nonempty (chart e i₀) := ⟨⟨genericPoint Z, hi₀⟩⟩
        exact congrArg (· * Z.germToFunctionField (chart e i₀) (chartRatio e j i₀)) hg
      · change (O1SectionApp e i₀ hi₀ j W.unop (Z.presheaf.map f r)).val =
          if Nonempty W.unop then (O1SectionApp e i₀ hi₀ j V.unop r).val else 0
        dsimp only [O1SectionApp]
        rw [dif_neg hW, if_neg hW]; rfl }
lemma O1Section_app_val (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) (j : Fin (N + 1))
    (U : Z.Opens) (hU : Nonempty U) (r : Γ(Z, U)) :
    ((O1Section e i₀ hi₀ j).app U r).val =
      letI : Nonempty (chart e i₀) := ⟨⟨genericPoint Z, hi₀⟩⟩
      Z.germToFunctionField U r * Z.germToFunctionField (chart e i₀) (chartRatio e j i₀) := by
  change (O1SectionApp e i₀ hi₀ j U r).val = _
  dsimp only [O1SectionApp]; rw [dif_pos hU]
/-- For nonempty `chart e j`, `sectionOpen Z (O1Section j) = chart e j`. -/
lemma sectionOpen_O1Section (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀)
    (j : Fin (N + 1)) (hj : Nonempty (chart e j)) :
    sectionOpen Z (O1Section e i₀ hi₀ j) = chart e j := by
  letI : Nonempty (chart e i₀) := ⟨⟨genericPoint Z, hi₀⟩⟩
  letI := hj
  apply le_antisymm
  · intro x hx
    obtain ⟨W, hxW⟩ := Opens.mem_iSup.mp hx
    obtain ⟨hW_iso, hxW⟩ := Opens.mem_iSup.mp hxW
    have hxcov : x ∈ ⨆ k : Fin (N + 1), chart e k := by rw [iSup_chart]; trivial
    obtain ⟨k, hxk⟩ := Opens.mem_iSup.mp hxcov
    letI : Nonempty (chart e k) := ⟨⟨x, hxk⟩⟩
    let W' : Z.Opens := W ⊓ chart e k
    have hxW' : x ∈ W' := ⟨hxW, hxk⟩
    have hsurj : Function.Surjective ((O1Section e i₀ hi₀ j).app W') := by
      haveI := hW_iso
      have hres : IsIso ((Scheme.Modules.restrictFunctor W'.ι).map (O1Section e i₀ hi₀ j)) := by
        let i_sub : W'.toScheme ⟶ W.toScheme := Z.homOfLE (inf_le_left : W' ≤ W)
        have hcomp : i_sub ≫ W.ι = W'.ι := by simp [i_sub]
        have heq := (Scheme.Modules.restrictFunctorCongr hcomp).symm
        haveI h1 : IsIso ((Scheme.Modules.restrictFunctor i_sub).map
            ((Scheme.Modules.restrictFunctor W.ι).map (O1Section e i₀ hi₀ j))) := inferInstance
        haveI h2 : IsIso ((Scheme.Modules.restrictFunctor W.ι ⋙ Scheme.Modules.restrictFunctor i_sub).map
            (O1Section e i₀ hi₀ j)) := h1
        haveI h3 : IsIso ((Scheme.Modules.restrictFunctor (i_sub ≫ W.ι)).map (O1Section e i₀ hi₀ j)) :=
          (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorComp i_sub W.ι) _).mpr h2
        exact (NatIso.isIso_map_iff heq _).mpr h3
      haveI : IsIso (((Scheme.Modules.restrictFunctor W'.ι).map (O1Section e i₀ hi₀ j)).app ⊤) :=
        inferInstance
      have hbij : Function.Bijective (((Scheme.Modules.restrictFunctor W'.ι).map (O1Section e i₀ hi₀ j)).app ⊤) :=
        ConcreteCategory.bijective_of_isIso (((Scheme.Modules.restrictFunctor W'.ι).map (O1Section e i₀ hi₀ j)).app ⊤)
      have himg : W'.ι ''ᵁ (⊤ : W'.toScheme.Opens) = W' := by
        ext z; simp
      intro y
      have hsurj_eq : ∀ {U₁ U₂ : Z.Opens} (h : U₁ = U₂)
          (hbijU : Function.Bijective ((O1Section e i₀ hi₀ j).app U₁)),
          Function.Bijective ((O1Section e i₀ hi₀ j).app U₂) := by
        intro U₁ U₂ h hbijU; subst h; exact hbijU
      exact (hsurj_eq himg hbij).2 y
    letI : Nonempty W' := ⟨⟨x, hxW'⟩⟩
    obtain ⟨r, hr⟩ := hsurj ⟨((transUnit e i₀ hi₀ k inferInstance : Z.functionFieldˣ)⁻¹ : Z.functionField),
      fun h => absurd ⟨⟨x, hxW'⟩⟩ h,
      fun l hl => by
        letI : Nonempty (chart e l) := ⟨⟨hl.some.1, hl.some.2.2⟩⟩
        letI : Nonempty (W' ⊓ chart e l : Z.Opens) := hl
        refine ⟨Z.presheaf.map (homOfLE (inf_le_right : W' ⊓ chart e l ≤ chart e l)).op
          (chartRatio e k l), ?_⟩
        rw [zpow_one]
        have hg : Z.germToFunctionField (W' ⊓ chart e l)
            (Z.presheaf.map (homOfLE (inf_le_right : W' ⊓ chart e l ≤ chart e l)).op (chartRatio e k l)) =
            Z.germToFunctionField (chart e l) (chartRatio e k l) :=
          TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE inf_le_right) (genericPoint Z) _ _
        rw [hg]
        exact chartRatio_germ_eq e i₀ hi₀ k l inferInstance inferInstance⟩
    have hv := congrArg TwistSec.val hr
    let r' : Γ(Z, W') := r
    have hmul : Z.germToFunctionField W' r' *
        Z.germToFunctionField (chart e k) (chartRatio e j k) = 1 := by
      have hv' : Z.germToFunctionField W' r' *
          Z.germToFunctionField (chart e i₀) (chartRatio e j i₀) =
          ((transUnit e i₀ hi₀ k inferInstance : Z.functionFieldˣ)⁻¹ : Z.functionField) :=
        (O1Section_app_val e i₀ hi₀ j W' inferInstance r').symm.trans hv
      have hratio : Z.germToFunctionField (chart e i₀) (chartRatio e j i₀) *
          (transUnit e i₀ hi₀ k inferInstance : Z.functionField) =
          Z.germToFunctionField (chart e k) (chartRatio e j k) := by
        rw [chartRatio_germ_eq e i₀ hi₀ j i₀ hj inferInstance,
          chartRatio_germ_eq e i₀ hi₀ j k hj inferInstance,
          transUnit_self e i₀ hi₀, mul_one]
      calc Z.germToFunctionField W' r' * Z.germToFunctionField (chart e k) (chartRatio e j k)
          = (Z.germToFunctionField W' r' * Z.germToFunctionField (chart e i₀) (chartRatio e j i₀)) *
              (transUnit e i₀ hi₀ k inferInstance : Z.functionField) := by rw [mul_assoc, hratio]
        _ = ((transUnit e i₀ hi₀ k inferInstance : Z.functionFieldˣ)⁻¹ : Z.functionField) *
              (transUnit e i₀ hi₀ k inferInstance : Z.functionField) := by rw [hv']
        _ = 1 := inv_mul_cancel₀ (Units.ne_zero _)
    have hunit : Z.presheaf.map (homOfLE (inf_le_right : W' ≤ chart e k)).op (chartRatio e j k) * r' = 1 := by
      apply Z.germToFunctionField_injective W'
      rw [map_mul, map_one, mul_comm,
        TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE (inf_le_right : W' ≤ chart e k)) (genericPoint Z) _ _]
      exact hmul
    by_contra hxj
    have hmem := (mem_primeIdeal_chartRatio_iff e j k x hxk).mpr hxj
    have hW'_sub : W' ≤ chart e k := inf_le_right
    have hnot : chartRatio e j k ∉ ((isAffineOpen_chart e k).primeIdealOf ⟨x, hxk⟩).asIdeal := by
      intro h0
      have hunit_st : IsUnit (Z.presheaf.germ (chart e k) x hxk (chartRatio e j k)) := by
        have hst := congrArg (Z.presheaf.germ W' x hxW') hunit
        rw [map_mul, map_one] at hst
        have hgerm : Z.presheaf.germ W' x hxW' (Z.presheaf.map (homOfLE hW'_sub).op (chartRatio e j k)) =
            Z.presheaf.germ (chart e k) x hxk (chartRatio e j k) :=
          TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE hW'_sub) x hxW' (chartRatio e j k)
        rw [hgerm] at hst
        exact IsUnit.of_mul_eq_one _ hst
      let hUk := isAffineOpen_chart e k
      let p : Spec Γ(Z, chart e k) := hUk.primeIdealOf ⟨x, hxk⟩
      have hfx : hUk.fromSpec p = x := hUk.fromSpec_primeIdealOf ⟨x, hxk⟩
      let stIso := (Z.presheaf.stalkCongr (Inseparable.of_eq hfx.symm)).trans
        ((asIso (hUk.fromSpec.stalkMap p)).trans (Spec.stalkIso Γ(Z, chart e k) p))
      have hunit_loc : IsUnit (algebraMap Γ(Z, chart e k) (Localization.AtPrime p.asIdeal) (chartRatio e j k)) := by
        have h := hunit_st.map stIso.hom.hom
        convert h using 1
        dsimp only [stIso, Iso.trans_hom, asIso_hom, CommRingCat.hom_comp, RingHom.comp_apply]
        have hg1 := Scheme.Hom.germ_stalkMap_apply hUk.fromSpec (chart e k) p
          (by rw [hfx]; exact hxk) (chartRatio e j k)
        have hg2' : (Z.presheaf.stalkCongr (Inseparable.of_eq hfx.symm)).hom
            (Z.presheaf.germ (chart e k) x hxk (chartRatio e j k)) =
            Z.presheaf.germ (chart e k) (hUk.fromSpec p) (by rw [hfx]; exact hxk) (chartRatio e j k) := by
          simp only [TopCat.Presheaf.stalkCongr_hom]
          exact congrArg (fun (φ : Γ(Z, chart e k) ⟶ _) => φ (chartRatio e j k))
            (Z.presheaf.germ_stalkSpecializes hxk (Inseparable.of_eq hfx).specializes)
        rw [hg2', hg1]
        have hcomp : hUk.fromSpec.app (chart e k) ≫
            (Spec Γ(Z, chart e k)).presheaf.germ _ p (by simp) ≫
            (Spec.stalkIso Γ(Z, chart e k) p).hom =
            CommRingCat.ofHom (algebraMap Γ(Z, chart e k) (Localization.AtPrime p.asIdeal)) := by
          rw [hUk.fromSpec_app_self, Category.assoc, TopCat.Presheaf.germ_res_assoc,
            Spec.germ_stalkMapIso_hom, Iso.inv_hom_id_assoc]
        exact (congrArg (fun φ => φ (chartRatio e j k)) hcomp).symm
      have hnot_u : ¬ IsUnit (algebraMap Γ(Z, chart e k) (Localization.AtPrime p.asIdeal) (chartRatio e j k)) := by
        intro hu
        have hmem_m : algebraMap Γ(Z, chart e k) (Localization.AtPrime p.asIdeal) (chartRatio e j k) ∈
            IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal) := by
          rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal (Localization.AtPrime p.asIdeal)]
          exact Ideal.mem_map_of_mem _ h0
        exact IsLocalRing.maximalIdeal.isMaximal _ |>.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem_m hu)
      exact hnot_u hunit_loc
    exact hnot hmem
  · refine le_iSup₂_of_le (chart e j) ?_ le_rfl
    let Uj := chart e j
    let fr := twistFrame e i₀ hi₀ 1 j hj
    have hcomp_iso : IsIso ((Scheme.Modules.restrictFunctor Uj.ι).map (O1Section e i₀ hi₀ j) ≫ fr.hom) := by
      have heq : (Scheme.Modules.restrictFunctor Uj.ι).map (O1Section e i₀ hi₀ j) ≫ fr.hom =
          (Scheme.Modules.restrictUnitIso Uj.ι).hom := by
        apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
        by_cases hV : Nonempty V.unop
        · haveI hW : Nonempty (Uj.ι ''ᵁ V.unop : Z.Opens) := ⟨⟨Uj.ι hV.some.1, ⟨hV.some.1, hV.some.2, rfl⟩⟩⟩
          have hsub : Uj.ι ''ᵁ V.unop ≤ Uj := by rintro _ ⟨y, _, rfl⟩; exact y.2
          have heqU : (Uj.ι ''ᵁ V.unop) ⊓ Uj = Uj.ι ''ᵁ V.unop := inf_eq_left.mpr hsub
          haveI : Nonempty ((Uj.ι ''ᵁ V.unop) ⊓ Uj : Z.Opens) := heqU.symm ▸ hW
          let rZ : Γ(Z, Uj.ι ''ᵁ V.unop) := r
          have hsec := O1Section_app_val e i₀ hi₀ j (Uj.ι ''ᵁ V.unop) hW rZ
          have hcancel : Z.germToFunctionField (chart e i₀) (chartRatio e j i₀) *
              ((transUnit e i₀ hi₀ j hj : Z.functionFieldˣ) : Z.functionField) ^ (1 : ℤ) = 1 := by
            rw [zpow_one, chartRatio_germ_eq e i₀ hi₀ j i₀ hj inferInstance,
              transUnit_self e i₀ hi₀, mul_one]
            exact inv_mul_cancel₀ (Units.ne_zero _)
          have hLHS : ((Scheme.Modules.restrictFunctor Uj.ι).map (O1Section e i₀ hi₀ j) ≫ fr.hom).val.app V r =
              (Uj.ι.appIso V.unop).hom (Z.presheaf.map (eqToHom heqU.symm).op
                (((O1Section e i₀ hi₀ j).app (Uj.ι ''ᵁ V.unop) rZ).mem_chart j (heqU.symm ▸ hW)).choose) := by
            change (Uj.ι.appIso V.unop).hom (if hV' : Nonempty V.unop then _ else 0) = _
            rw [dif_pos hV]; rfl
          have hRHS : ((Scheme.Modules.restrictUnitIso Uj.ι).hom.val.app V) r =
              (Uj.ι.appIso V.unop).hom rZ := rfl
          refine hLHS.trans (Eq.trans ?_ hRHS.symm)
          apply congrArg (Uj.ι.appIso V.unop).hom
          apply Z.germToFunctionField_injective (Uj.ι ''ᵁ V.unop)
          rw [TopCat.Presheaf.germ_res_apply Z.presheaf (eqToHom heqU.symm) (genericPoint Z) _ _]
          have hspec := (((O1Section e i₀ hi₀ j).app (Uj.ι ''ᵁ V.unop) rZ).mem_chart j (heqU.symm ▸ hW)).choose_spec
          rw [hspec, hsec, mul_assoc, hcancel, mul_one]
        · have hW : ¬ Nonempty (Uj.ι ''ᵁ V.unop : Z.Opens) := by
            rintro ⟨_, y, hy, _⟩; exact hV ⟨⟨y, hy⟩⟩
          haveI : Subsingleton Γ(Z, Uj.ι ''ᵁ V.unop) := subsingleton_sections_of_not_nonempty hW
          have hsubU : Subsingleton Γ(Uj.toScheme, V.unop) :=
            (Uj.ι.appIso V.unop).commRingCatIsoToRingEquiv.symm.toEquiv.subsingleton
          exact @Subsingleton.elim Γ(Uj.toScheme, V.unop) hsubU _ _
      rw [heq]; exact Iso.isIso_hom _
    haveI : IsIso fr.hom := Iso.isIso_hom _
    exact (isIso_comp_right_iff _ fr.hom).mp hcomp_iso
/-- Bilinear multiplication map on sections of `O_Z(m)` and `O_Z(n)`. -/
public def twistMulLin (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) (m n : ℤ) (U : Z.Opens) :
    TensorProduct Γ(Z, U) (TwistSec e i₀ hi₀ m U) (TwistSec e i₀ hi₀ n U) →ₗ[Γ(Z, U)]
      TwistSec e i₀ hi₀ (m + n) U :=
  TensorProduct.lift (R := Γ(Z, U))
    (LinearMap.mk₂ Γ(Z, U)
      (fun (a : TwistSec e i₀ hi₀ m U) (b : TwistSec e i₀ hi₀ n U) =>
        (⟨a.val * b.val,
          fun h => by simp [a.val_eq_zero h],
          fun k hk => by
            haveI : Nonempty (chart e k) := ⟨⟨hk.some.1, hk.some.2.2⟩⟩
            obtain ⟨sa, hsa⟩ := a.mem_chart k hk
            obtain ⟨sb, hsb⟩ := b.mem_chart k hk
            refine ⟨sa * sb, ?_⟩
            rw [map_mul, hsa, hsb, zpow_add₀ (Units.ne_zero _)]
            ring⟩ : TwistSec e i₀ hi₀ (m + n) U))
      (fun a₁ a₂ b => TwistSec.ext (add_mul _ _ _))
      (fun r a b => TwistSec.ext <| by
        show (if h : Nonempty U then Z.germToFunctionField U r * a.val else 0) * b.val =
          if h : Nonempty U then Z.germToFunctionField U r * (a.val * b.val) else 0
        by_cases hU : Nonempty U
        · simp only [dif_pos hU, mul_assoc]
        · simp only [dif_neg hU, zero_mul])
      (fun a b₁ b₂ => TwistSec.ext (mul_add _ _ _))
      (fun r a b => TwistSec.ext <| by
        show a.val * (if h : Nonempty U then Z.germToFunctionField U r * b.val else 0) =
          if h : Nonempty U then Z.germToFunctionField U r * (a.val * b.val) else 0
        by_cases hU : Nonempty U
        · simp only [dif_pos hU]; ring
        · simp only [dif_neg hU, mul_zero]))
/-- Presheaf-level multiplication morphism `O_Z(m) ⊗ᵖ O_Z(n) ⟶ O_Z(m + n)`. -/
public def twistMulPreHom (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) (m n : ℤ) :
    PresheafOfModules.Monoidal.tensorObj (R := Z.presheaf)
      (twistSheaf e i₀ hi₀ m).val (twistSheaf e i₀ hi₀ n).val ⟶
      (twistSheaf e i₀ hi₀ (m + n)).val where
  app V :=
    letI : Module ((Z.presheaf ⋙ forget₂ CommRingCat RingCat).obj V)
        (TensorProduct Γ(Z, V.unop) (TwistSec e i₀ hi₀ m V.unop) (TwistSec e i₀ hi₀ n V.unop)) :=
      show Module Γ(Z, V.unop) _ from inferInstance
    letI : Module ((Z.presheaf ⋙ forget₂ CommRingCat RingCat).obj V) (TwistSec e i₀ hi₀ (m + n) V.unop) :=
      show Module Γ(Z, V.unop) _ from inferInstance
    let f : ModuleCat.of ((Z.presheaf ⋙ forget₂ CommRingCat RingCat).obj V)
        (TensorProduct Γ(Z, V.unop) (TwistSec e i₀ hi₀ m V.unop) (TwistSec e i₀ hi₀ n V.unop)) ⟶
        ModuleCat.of ((Z.presheaf ⋙ forget₂ CommRingCat RingCat).obj V)
          (TwistSec e i₀ hi₀ (m + n) V.unop) :=
      ModuleCat.ofHom (twistMulLin e i₀ hi₀ m n V.unop)
    f
  naturality {V W} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro t
    induction t using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul a b =>
      apply TwistSec.ext
      change (if Nonempty W.unop then a.val else 0) * (if Nonempty W.unop then b.val else 0) =
        (if Nonempty W.unop then a.val * b.val else 0)
      by_cases hW : Nonempty W.unop <;> simp [hW]
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
/-- Multiplication morphism `O_Z(m) ⊗ O_Z(n) ⟶ O_Z(m + n)`. -/
public def twistMulHom (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) (m n : ℤ) :
    moduleTensor Z (twistSheaf e i₀ hi₀ m) (twistSheaf e i₀ hi₀ n) ⟶
      twistSheaf e i₀ hi₀ (m + n) :=
  ((OAI.MaximalSeshadri.TensorPure.adj Z).homEquiv _ _).symm (twistMulPreHom e i₀ hi₀ m n)
lemma twistMulHom_app_pure (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) (m n : ℤ)
    (U : Z.Opens) (a : TwistSec e i₀ hi₀ m U) (b : TwistSec e i₀ hi₀ n U) :
    ((twistMulHom e i₀ hi₀ m n).app U
      (OAI.MaximalSeshadri.TensorPure.pure _ _ U a b)).val = a.val * b.val := by
  have h := ((OAI.MaximalSeshadri.TensorPure.adj Z).homEquiv
    (PresheafOfModules.Monoidal.tensorObj (R := Z.presheaf)
      (twistSheaf e i₀ hi₀ m).val (twistSheaf e i₀ hi₀ n).val)
    (twistSheaf e i₀ hi₀ (m + n))).apply_symm_apply (twistMulPreHom e i₀ hi₀ m n)
  have h' : ((twistMulHom e i₀ hi₀ m n).app U)
      (OAI.MaximalSeshadri.TensorPure.pure _ _ U a b) =
      ((twistMulPreHom e i₀ hi₀ m n).app (op U)).hom (a ⊗ₜ[Γ(Z, U)] b) :=
    congrArg (fun θ => (θ.app (op U)).hom (a ⊗ₜ[Γ(Z, U)] b)) h
  exact (congrArg TwistSec.val h').trans (by
    change (twistMulLin e i₀ hi₀ m n U (a ⊗ₜ[Γ(Z, U)] b)).val = a.val * b.val
    unfold twistMulLin
    rw [TensorProduct.lift.tmul]; rfl)
/-- **Bridge 2b:** `O_Z(m) ⊗ O_Z(n) ≅ O_Z(m + n)`. -/
public def twistMulIso (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) (m n : ℤ) :
    moduleTensor Z (twistSheaf e i₀ hi₀ m) (twistSheaf e i₀ hi₀ n) ≅
      twistSheaf e i₀ hi₀ (m + n) := by
  haveI : IsIso (twistMulHom e i₀ hi₀ m n) := by
    apply OAI.MaximalSeshadri.ModuleLocal.isIso_of_local
    intro x
    have hx : x ∈ ⨆ j : Fin (N + 1), chart e j := by rw [iSup_chart]; trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
    refine ⟨chart e j, hj, ?_⟩
    let Uj := chart e j
    letI : Nonempty Uj := ⟨⟨x, hj⟩⟩
    let eM := twistFrame e i₀ hi₀ m j inferInstance
    let eN := twistFrame e i₀ hi₀ n j inferInstance
    let eMN := twistFrame e i₀ hi₀ (m + n) j inferInstance
    let eq : (moduleTensor Z (twistSheaf e i₀ hi₀ m) (twistSheaf e i₀ hi₀ n)).restrict Uj.ι ≅
        SheafOfModules.unit Uj.toScheme.ringCatSheaf :=
      OAI.MaximalSeshadri.Geometry.moduleTensorRestrict Uj _ _ ≪≫
        OAI.MaximalSeshadri.Geometry.moduleTensorIso eM eN ≪≫
        OAI.MaximalSeshadri.Geometry.moduleTensorUnit (structureSheaf Uj.toScheme)
    have hcomm : (Scheme.Modules.restrictFunctor Uj.ι).map (twistMulHom e i₀ hi₀ m n) ≫ eMN.hom =
        eq.hom := by
      apply (Fact.out (p := OMA.R_wp_nagata_biran_conjecture_R2.H1)).2.2.1 Uj
      intro V a b
      apply (ConcreteCategory.bijective_of_isIso (Uj.ι.appIso V).inv).1
      by_cases hV : Nonempty V
      · haveI hW : Nonempty (Uj.ι ''ᵁ V : Z.Opens) := ⟨⟨Uj.ι hV.some.1, ⟨hV.some.1, hV.some.2, rfl⟩⟩⟩
        apply Z.germToFunctionField_injective (Uj.ι ''ᵁ V)
        have hsub : Uj.ι ''ᵁ V ≤ Uj := by rintro _ ⟨y, _, rfl⟩; exact y.2
        have heqU : (Uj.ι ''ᵁ V) ⊓ Uj = Uj.ι ''ᵁ V := inf_eq_left.mpr hsub
        haveI : Nonempty ((Uj.ι ''ᵁ V) ⊓ Uj : Z.Opens) := heqU.symm ▸ hW
        have hfr_germ (k : ℤ) (s : TwistSec e i₀ hi₀ k (Uj.ι ''ᵁ V)) :
            Z.germToFunctionField (Uj.ι ''ᵁ V)
              ((Uj.ι.appIso V).inv ((twistFrame e i₀ hi₀ k j inferInstance).hom.app V s)) =
              s.val * ((transUnit e i₀ hi₀ j inferInstance ^ k : Z.functionFieldˣ) : Z.functionField) := by
          change Z.germToFunctionField (Uj.ι ''ᵁ V)
            ((Uj.ι.appIso V).inv ((Uj.ι.appIso V).hom (if hV' : Nonempty V then _ else 0))) = _
          rw [(Uj.ι.appIso V).hom_inv_id_apply, dif_pos hV]
          have hspec := (s.mem_chart j (heqU.symm ▸ hW)).choose_spec
          have hg := TopCat.Presheaf.germ_res_apply Z.presheaf (eqToHom heqU.symm) (genericPoint Z)
            ((genericPoint_spec Z).mem_open_set_iff (Uj.ι ''ᵁ V).isOpen |>.mpr
              ⟨hW.some.1, trivial, hW.some.2⟩)
            (s.mem_chart j (heqU.symm ▸ hW)).choose
          exact hg.trans (by simpa [Units.val_zpow_eq_zpow_val] using hspec)
        have hmul_val := twistMulHom_app_pure e i₀ hi₀ m n (Uj.ι ''ᵁ V) a b
        have hL := (hfr_germ (m + n) ((twistMulHom e i₀ hi₀ m n).app (Uj.ι ''ᵁ V)
          (OAI.MaximalSeshadri.TensorPure.pure _ _ (Uj.ι ''ᵁ V) a b))).trans (by rw [hmul_val])
        have hR : Z.germToFunctionField (Uj.ι ''ᵁ V) ((Uj.ι.appIso V).inv
            (eq.hom.app V (OAI.MaximalSeshadri.TensorPure.pure _ _ (Uj.ι ''ᵁ V) a b))) =
            (a.val * ((transUnit e i₀ hi₀ j inferInstance ^ m : Z.functionFieldˣ) : Z.functionField)) *
            (b.val * ((transUnit e i₀ hi₀ j inferInstance ^ n : Z.functionFieldˣ) : Z.functionField)) := by
          let ma : Γ(Uj.toScheme, V) := (eM.hom.app V a : Γ(Uj.toScheme, V))
          let nb : Γ(Uj.toScheme, V) := (eN.hom.app V b : Γ(Uj.toScheme, V))
          have hstep : eq.hom.app V (OAI.MaximalSeshadri.TensorPure.pure _ _ (Uj.ι ''ᵁ V) a b) =
              ma * nb := by
            dsimp only [eq, Iso.trans_hom]
            change ((OAI.MaximalSeshadri.Geometry.moduleTensorUnit (structureSheaf Uj.toScheme)).hom.app V)
              (((OAI.MaximalSeshadri.Geometry.moduleTensorIso eM eN).hom.app V)
                (((OAI.MaximalSeshadri.Geometry.moduleTensorRestrict Uj _ _).hom.app V)
                  (OAI.MaximalSeshadri.TensorPure.pure _ _ (Uj.ι ''ᵁ V) a b))) = _
            rw [(Fact.out (p := OMA.R_wp_nagata_biran_conjecture_R2.H1)).1]
            have hmap := OAI.MaximalSeshadri.TensorPure.map_pure (X := Uj.toScheme)
              eM.hom eN.hom V a b
            exact (congrArg ((OAI.MaximalSeshadri.Geometry.moduleTensorUnit (structureSheaf Uj.toScheme)).hom.app V) hmap).trans
              ((Fact.out (p := OMA.R_wp_nagata_biran_conjecture_R2.H1)).2.1 (structureSheaf Uj.toScheme) V ma nb)
          rw [hstep]
          change Z.germToFunctionField (Uj.ι ''ᵁ V) ((Uj.ι.appIso V).inv (ma * nb)) = _
          rw [map_mul, map_mul, hfr_germ m a, hfr_germ n b]
        have hcomp_app : ((Scheme.Modules.restrictFunctor Uj.ι).map (twistMulHom e i₀ hi₀ m n) ≫ eMN.hom).app V
            (OAI.MaximalSeshadri.TensorPure.pure _ _ (Uj.ι ''ᵁ V) a b) =
            (eMN.hom.app V) ((twistMulHom e i₀ hi₀ m n).app (Uj.ι ''ᵁ V)
              (OAI.MaximalSeshadri.TensorPure.pure _ _ (Uj.ι ''ᵁ V) a b)) := rfl
        rw [hcomp_app, hL, hR, zpow_add, Units.val_mul]; ring
      · have hW : ¬ Nonempty (Uj.ι ''ᵁ V : Z.Opens) := by
          rintro ⟨_, y, hy, _⟩; exact hV ⟨⟨y, hy⟩⟩
        haveI : Subsingleton Γ(Z, Uj.ι ''ᵁ V) := subsingleton_sections_of_not_nonempty hW
        haveI : Subsingleton Γ(Uj.toScheme, V) :=
          (Uj.ι.appIso V).commRingCatIsoToRingEquiv.symm.toEquiv.subsingleton
        exact Subsingleton.elim _ _
    haveI : IsIso ((Scheme.Modules.restrictFunctor Uj.ι).map (twistMulHom e i₀ hi₀ m n) ≫ eMN.hom) := by
      rw [hcomm]; exact Iso.isIso_hom _
    haveI : IsIso eMN.hom := Iso.isIso_hom _
    exact (isIso_comp_right_iff _ eMN.hom).mp inferInstance
  exact asIso (twistMulHom e i₀ hi₀ m n)
/-- Canonical morphism `O_Z ⟶ O_Z(0)`. -/
public def O0Hom (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) :
    structureSheaf Z ⟶ twistSheaf e i₀ hi₀ 0 where
  val := {
    app := fun V => ModuleCat.ofHom
      { toFun := fun r =>
          ⟨if hV : Nonempty V.unop then Z.germToFunctionField V.unop r else 0,
           fun h => dif_neg h,
           fun k hk => by
             haveI hV : Nonempty V.unop := ⟨⟨hk.some.1, hk.some.2.1⟩⟩
             refine ⟨Z.presheaf.map (homOfLE (inf_le_left : V.unop ⊓ chart e k ≤ V.unop)).op r, ?_⟩
             rw [dif_pos hV, zpow_zero, mul_one]
             exact TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE inf_le_left) (genericPoint Z) _ r⟩
        map_add' := fun r s => TwistSec.ext <| by
          change (if hV : Nonempty V.unop then Z.germToFunctionField V.unop (r + s) else 0) =
            (if hV : Nonempty V.unop then Z.germToFunctionField V.unop r else 0) +
            (if hV : Nonempty V.unop then Z.germToFunctionField V.unop s else 0)
          by_cases hV : Nonempty V.unop
          · letI := hV; simp only [dif_pos hV]; exact map_add (Z.germToFunctionField V.unop).hom r s
          · simp [hV]
        map_smul' := fun r s => TwistSec.ext <| by
          change (if hV : Nonempty V.unop then Z.germToFunctionField V.unop (r * s) else 0) =
            (if hV : Nonempty V.unop then Z.germToFunctionField V.unop r *
              (if hV' : Nonempty V.unop then Z.germToFunctionField V.unop s else 0) else 0)
          by_cases hV : Nonempty V.unop
          · letI := hV; simp only [dif_pos hV]; exact map_mul (Z.germToFunctionField V.unop).hom r s
          · simp [hV] }
    naturality := fun {V W} f => by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro r; apply TwistSec.ext
      dsimp only [structureSheaf, twistSheaf, twistPresheaf, SheafOfModules.unit]
      change (if hW : Nonempty W.unop then Z.germToFunctionField W.unop (Z.presheaf.map f r) else 0) =
        (if Nonempty W.unop then (if hV : Nonempty V.unop then Z.germToFunctionField V.unop r else 0) else 0)
      by_cases hW : Nonempty W.unop
      · haveI hV : Nonempty V.unop := ⟨⟨hW.some.1, f.unop.le hW.some.2⟩⟩
        simp only [if_pos hW, dif_pos hW, dif_pos hV]
        exact TopCat.Presheaf.germ_res_apply Z.presheaf f.unop (genericPoint Z) _ r
      · simp only [if_neg hW, dif_neg hW] }
/-- **Bridge 2c:** `O_Z(1)^⊗n ≅ O_Z(n)` for every `n : ℕ`. -/
public def O1PowIso (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) : ∀ n : ℕ,
    ((O1 e i₀ hi₀).pow n).sheaf ≅ twistSheaf e i₀ hi₀ n
  | 0 => by
    have hIso : IsIso (O0Hom e i₀ hi₀) := by
      apply OAI.MaximalSeshadri.ModuleLocal.isIso_of_local
      intro x
      have hx : x ∈ ⨆ j : Fin (N + 1), chart e j := by rw [iSup_chart]; trivial
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
      refine ⟨chart e j, hj, ?_⟩
      let Uj := chart e j
      letI : Nonempty Uj := ⟨⟨x, hj⟩⟩
      let fr := twistFrame e i₀ hi₀ 0 j inferInstance
      have heq : (Scheme.Modules.restrictFunctor Uj.ι).map (O0Hom e i₀ hi₀) ≫ fr.hom =
          (Scheme.Modules.restrictUnitIso Uj.ι).hom := by
        apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
        by_cases hV : Nonempty V.unop
        · haveI hW : Nonempty (Uj.ι ''ᵁ V.unop : Z.Opens) := ⟨⟨Uj.ι hV.some.1, ⟨hV.some.1, hV.some.2, rfl⟩⟩⟩
          have hsub : Uj.ι ''ᵁ V.unop ≤ Uj := by rintro _ ⟨y, _, rfl⟩; exact y.2
          have heqU : (Uj.ι ''ᵁ V.unop) ⊓ Uj = Uj.ι ''ᵁ V.unop := inf_eq_left.mpr hsub
          haveI : Nonempty ((Uj.ι ''ᵁ V.unop) ⊓ Uj : Z.Opens) := heqU.symm ▸ hW
          let rZ : Γ(Z, Uj.ι ''ᵁ V.unop) := r
          have hLHS : ((Scheme.Modules.restrictFunctor Uj.ι).map (O0Hom e i₀ hi₀) ≫ fr.hom).val.app V r =
              (Uj.ι.appIso V.unop).hom (Z.presheaf.map (eqToHom heqU.symm).op
                (((O0Hom e i₀ hi₀).app (Uj.ι ''ᵁ V.unop) rZ).mem_chart j (heqU.symm ▸ hW)).choose) := by
            change (Uj.ι.appIso V.unop).hom (if hV' : Nonempty V.unop then _ else 0) = _
            rw [dif_pos hV]; rfl
          have hRHS : ((Scheme.Modules.restrictUnitIso Uj.ι).hom.val.app V) r =
              (Uj.ι.appIso V.unop).hom rZ := rfl
          refine hLHS.trans (Eq.trans ?_ hRHS.symm)
          apply congrArg (Uj.ι.appIso V.unop).hom
          apply Z.germToFunctionField_injective (Uj.ι ''ᵁ V.unop)
          rw [TopCat.Presheaf.germ_res_apply Z.presheaf (eqToHom heqU.symm) (genericPoint Z) _ _]
          have hspec := (((O0Hom e i₀ hi₀).app (Uj.ι ''ᵁ V.unop) rZ).mem_chart j (heqU.symm ▸ hW)).choose_spec
          rw [hspec, zpow_zero, mul_one]
          dsimp only [O0Hom]; exact dif_pos hW
        · have hW : ¬ Nonempty (Uj.ι ''ᵁ V.unop : Z.Opens) := by
            rintro ⟨_, y, hy, _⟩; exact hV ⟨⟨y, hy⟩⟩
          haveI : Subsingleton Γ(Z, Uj.ι ''ᵁ V.unop) := subsingleton_sections_of_not_nonempty hW
          have hsubU : Subsingleton Γ(Uj.toScheme, V.unop) :=
            (Uj.ι.appIso V.unop).commRingCatIsoToRingEquiv.symm.toEquiv.subsingleton
          exact @Subsingleton.elim Γ(Uj.toScheme, V.unop) hsubU _ _
      haveI : IsIso ((Scheme.Modules.restrictFunctor Uj.ι).map (O0Hom e i₀ hi₀) ≫ fr.hom) := by
        rw [heq]; exact Iso.isIso_hom _
      haveI : IsIso fr.hom := Iso.isIso_hom _
      exact (isIso_comp_right_iff _ fr.hom).mp inferInstance
    exact @asIso _ _ _ _ (O0Hom e i₀ hi₀) hIso
  | n + 1 =>
    OAI.MaximalSeshadri.Geometry.moduleTensorIso (Iso.refl _) (O1PowIso i₀ hi₀ n) ≪≫
      twistMulIso e i₀ hi₀ 1 n ≪≫
      eqToIso (by congr 1; push_cast; ring)
/-- **Bridge 2a:** `O_Z(1)` is ample on `Z`. -/
theorem O1_isAmple [CompactSpace Z] (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) :
    (O1 e i₀ hi₀).IsAmple := by
  let I := {j : Fin (N + 1) // Nonempty (chart e j)}
  refine (Fact.out (p := OMA.R_wp_nagata_biran_conjecture_R2.H1)).2.2.2.2.2 (O1 e i₀ hi₀) (ι := I)
    (fun j => O1Section e i₀ hi₀ j.1) ?_ ?_
  · rw [eq_top_iff]; intro z _
    have hz : z ∈ ⨆ k : Fin (N + 1), chart e k := by rw [iSup_chart]; trivial
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hz
    apply Opens.mem_iSup.mpr
    refine ⟨⟨k, ⟨⟨z, hk⟩⟩⟩, ?_⟩
    change z ∈ sectionOpen Z (O1Section e i₀ hi₀ k)
    rwa [sectionOpen_O1Section e i₀ hi₀ k ⟨⟨z, hk⟩⟩]
  · intro j
    change IsAffineOpen (sectionOpen Z (O1Section e i₀ hi₀ j.1))
    rw [sectionOpen_O1Section e i₀ hi₀ j.1 j.2]
    exact isAffineOpen_chart e j.1
end
end NagataTwist
/-!
Pullback compatibility for `NagataTwist.O1`:
- `changeBaseIso`: `twistSheaf e i₀ hi₀ 1 ≅ twistSheaf e j₀ hj₀ 1` (changing base chart).
- `O1PullbackIso`: for any closed immersion `j : C ⟶ Z` of integral schemes over `ℙ^N_ℂ`,
  `(Scheme.Modules.pullback j).obj (twistSheaf e i₀ hi₀ 1) ≅ twistSheaf (j ≫ e) j₀ hj₀ 1`.
- `O1PullbackPowIso`: `((O1 e i₀ hi₀).pullback j).pow n ≅ (O1 (j ≫ e) j₀ hj₀).pow n`.
-/
namespace NagataPullback
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.MaximalSeshadri.Geometry OAI.MaximalSeshadri.Frames
open NagataTwist
open scoped AlgebraicGeometry Classical
noncomputable section
variable [_hR2_1 : Fact OMA.R_wp_nagata_biran_conjecture_R2.H1]
private lemma inter_nonempty {Z : Scheme} [IsIntegral Z] (U V : Z.Opens)
    (hU : Nonempty U) (hV : Nonempty V) : Nonempty (U ⊓ V : Z.Opens) := by
  have h := PreirreducibleSpace.isPreirreducible_univ (X := Z) U V U.isOpen V.isOpen
    ⟨hU.some.1, trivial, hU.some.2⟩ ⟨hV.some.1, trivial, hV.some.2⟩
  obtain ⟨z, _, hzU, hzV⟩ := h
  exact ⟨⟨z, hzU, hzV⟩⟩
/-- Any nonempty open set of an integral scheme contains the generic point. -/
lemma genericPoint_mem_of_nonempty {Z : Scheme} [IsIntegral Z] (U : Z.Opens) (hU : Nonempty U) :
    genericPoint Z ∈ U := by
  have hspec : IsGenericPoint (genericPoint Z) Set.univ := genericPoint_spec Z
  exact (hspec.mem_open_set_iff U.isOpen).mpr ⟨hU.some.1, trivial, hU.some.2⟩
/-- `j.appLE` pulls back `chartRatio e a b` to `chartRatio (j ≫ e) a b`. -/
lemma map_chartRatio {C Z : Scheme} {N : ℕ}
    (j : C ⟶ Z) (e : Z ⟶ complexProjectiveSpace N) (a b : Fin (N + 1)) :
    j.appLE (chart e b) (chart (j ≫ e) b) le_rfl (chartRatio e a b) =
      chartRatio (j ≫ e) a b := by
  unfold chartRatio
  have h1 := Scheme.Hom.comp_app j e (projChart N b)
  have h2 : j.appLE (e ⁻¹ᵁ projChart N b) (j ⁻¹ᵁ (e ⁻¹ᵁ projChart N b)) le_rfl =
      j.app (e ⁻¹ᵁ projChart N b) := by
    simp [Scheme.Hom.appLE]
  have h3 : e.appLE (projChart N b) (chart e b) le_rfl = e.app (projChart N b) := by
    dsimp only [Scheme.Hom.appLE]
    have hid : homOfLE (le_rfl : e ⁻¹ᵁ projChart N b ≤ e ⁻¹ᵁ projChart N b) = 𝟙 _ := Subsingleton.elim _ _
    change e.app (projChart N b) ≫ Z.presheaf.map (homOfLE (le_rfl : e ⁻¹ᵁ projChart N b ≤ e ⁻¹ᵁ projChart N b)).op = _
    rw [hid, op_id, Z.presheaf.map_id, Category.comp_id]
  have h4 : (j ≫ e).appLE (projChart N b) (chart (j ≫ e) b) le_rfl = (j ≫ e).app (projChart N b) := by
    dsimp only [Scheme.Hom.appLE]
    have hid : homOfLE (le_rfl : (j ≫ e) ⁻¹ᵁ projChart N b ≤ (j ≫ e) ⁻¹ᵁ projChart N b) = 𝟙 _ := Subsingleton.elim _ _
    change (j ≫ e).app (projChart N b) ≫ C.presheaf.map (homOfLE (le_rfl : (j ≫ e) ⁻¹ᵁ projChart N b ≤ (j ≫ e) ⁻¹ᵁ projChart N b)).op = _
    rw [hid, op_id, C.presheaf.map_id, Category.comp_id]
  exact congrArg (fun g => g (projRatio N a b))
    (show e.appLE (projChart N b) (chart e b) le_rfl ≫ j.appLE (chart e b) (chart (j ≫ e) b) le_rfl =
      (j ≫ e).appLE (projChart N b) (chart (j ≫ e) b) le_rfl by
      rw [h3, h4]
      exact (congrArg (e.app (projChart N b) ≫ ·) h2).trans h1.symm)
/-- Naturality of `appLE` with restriction maps. -/
lemma map_appLE_res {C Z : Scheme} (j : C ⟶ Z)
    {U₁ U₂ : Z.Opens} {V₁ V₂ : C.Opens}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) (h1 : V₁ ≤ j ⁻¹ᵁ U₁) (h2 : V₂ ≤ j ⁻¹ᵁ U₂)
    (s : Γ(Z, U₂)) :
    j.appLE U₁ V₁ h1 (Z.presheaf.map (homOfLE hU).op s) =
      C.presheaf.map (homOfLE hV).op (j.appLE U₂ V₂ h2 s) := by
  have hA := Scheme.Hom.map_appLE j h1 (homOfLE hU).op
  have hB := Scheme.Hom.appLE_map j h2 (homOfLE hV).op
  exact congrArg (fun g => g s) (hA.trans hB.symm)
/-- Changing the base chart `i₀ → j₀` multiplies sections by `transUnit i₀ j₀`. -/
public def changeBaseIso {Z : Scheme} [IsIntegral Z] {N : ℕ}
    (e : Z ⟶ complexProjectiveSpace N) [IsClosedImmersion e]
    (i₀ j₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) (hj₀ : genericPoint Z ∈ chart e j₀) :
    twistSheaf e i₀ hi₀ 1 ≅ twistSheaf e j₀ hj₀ 1 := by
  letI : Nonempty (chart e i₀) := ⟨⟨genericPoint Z, hi₀⟩⟩
  letI : Nonempty (chart e j₀) := ⟨⟨genericPoint Z, hj₀⟩⟩
  let t : Z.functionFieldˣ := transUnit e i₀ hi₀ j₀ inferInstance
  have ht_mul (k : Fin (N + 1)) (hk : Nonempty (chart e k)) :
      (t⁻¹ : Z.functionFieldˣ) * transUnit e i₀ hi₀ k hk = transUnit e j₀ hj₀ k hk := by
    letI := hk
    apply Units.ext
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
    have h1 := chartRatio_germ_eq e i₀ hi₀ j₀ k inferInstance hk
    have h2 : Z.germToFunctionField (chart e k) (chartRatio e j₀ k) =
        (transUnit e j₀ hj₀ k hk : Z.functionField) := rfl
    exact h1.symm.trans h2
  refine {
    hom := ⟨{
      app := fun V => ModuleCat.ofHom
        { toFun := fun a =>
            ⟨a.val * (t : Z.functionField),
             fun h => by simp [a.val_eq_zero h],
             fun k hk => by
               letI : Nonempty (chart e k) := ⟨⟨hk.some.1, hk.some.2.2⟩⟩
               obtain ⟨sa, hsa⟩ := a.mem_chart k hk
               refine ⟨sa, ?_⟩
               rw [hsa, zpow_one, zpow_one, mul_assoc]
               congr 1
               have h := congrArg (fun u : Z.functionFieldˣ => (t : Z.functionField) * (u : Z.functionField)) (ht_mul k inferInstance)
               simpa [mul_assoc] using h⟩
          map_add' := fun a b => TwistSec.ext (add_mul _ _ _)
          map_smul' := fun r a => TwistSec.ext <| by
            by_cases hV : Nonempty V.unop
            · change (if h : Nonempty V.unop then Z.germToFunctionField V.unop r * a.val else 0) * _ =
                (if h : Nonempty V.unop then Z.germToFunctionField V.unop r * (a.val * _) else 0)
              simp only [dif_pos hV, mul_assoc]
            · change (if h : Nonempty V.unop then _ else 0) * _ =
                (if h : Nonempty V.unop then _ else 0)
              simp only [dif_neg hV, zero_mul] }
      naturality := fun {V W} f => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; apply TwistSec.ext
        change (if Nonempty W.unop then a.val else 0) * (t : Z.functionField) =
          if Nonempty W.unop then a.val * (t : Z.functionField) else 0
        by_cases hW : Nonempty W.unop <;> simp [hW] }⟩
    inv := ⟨{
      app := fun V => ModuleCat.ofHom
        { toFun := fun b =>
            ⟨b.val * ((t⁻¹ : Z.functionFieldˣ) : Z.functionField),
             fun h => by simp [b.val_eq_zero h],
             fun k hk => by
               letI : Nonempty (chart e k) := ⟨⟨hk.some.1, hk.some.2.2⟩⟩
               obtain ⟨sb, hsb⟩ := b.mem_chart k hk
               refine ⟨sb, ?_⟩
               rw [hsb, zpow_one, zpow_one, mul_assoc]
               congr 1
               have h := congrArg Units.val (ht_mul k inferInstance)
               simpa [Units.val_mul] using h.symm⟩
          map_add' := fun a b => TwistSec.ext (add_mul _ _ _)
          map_smul' := fun r a => TwistSec.ext <| by
            by_cases hV : Nonempty V.unop
            · change (if h : Nonempty V.unop then Z.germToFunctionField V.unop r * a.val else 0) * _ =
                (if h : Nonempty V.unop then Z.germToFunctionField V.unop r * (a.val * _) else 0)
              simp only [dif_pos hV, mul_assoc]
            · change (if h : Nonempty V.unop then _ else 0) * _ =
                (if h : Nonempty V.unop then _ else 0)
              simp only [dif_neg hV, zero_mul] }
      naturality := fun {V W} f => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; apply TwistSec.ext
        change (if Nonempty W.unop then a.val else 0) * ((t⁻¹ : Z.functionFieldˣ) : Z.functionField) =
          if Nonempty W.unop then a.val * ((t⁻¹ : Z.functionFieldˣ) : Z.functionField) else 0
        by_cases hW : Nonempty W.unop <;> simp [hW] }⟩
    hom_inv_id := by
      apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; apply TwistSec.ext
      change (a.val * (t : Z.functionField)) * ((t⁻¹ : Z.functionFieldˣ) : Z.functionField) = a.val
      rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    inv_hom_id := by
      apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro b; apply TwistSec.ext
      change (b.val * ((t⁻¹ : Z.functionFieldˣ) : Z.functionField)) * (t : Z.functionField) = b.val
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one] }
/-- Lift `modulePow` across a sheaf isomorphism. -/
public def modulePowIso {X : Scheme} {M N : X.Modules} (e : M ≅ N) : ∀ n : ℕ,
    modulePow X M n ≅ modulePow X N n
  | 0 => Iso.refl _
  | n + 1 => moduleTensorIso e (modulePowIso e n)
/-- Helper: `coefficient (twistFrame e i₀ hi₀ 1 k _) (restrictSection U_k.ι (O1Section e i₀ hi₀ k)) = 1`. -/
lemma coefficient_twistFrame_O1Section {Z : Scheme} [IsIntegral Z] {N : ℕ}
    (e : Z ⟶ complexProjectiveSpace N) [IsClosedImmersion e]
    (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀)
    (k : Fin (N + 1)) (hk : Nonempty (chart e k)) :
    coefficient (twistFrame e i₀ hi₀ 1 k hk)
      (restrictSection (chart e k).ι (O1Section e i₀ hi₀ k)) = 1 := by
  letI : Nonempty (chart e i₀) := ⟨⟨genericPoint Z, hi₀⟩⟩
  letI := hk
  let Uk : Z.Opens := chart e k
  haveI htop_ne : Nonempty (⊤ : Uk.toScheme.Opens) := ⟨⟨hk.some, trivial⟩⟩
  haveI himg_ne : Nonempty (Uk.ι ''ᵁ ⊤ : Z.Opens) := ⟨⟨Uk.ι hk.some, ⟨hk.some, trivial, rfl⟩⟩⟩
  have hres1 : (Scheme.Modules.restrictUnitIso Uk.ι).inv.app ⊤ (1 : Γ(Uk.toScheme, ⊤)) =
      (1 : Γ(Z, Uk.ι ''ᵁ ⊤)) :=
    map_one (Uk.ι.appIso ⊤).inv.hom
  have hval := O1Section_app_val e i₀ hi₀ k (Uk.ι ''ᵁ ⊤) himg_ne (1 : Γ(Z, Uk.ι ''ᵁ ⊤))
  rw [map_one, one_mul] at hval
  apply (ConcreteCategory.bijective_of_isIso (Uk.ι.appIso ⊤).inv).1
  rw [map_one]
  apply Z.germToFunctionField_injective (Uk.ι ''ᵁ ⊤)
  rw [map_one]
  have hgerm_k : Z.germToFunctionField (Uk.ι ''ᵁ ⊤)
      ((Uk.ι.appIso ⊤).inv (coefficient (twistFrame e i₀ hi₀ 1 k hk)
        (restrictSection Uk.ι (O1Section e i₀ hi₀ k)))) =
      ((O1Section e i₀ hi₀ k).app (Uk.ι ''ᵁ ⊤) (1 : Γ(Z, Uk.ι ''ᵁ ⊤))).val *
        ((transUnit e i₀ hi₀ k hk : Z.functionFieldˣ) ^ (1 : ℤ) : Z.functionField) := by
    change Z.germToFunctionField (Uk.ι ''ᵁ ⊤)
      ((Uk.ι.appIso ⊤).inv ((twistFrame e i₀ hi₀ 1 k hk).hom.app ⊤
        ((O1Section e i₀ hi₀ k).app (Uk.ι ''ᵁ ⊤)
          ((Scheme.Modules.restrictUnitIso Uk.ι).inv.app ⊤ (1 : Γ(Uk.toScheme, ⊤)))))) = _
    rw [hres1]
    have htf : ∀ a : TwistSec e i₀ hi₀ 1 (Uk.ι ''ᵁ ⊤),
        Z.germToFunctionField (Uk.ι ''ᵁ ⊤)
          ((Uk.ι.appIso ⊤).inv ((twistFrame e i₀ hi₀ 1 k hk).hom.app ⊤ a)) =
        a.val * ((transUnit e i₀ hi₀ k hk : Z.functionFieldˣ) ^ (1 : ℤ) : Z.functionField) := by
      intro a
      dsimp only [twistFrame]
      have hcancel := (Uk.ι.appIso ⊤).hom_inv_id_apply
        (if hV : Nonempty (⊤ : Uk.toScheme.Opens) then
          Z.presheaf.map (eqToHom (inf_eq_left.mpr (by rintro _ ⟨x, _, rfl⟩; exact x.2 : Uk.ι ''ᵁ ⊤ ≤ Uk)).symm).op
            (a.mem_chart k ((inf_eq_left.mpr (by rintro _ ⟨x, _, rfl⟩; exact x.2 : Uk.ι ''ᵁ ⊤ ≤ Uk)).symm ▸
              (⟨⟨hk.some.1, ⟨hk.some, trivial, rfl⟩, hk.some.2⟩⟩ : Nonempty ((Uk.ι ''ᵁ ⊤) ⊓ Uk : Z.Opens)))).choose
         else 0)
      change Z.germToFunctionField (Uk.ι ''ᵁ ⊤) ((Uk.ι.appIso ⊤).inv ((Uk.ι.appIso ⊤).hom _)) = _
      rw [(Uk.ι.appIso ⊤).hom_inv_id_apply, dif_pos htop_ne]
      have hsub : Uk.ι ''ᵁ ⊤ ≤ Uk := by rintro _ ⟨x, _, rfl⟩; exact x.2
      have hW : Nonempty ((Uk.ι ''ᵁ ⊤) ⊓ Uk : Z.Opens) :=
        ⟨⟨hk.some.1, ⟨hk.some, trivial, rfl⟩, hk.some.2⟩⟩
      have heq : (Uk.ι ''ᵁ ⊤) ⊓ Uk = Uk.ι ''ᵁ ⊤ := inf_eq_left.mpr hsub
      have hmem := a.mem_chart k (heq.symm ▸ hW)
      haveI : Nonempty ((Uk.ι ''ᵁ ⊤) ⊓ Uk : Z.Opens) := heq.symm ▸ hW
      have hg : Z.germToFunctionField (Uk.ι ''ᵁ ⊤) (Z.presheaf.map (eqToHom heq.symm).op hmem.choose) =
          Z.germToFunctionField ((Uk.ι ''ᵁ ⊤) ⊓ Uk) hmem.choose :=
        TopCat.Presheaf.germ_res_apply Z.presheaf (eqToHom heq.symm) (genericPoint Z) _ hmem.choose
      exact hg.trans hmem.choose_spec
    exact htf _
  rw [hgerm_k, hval, zpow_one]
  rw [chartRatio_germ_eq e i₀ hi₀ k i₀ hk inferInstance, transUnit_self e i₀ hi₀,
    mul_one]
  exact inv_mul_cancel₀ (Units.ne_zero _)
/-- A global section with unit coefficient in a frame is an isomorphism. -/
lemma isIso_of_coefficient_eq_one {X : Scheme} {M : X.Modules} (e : M ≅ O X) (s : O X ⟶ M)
    (h : coefficient e s = 1) : IsIso s := by
  have heq : s ≫ e.hom = 𝟙 (O X) :=
    endValue_injective (h.trans endValue_id.symm)
  have hs : s = e.inv := by
    calc s = s ≫ e.hom ≫ e.inv := by simp
      _ = (s ≫ e.hom) ≫ e.inv := (Category.assoc _ _ _).symm
      _ = e.inv := by rw [heq, Category.id_comp]
  rw [hs]; infer_instance
/-- Underlying function of `O_Z(1) ⟶ j_* O_C(1)` using base chart `j₀`. -/
private def adjVal {C Z : Scheme} [IsIntegral C] [IsIntegral Z] {N : ℕ}
    (j : C ⟶ Z) [IsClosedImmersion j]
    (e : Z ⟶ complexProjectiveSpace N) [IsClosedImmersion e]
    (j₀ : Fin (N + 1)) (hj₀ : genericPoint C ∈ chart (j ≫ e) j₀)
    (hj₀Z : genericPoint Z ∈ chart e j₀)
    (V : Z.Opens) (a : TwistSec e j₀ hj₀Z 1 V) : TwistSec (j ≫ e) j₀ hj₀ 1 (j ⁻¹ᵁ V) :=
  letI : Nonempty (chart e j₀) := ⟨⟨genericPoint Z, hj₀Z⟩⟩
  letI : Nonempty (chart (j ≫ e) j₀) := ⟨⟨genericPoint C, hj₀⟩⟩
  if hV : Nonempty (j ⁻¹ᵁ V : C.Opens) then
    letI := hV
    let W₀ : C.Opens := j ⁻¹ᵁ V ⊓ chart (j ≫ e) j₀
    have hW₀ : Nonempty W₀ := inter_nonempty _ _ hV inferInstance
    letI := hW₀
    have hVj₀ : Nonempty (V ⊓ chart e j₀ : Z.Opens) := ⟨⟨j hW₀.some.1, hW₀.some.2.1, hW₀.some.2.2⟩⟩
    let s₀ : Γ(Z, V ⊓ chart e j₀) := (a.mem_chart j₀ hVj₀).choose
    let t₀ : Γ(C, W₀) := j.appLE (V ⊓ chart e j₀) W₀ (fun _ hx => hx) s₀
    ⟨C.germToFunctionField W₀ t₀,
     fun h => absurd hV h,
     fun k hk => by
       letI : Nonempty (j ⁻¹ᵁ V ⊓ chart (j ≫ e) k : C.Opens) := hk
       let Wk : C.Opens := j ⁻¹ᵁ V ⊓ chart (j ≫ e) k
       have hCk : Nonempty (chart (j ≫ e) k) := ⟨⟨hk.some.1, hk.some.2.2⟩⟩
       have hZk : Nonempty (chart e k) := ⟨⟨j hk.some.1, hk.some.2.2⟩⟩
       have hVk : Nonempty (V ⊓ chart e k : Z.Opens) := ⟨⟨j hk.some.1, hk.some.2.1, hk.some.2.2⟩⟩
       letI := hCk; letI := hZk; letI := hVj₀; letI := hVk
       let sk : Γ(Z, V ⊓ chart e k) := (a.mem_chart k hVk).choose
       refine ⟨j.appLE (V ⊓ chart e k) Wk (fun _ hx => hx) sk, ?_⟩
       let W₀k : C.Opens := W₀ ⊓ Wk
       have hW₀k : Nonempty W₀k := inter_nonempty W₀ Wk hW₀ hk
       letI := hW₀k
       let V₀k : Z.Opens := (V ⊓ chart e j₀) ⊓ (V ⊓ chart e k)
       have hV₀k : Nonempty V₀k := ⟨⟨j hW₀k.some.1, hW₀k.some.2.1, hW₀k.some.2.2⟩⟩
       letI := hV₀k
       have hZ_eq : Z.presheaf.map (homOfLE (inf_le_right : V₀k ≤ V ⊓ chart e k)).op sk =
           Z.presheaf.map (homOfLE (inf_le_left : V₀k ≤ V ⊓ chart e j₀)).op s₀ *
           Z.presheaf.map (homOfLE (inf_le_right.trans inf_le_right : V₀k ≤ chart e k)).op (chartRatio e j₀ k) := by
         apply Z.germToFunctionField_injective V₀k
         rw [map_mul,
           TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE inf_le_right) (genericPoint Z) _ sk,
           TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE inf_le_left) (genericPoint Z) _ s₀,
           TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE (inf_le_right.trans inf_le_right)) (genericPoint Z) _ (chartRatio e j₀ k),
           (a.mem_chart k hVk).choose_spec, (a.mem_chart j₀ hVj₀).choose_spec,
           zpow_one, zpow_one, transUnit_self e j₀ hj₀Z, mul_one,
           chartRatio_germ_eq e j₀ hj₀Z j₀ k inferInstance hZk,
           transUnit_self e j₀ hj₀Z, inv_one, one_mul]
       have hC_eq := congrArg (j.appLE V₀k W₀k (fun _ hx => hx)) hZ_eq
       rw [map_mul] at hC_eq
       rw [map_appLE_res j (inf_le_right : V₀k ≤ V ⊓ chart e k) (inf_le_right : W₀k ≤ Wk) (fun _ hx => hx) (fun _ hx => hx) sk,
         map_appLE_res j (inf_le_left : V₀k ≤ V ⊓ chart e j₀) (inf_le_left : W₀k ≤ W₀) (fun _ hx => hx) (fun _ hx => hx) s₀,
         map_appLE_res j (inf_le_right.trans inf_le_right : V₀k ≤ chart e k) (inf_le_right.trans inf_le_right : W₀k ≤ chart (j ≫ e) k) (fun _ hx => hx) le_rfl (chartRatio e j₀ k),
         map_chartRatio j e j₀ k] at hC_eq
       have hg := congrArg (C.germToFunctionField W₀k) hC_eq
       rw [map_mul,
         TopCat.Presheaf.germ_res_apply C.presheaf (homOfLE (inf_le_right : W₀k ≤ Wk)) (genericPoint C) _ _,
         TopCat.Presheaf.germ_res_apply C.presheaf (homOfLE (inf_le_left : W₀k ≤ W₀)) (genericPoint C) _ _,
         TopCat.Presheaf.germ_res_apply C.presheaf (homOfLE (inf_le_right.trans inf_le_right : W₀k ≤ chart (j ≫ e) k)) (genericPoint C) _ _] at hg
       exact hg.trans (by rw [zpow_one]; rfl)⟩
  else 0
private lemma adjVal_eq {C Z : Scheme} [IsIntegral C] [IsIntegral Z] {N : ℕ}
    (j : C ⟶ Z) [IsClosedImmersion j]
    (e : Z ⟶ complexProjectiveSpace N) [IsClosedImmersion e]
    (j₀ : Fin (N + 1)) (hj₀ : genericPoint C ∈ chart (j ≫ e) j₀)
    (hj₀Z : genericPoint Z ∈ chart e j₀)
    (V : Z.Opens) (a : TwistSec e j₀ hj₀Z 1 V) (hV : Nonempty (j ⁻¹ᵁ V : C.Opens))
    (s : Γ(Z, V ⊓ chart e j₀))
    (hs :
      letI : Nonempty (chart (j ≫ e) j₀) := ⟨⟨genericPoint C, hj₀⟩⟩
      haveI hW₀ : Nonempty (j ⁻¹ᵁ V ⊓ chart (j ≫ e) j₀ : C.Opens) := inter_nonempty _ _ hV inferInstance
      haveI hVj₀ : Nonempty (V ⊓ chart e j₀ : Z.Opens) := ⟨⟨j hW₀.some.1, hW₀.some.2.1, hW₀.some.2.2⟩⟩
      Z.germToFunctionField (V ⊓ chart e j₀) s = a.val) :
    letI : Nonempty (chart (j ≫ e) j₀) := ⟨⟨genericPoint C, hj₀⟩⟩
    letI hW₀ : Nonempty (j ⁻¹ᵁ V ⊓ chart (j ≫ e) j₀ : C.Opens) := inter_nonempty _ _ hV inferInstance
    (adjVal j e j₀ hj₀ hj₀Z V a).val = C.germToFunctionField (j ⁻¹ᵁ V ⊓ chart (j ≫ e) j₀)
      (j.appLE (V ⊓ chart e j₀) (j ⁻¹ᵁ V ⊓ chart (j ≫ e) j₀) (fun _ hx => hx) s) := by
  letI : Nonempty (chart e j₀) := ⟨⟨genericPoint Z, hj₀Z⟩⟩
  letI : Nonempty (chart (j ≫ e) j₀) := ⟨⟨genericPoint C, hj₀⟩⟩
  let hW₀ : Nonempty (j ⁻¹ᵁ V ⊓ chart (j ≫ e) j₀ : C.Opens) := inter_nonempty _ _ hV inferInstance
  letI := hW₀
  haveI hVj₀ : Nonempty (V ⊓ chart e j₀ : Z.Opens) := ⟨⟨j hW₀.some.1, hW₀.some.2.1, hW₀.some.2.2⟩⟩
  unfold adjVal; rw [dif_pos hV]
  have heq_s : (a.mem_chart j₀ hVj₀).choose = s := by
    apply Z.germToFunctionField_injective (V ⊓ chart e j₀)
    rw [(a.mem_chart j₀ hVj₀).choose_spec, zpow_one, transUnit_self e j₀ hj₀Z, mul_one, hs]
  exact congrArg (fun x => C.germToFunctionField _ (j.appLE _ _ _ x)) heq_s
private def adjHomDef {C Z : Scheme} [IsIntegral C] [IsIntegral Z] {N : ℕ}
    (j : C ⟶ Z) [IsClosedImmersion j]
    (e : Z ⟶ complexProjectiveSpace N) [IsClosedImmersion e]
    (j₀ : Fin (N + 1)) (hj₀ : genericPoint C ∈ chart (j ≫ e) j₀)
    (hj₀Z : genericPoint Z ∈ chart e j₀) :
    twistSheaf e j₀ hj₀Z 1 ⟶ (Scheme.Modules.pushforward j).obj (twistSheaf (j ≫ e) j₀ hj₀ 1) :=
  letI : Nonempty (chart e j₀) := ⟨⟨genericPoint Z, hj₀Z⟩⟩
  letI : Nonempty (chart (j ≫ e) j₀) := ⟨⟨genericPoint C, hj₀⟩⟩
  ⟨{ app := fun V =>
       letI : Module (C.ringCatSheaf.obj.obj (op (j ⁻¹ᵁ V.unop)))
           (TwistSec (j ≫ e) j₀ hj₀ 1 (j ⁻¹ᵁ V.unop)) :=
         instModuleTwistSecObj (j ≫ e) j₀ hj₀ 1 (op (j ⁻¹ᵁ V.unop))
       letI : Module (Z.ringCatSheaf.obj.obj V)
           (TwistSec (j ≫ e) j₀ hj₀ 1 (j ⁻¹ᵁ V.unop)) :=
         Module.compHom _ (j.app V.unop).hom
       ModuleCat.ofHom
         (R := Z.ringCatSheaf.obj.obj V)
         (X := TwistSec e j₀ hj₀Z 1 V.unop)
         (Y := TwistSec (j ≫ e) j₀ hj₀ 1 (j ⁻¹ᵁ V.unop))
       { toFun := adjVal j e j₀ hj₀ hj₀Z V.unop
         map_add' := fun a b => TwistSec.ext <| by
           by_cases hV : Nonempty (j ⁻¹ᵁ V.unop : C.Opens)
           · have hW₀ : Nonempty (j ⁻¹ᵁ V.unop ⊓ chart (j ≫ e) j₀ : C.Opens) := inter_nonempty _ _ hV inferInstance
             obtain ⟨w₀, hw₀⟩ := hW₀
             have hVj₀ : Nonempty (V.unop ⊓ chart e j₀ : Z.Opens) := ⟨⟨j w₀, hw₀.1, hw₀.2⟩⟩
             obtain ⟨sa, hsa'⟩ := a.mem_chart j₀ hVj₀
             obtain ⟨sb, hsb'⟩ := b.mem_chart j₀ hVj₀
             have hsa : Z.germToFunctionField (V.unop ⊓ chart e j₀) sa = a.val := by
               rw [zpow_one, transUnit_self e j₀ hj₀Z, mul_one] at hsa'; exact hsa'
             have hsb : Z.germToFunctionField (V.unop ⊓ chart e j₀) sb = b.val := by
               rw [zpow_one, transUnit_self e j₀ hj₀Z, mul_one] at hsb'; exact hsb'
             change (adjVal j e j₀ hj₀ hj₀Z V.unop (a + b)).val =
               (adjVal j e j₀ hj₀ hj₀Z V.unop a).val + (adjVal j e j₀ hj₀ hj₀Z V.unop b).val
             rw [adjVal_eq j e j₀ hj₀ hj₀Z V.unop (a + b) hV (sa + sb) (by rw [map_add, hsa, hsb]; rfl),
               adjVal_eq j e j₀ hj₀ hj₀Z V.unop a hV sa hsa,
               adjVal_eq j e j₀ hj₀ hj₀Z V.unop b hV sb hsb, map_add, map_add]
           · change (adjVal j e j₀ hj₀ hj₀Z V.unop (a + b)).val =
               (adjVal j e j₀ hj₀ hj₀Z V.unop a).val + (adjVal j e j₀ hj₀ hj₀Z V.unop b).val
             unfold adjVal; simp only [dif_neg hV]; exact (add_zero _).symm
         map_smul' := fun r a => TwistSec.ext <| by
           by_cases hV : Nonempty (j ⁻¹ᵁ V.unop : C.Opens)
           · obtain ⟨v, hv⟩ := hV
             have hW₀ : Nonempty (j ⁻¹ᵁ V.unop ⊓ chart (j ≫ e) j₀ : C.Opens) := inter_nonempty _ _ ⟨⟨v, hv⟩⟩ inferInstance
             obtain ⟨w₀, hw₀⟩ := hW₀
             have hVj₀ : Nonempty (V.unop ⊓ chart e j₀ : Z.Opens) := ⟨⟨j w₀, hw₀.1, hw₀.2⟩⟩
             have hV_ne : Nonempty V.unop := ⟨⟨j v, hv⟩⟩
             obtain ⟨sa, hsa'⟩ := a.mem_chart j₀ hVj₀
             have hsa : Z.germToFunctionField (V.unop ⊓ chart e j₀) sa = a.val := by
               rw [zpow_one, transUnit_self e j₀ hj₀Z, mul_one] at hsa'; exact hsa'
             let r' := Z.presheaf.map (homOfLE (inf_le_left : V.unop ⊓ chart e j₀ ≤ V.unop)).op r
             have hr' : Z.germToFunctionField (V.unop ⊓ chart e j₀) r' = Z.germToFunctionField V.unop r :=
               TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE inf_le_left) (genericPoint Z) _ r
             have hL := adjVal_eq j e j₀ hj₀ hj₀Z V.unop (r • a) ⟨⟨v, hv⟩⟩ (r' * sa) (by
               rw [map_mul, hr', hsa]
               change Z.germToFunctionField V.unop r * a.val =
                 if h : Nonempty V.unop then Z.germToFunctionField V.unop r * a.val else 0
               rw [dif_pos hV_ne])
             rw [hL, map_mul, map_mul]
             have hres_r := map_appLE_res j (inf_le_left : V.unop ⊓ chart e j₀ ≤ V.unop)
               (inf_le_left : j ⁻¹ᵁ V.unop ⊓ chart (j ≫ e) j₀ ≤ j ⁻¹ᵁ V.unop) (fun _ hx => hx) le_rfl r
             rw [hres_r,
               TopCat.Presheaf.germ_res_apply C.presheaf (homOfLE inf_le_left) (genericPoint C) _ _]
             change _ = if h : Nonempty (j ⁻¹ᵁ V.unop : C.Opens) then
               C.germToFunctionField (j ⁻¹ᵁ V.unop) (j.app V.unop r) * (adjVal j e j₀ hj₀ hj₀Z V.unop a).val else 0
             rw [dif_pos ⟨⟨v, hv⟩⟩, adjVal_eq j e j₀ hj₀ hj₀Z V.unop a ⟨⟨v, hv⟩⟩ sa hsa]
             congr 2; simp [Scheme.Hom.appLE]
           · unfold adjVal; rw [dif_neg hV]
             change (0 : C.functionField) = if h : Nonempty (j ⁻¹ᵁ V.unop : C.Opens) then _ else 0
             rw [dif_neg hV] }
     naturality := fun {V W} f => by
       apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; apply TwistSec.ext
       by_cases hW : Nonempty (j ⁻¹ᵁ W.unop : C.Opens)
       · obtain ⟨w, hw⟩ := hW
         have hV : Nonempty (j ⁻¹ᵁ V.unop : C.Opens) := ⟨⟨w, f.unop.le hw⟩⟩
         have hW₀ : Nonempty (j ⁻¹ᵁ W.unop ⊓ chart (j ≫ e) j₀ : C.Opens) := inter_nonempty _ _ ⟨⟨w, hw⟩⟩ inferInstance
         have hV₀ : Nonempty (j ⁻¹ᵁ V.unop ⊓ chart (j ≫ e) j₀ : C.Opens) := inter_nonempty _ _ hV inferInstance
         obtain ⟨w₀, hw₀⟩ := hW₀
         obtain ⟨v₀, hv₀⟩ := hV₀
         have hWj₀ : Nonempty (W.unop ⊓ chart e j₀ : Z.Opens) := ⟨⟨j w₀, hw₀.1, hw₀.2⟩⟩
         have hVj₀ : Nonempty (V.unop ⊓ chart e j₀ : Z.Opens) := ⟨⟨j v₀, hv₀.1, hv₀.2⟩⟩
         have hW_ne : Nonempty W.unop := ⟨⟨j w, hw⟩⟩
         obtain ⟨sa, hsa'⟩ := a.mem_chart j₀ hVj₀
         have hsa : Z.germToFunctionField (V.unop ⊓ chart e j₀) sa = a.val := by
           rw [zpow_one, transUnit_self e j₀ hj₀Z, mul_one] at hsa'; exact hsa'
         let aW : TwistSec e j₀ hj₀Z 1 W.unop := (twistPresheaf e j₀ hj₀Z 1).map f a
         let saW := Z.presheaf.map (homOfLE (inf_le_inf_right _ f.unop.le : W.unop ⊓ chart e j₀ ≤ V.unop ⊓ chart e j₀)).op sa
         have hsaW : Z.germToFunctionField (W.unop ⊓ chart e j₀) saW = aW.val := by
           rw [TopCat.Presheaf.germ_res_apply Z.presheaf _ (genericPoint Z) _ sa, hsa]
           change a.val = if Nonempty W.unop then a.val else 0
           rw [if_pos hW_ne]
         change (adjVal j e j₀ hj₀ hj₀Z W.unop aW).val =
           if Nonempty (j ⁻¹ᵁ W.unop : C.Opens) then (adjVal j e j₀ hj₀ hj₀Z V.unop a).val else 0
         rw [if_pos ⟨⟨w, hw⟩⟩,
           adjVal_eq j e j₀ hj₀ hj₀Z W.unop aW ⟨⟨w, hw⟩⟩ saW hsaW,
           adjVal_eq j e j₀ hj₀ hj₀Z V.unop a hV sa hsa]
         have hV_le : j ⁻¹ᵁ W.unop ⊓ chart (j ≫ e) j₀ ≤ j ⁻¹ᵁ V.unop ⊓ chart (j ≫ e) j₀ :=
           inf_le_inf_right (chart (j ≫ e) j₀) (fun _ hx => f.unop.le hx)
         have hU_le : W.unop ⊓ chart e j₀ ≤ V.unop ⊓ chart e j₀ :=
           inf_le_inf_right (chart e j₀) f.unop.le
         rw [map_appLE_res j hU_le hV_le (fun _ hx => hx) (fun _ hx => hx) sa]
         exact TopCat.Presheaf.germ_res_apply C.presheaf _ (genericPoint C) _ _
       · change (adjVal j e j₀ hj₀ hj₀Z W.unop _).val = if Nonempty (j ⁻¹ᵁ W.unop : C.Opens) then _ else 0
         unfold adjVal; rw [dif_neg hW, if_neg hW]; rfl }⟩
/-- Pullback compatibility for `O_Z(1)` along a closed immersion `j : C ⟶ Z` of integral schemes
into `ℙ^N_ℂ`. -/
public def O1PullbackIso {C Z : Scheme} [IsIntegral C] [IsIntegral Z] {N : ℕ}
    (j : C ⟶ Z) [IsClosedImmersion j]
    (e : Z ⟶ complexProjectiveSpace N) [IsClosedImmersion e]
    (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀)
    (j₀ : Fin (N + 1)) (hj₀ : genericPoint C ∈ chart (j ≫ e) j₀) :
    (Scheme.Modules.pullback j).obj (twistSheaf e i₀ hi₀ 1) ≅
      twistSheaf (j ≫ e) j₀ hj₀ 1 := by
  have hj₀Z : genericPoint Z ∈ chart e j₀ :=
    genericPoint_mem_of_nonempty (chart e j₀) ⟨⟨j (genericPoint C), hj₀⟩⟩
  letI : Nonempty (chart e j₀) := ⟨⟨genericPoint Z, hj₀Z⟩⟩
  letI : Nonempty (chart (j ≫ e) j₀) := ⟨⟨genericPoint C, hj₀⟩⟩
  let adjHom := adjHomDef j e j₀ hj₀ hj₀Z
  let φ : (Scheme.Modules.pullback j).obj (twistSheaf e j₀ hj₀Z 1) ⟶ twistSheaf (j ≫ e) j₀ hj₀ 1 :=
    ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm adjHom
  have hφ_sec (k : Fin (N + 1)) :
      pullbackSection j (O1Section e j₀ hj₀Z k) ≫ φ = O1Section (j ≫ e) j₀ hj₀ k := by
    dsimp only [pullbackSection]
    rw [Category.assoc]
    apply (cancel_epi (pullbackUnitIso j).hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).injective
    have hL : ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _)
        ((Scheme.Modules.pullback j).map (O1Section e j₀ hj₀Z k) ≫ φ) =
        O1Section e j₀ hj₀Z k ≫ adjHom := by
      rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
    have hR : ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _)
        ((pullbackUnitIso j).hom ≫ O1Section (j ≫ e) j₀ hj₀ k) =
        SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom ≫
          (Scheme.Modules.pushforward j).map (O1Section (j ≫ e) j₀ hj₀ k) := by
      have h1 := ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv_naturality_right
        (pullbackUnitIso j).hom (O1Section (j ≫ e) j₀ hj₀ k))
      exact h1.trans (congrArg (· ≫ (Scheme.Modules.pushforward j).map (O1Section (j ≫ e) j₀ hj₀ k))
        (pullbackUnit_adjunction j))
    have hLR : O1Section e j₀ hj₀Z k ≫ adjHom =
        SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom ≫
          (Scheme.Modules.pushforward j).map (O1Section (j ≫ e) j₀ hj₀ k) := by
      apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro r; apply TwistSec.ext
      by_cases hV : Nonempty (j ⁻¹ᵁ V.unop : C.Opens)
      · obtain ⟨v, hv⟩ := hV
        have hW₀ : Nonempty (j ⁻¹ᵁ V.unop ⊓ chart (j ≫ e) j₀ : C.Opens) := inter_nonempty _ _ ⟨⟨v, hv⟩⟩ inferInstance
        obtain ⟨w₀, hw₀⟩ := hW₀
        haveI hVj₀ : Nonempty (V.unop ⊓ chart e j₀ : Z.Opens) := ⟨⟨j w₀, hw₀.1, hw₀.2⟩⟩
        haveI hV_ne : Nonempty V.unop := ⟨⟨j v, hv⟩⟩
        let s := Z.presheaf.map (homOfLE (inf_le_left : V.unop ⊓ chart e j₀ ≤ V.unop)).op r *
          Z.presheaf.map (homOfLE (inf_le_right : V.unop ⊓ chart e j₀ ≤ chart e j₀)).op (chartRatio e k j₀)
        have hs : Z.germToFunctionField (V.unop ⊓ chart e j₀) s = ((O1Section e j₀ hj₀Z k).app V.unop r).val := by
          rw [O1Section_app_val e j₀ hj₀Z k V.unop hV_ne r, map_mul,
            TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE inf_le_left) (genericPoint Z) _ r,
            TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE inf_le_right) (genericPoint Z) _ (chartRatio e k j₀)]
        have hLapp : (((O1Section e j₀ hj₀Z k ≫ adjHom).val.app V) r).val =
            (adjVal j e j₀ hj₀ hj₀Z V.unop ((O1Section e j₀ hj₀Z k).app V.unop r)).val := rfl
        have hRapp : (((SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom ≫
              (Scheme.Modules.pushforward j).map (O1Section (j ≫ e) j₀ hj₀ k)).val.app V) r).val =
            ((O1Section (j ≫ e) j₀ hj₀ k).app (j ⁻¹ᵁ V.unop) (j.app V.unop r)).val := rfl
        refine hLapp.trans (Eq.trans ?_ hRapp.symm)
        rw [adjVal_eq j e j₀ hj₀ hj₀Z V.unop _ ⟨⟨v, hv⟩⟩ s hs,
          O1Section_app_val (j ≫ e) j₀ hj₀ k (j ⁻¹ᵁ V.unop) ⟨⟨v, hv⟩⟩ (j.app V.unop r),
          map_mul, map_mul,
          map_appLE_res j (inf_le_left : V.unop ⊓ chart e j₀ ≤ V.unop)
            (inf_le_left : j ⁻¹ᵁ V.unop ⊓ chart (j ≫ e) j₀ ≤ j ⁻¹ᵁ V.unop) (fun _ hx => hx) le_rfl r,
          map_appLE_res j (inf_le_right : V.unop ⊓ chart e j₀ ≤ chart e j₀)
            (inf_le_right : j ⁻¹ᵁ V.unop ⊓ chart (j ≫ e) j₀ ≤ chart (j ≫ e) j₀) (fun _ hx => hx) le_rfl (chartRatio e k j₀),
          map_chartRatio j e k j₀,
          TopCat.Presheaf.germ_res_apply C.presheaf (homOfLE inf_le_left) (genericPoint C) _ _,
          TopCat.Presheaf.germ_res_apply C.presheaf (homOfLE inf_le_right) (genericPoint C) _ _]
        congr 2; simp [Scheme.Hom.appLE]
      · have hLapp : (((O1Section e j₀ hj₀Z k ≫ adjHom).val.app V) r).val =
            (adjVal j e j₀ hj₀ hj₀Z V.unop ((O1Section e j₀ hj₀Z k).app V.unop r)).val := rfl
        have hRapp : (((SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom ≫
              (Scheme.Modules.pushforward j).map (O1Section (j ≫ e) j₀ hj₀ k)).val.app V) r).val =
            ((O1Section (j ≫ e) j₀ hj₀ k).app (j ⁻¹ᵁ V.unop) (j.app V.unop r)).val := rfl
        refine hLapp.trans (Eq.trans ?_ hRapp.symm)
        unfold adjVal; rw [dif_neg hV]
        exact (((O1Section (j ≫ e) j₀ hj₀ k).app (j ⁻¹ᵁ V.unop) _).val_eq_zero hV).symm
    exact hL.trans (hLR.trans hR.symm)
  have hIso : IsIso φ := by
    apply OAI.MaximalSeshadri.ModuleLocal.isIso_of_local
    intro x
    have hx : x ∈ ⨆ k : Fin (N + 1), chart (j ≫ e) k := by rw [iSup_chart]; trivial
    obtain ⟨k, hxk⟩ := Opens.mem_iSup.mp hx
    let U : Z.Opens := chart e k
    have hCk : Nonempty (chart (j ≫ e) k) := ⟨⟨x, hxk⟩⟩
    have hZk : Nonempty U := ⟨⟨j x, hxk⟩⟩
    refine ⟨j ⁻¹ᵁ U, hxk, ?_⟩
    obtain ⟨eF, heF⟩ := exists_restricted_pullback_frame j U (twistFrame e j₀ hj₀Z 1 k hZk)
      (O1Section e j₀ hj₀Z k)
    rw [coefficient_twistFrame_O1Section e j₀ hj₀Z k hZk, map_one] at heF
    haveI hIso_src : IsIso (restrictSection (j ⁻¹ᵁ U).ι (pullbackSection j (O1Section e j₀ hj₀Z k))) :=
      isIso_of_coefficient_eq_one eF _ heF
    haveI hIso_tgt : IsIso (restrictSection (j ⁻¹ᵁ U).ι (O1Section (j ≫ e) j₀ hj₀ k)) :=
      isIso_of_coefficient_eq_one (twistFrame (j ≫ e) j₀ hj₀ 1 k hCk) _
        (coefficient_twistFrame_O1Section (j ≫ e) j₀ hj₀ k hCk)
    have hcomp : restrictSection (j ⁻¹ᵁ U).ι (pullbackSection j (O1Section e j₀ hj₀Z k)) ≫
        (Scheme.Modules.restrictFunctor (j ⁻¹ᵁ U).ι).map φ =
        restrictSection (j ⁻¹ᵁ U).ι (O1Section (j ≫ e) j₀ hj₀ k) := by
      dsimp only [restrictSection]
      exact (Category.assoc _ _ _).trans
        (congrArg ((Scheme.Modules.restrictUnitIso (j ⁻¹ᵁ U).ι).inv ≫ ·)
          (((Scheme.Modules.restrictFunctor (j ⁻¹ᵁ U).ι).map_comp _ _).symm.trans
            (congrArg (Scheme.Modules.restrictFunctor (j ⁻¹ᵁ U).ι).map (hφ_sec k))))
    haveI : IsIso (restrictSection (j ⁻¹ᵁ U).ι (pullbackSection j (O1Section e j₀ hj₀Z k)) ≫
        (Scheme.Modules.restrictFunctor (j ⁻¹ᵁ U).ι).map φ) := by
      rw [hcomp]; exact hIso_tgt
    exact IsIso.of_isIso_comp_left (restrictSection (j ⁻¹ᵁ U).ι (pullbackSection j (O1Section e j₀ hj₀Z k))) _
  exact (Scheme.Modules.pullback j).mapIso (changeBaseIso e i₀ j₀ hi₀ hj₀Z) ≪≫ @asIso _ _ _ _ φ hIso
/-- Power version: `((O_Z(1).pullback j).pow n).sheaf ≅ ((O_C(1)).pow n).sheaf`. -/
public def O1PullbackPowIso {C Z : Scheme} [IsIntegral C] [IsIntegral Z] {N : ℕ}
    (j : C ⟶ Z) [IsClosedImmersion j]
    (e : Z ⟶ complexProjectiveSpace N) [IsClosedImmersion e]
    (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀)
    (j₀ : Fin (N + 1)) (hj₀ : genericPoint C ∈ chart (j ≫ e) j₀) (n : ℕ) :
    (((O1 e i₀ hi₀).pullback j).pow n).sheaf ≅ ((O1 (j ≫ e) j₀ hj₀).pow n).sheaf :=
  modulePowIso (O1PullbackIso j e i₀ hi₀ j₀ hj₀) n
end
end NagataPullback
/-!
Bridge 3 for `wp-nagata-biran-conjecture`:
Using `CechSerre.exists_surj_homogeneous_to_cech_H0` and `NagataTwist.O1`,
prove that for any integral closed subscheme `e : Z ↪ ℙ^N_ℂ` (`1 ≤ N`),
`projectiveHilbertFunction e n = cohomologyDimension f (O_Z(1).pow n).sheaf 0`
for all sufficiently large `n`, and deduce:
- Surface degree equality: `HasProjectiveDegree e 2 d → (d : ℤ) = selfIntersection S (O_Z(1))`.
- Curve degree equality: `0 < curveDegree S L C` and
  `HasProjectiveDegree (C.embedding ≫ e) 1 dC ↔ (dC : ℤ) = curveDegree S L C`.
-/
namespace NagataDegree
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.MaximalSeshadri.Geometry OAI.MaximalSeshadri.Frames
open NagataTwist
open scoped AlgebraicGeometry BigOperators Topology
noncomputable section
variable [_hR2_1 : Fact OMA.R_wp_nagata_biran_conjecture_R2.H1] [_hR2_4 : Fact OMA.R_wp_nagata_biran_conjecture_R2.H4]
noncomputable local instance {n : ℕ} : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) := MvPolynomial.gradedAlgebra
/-- Interpret a point of `complexProjectiveSpace N` as a homogeneous prime ideal. -/
public abbrev projPt {Z : Scheme} {N : ℕ} (e : Z ⟶ complexProjectiveSpace N) (z : Z) :
    ProjectiveSpectrum (PGrading N) := e z
/-- If `a ⤳ b` in `Proj`, then `a.asHomogeneousIdeal.toIdeal ≤ b.asHomogeneousIdeal.toIdeal`. -/
lemma proj_specializes_le {N : ℕ} {a b : ProjectiveSpectrum (PGrading N)} (h : a ⤳ b) :
    a.asHomogeneousIdeal.toIdeal ≤ b.asHomogeneousIdeal.toIdeal := by
  have hcl : IsClosed (ProjectiveSpectrum.zeroLocus (PGrading N) (a.asHomogeneousIdeal : Set (CechSerre.PolyS N))) :=
    ProjectiveSpectrum.isClosed_zeroLocus (PGrading N) _
  have ha : a ∈ ProjectiveSpectrum.zeroLocus (PGrading N) (a.asHomogeneousIdeal : Set (CechSerre.PolyS N)) :=
    fun _ hx => hx
  have hb : b ∈ ProjectiveSpectrum.zeroLocus (PGrading N) (a.asHomogeneousIdeal : Set (CechSerre.PolyS N)) :=
    hcl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ha) h.mem_closure
  exact hb
/-- Surface Hilbert-polynomial leading coefficient matches `selfIntersection S L`. -/
lemma surface_degree_eq_selfIntersection (S : Surface) (L : LineBundle S.scheme) (hL : L.IsAmple)
    (hmatch : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      OMA.S_wp_nagata_biran_conjecture.projectiveHilbertFunction S.embedding n =
        cohomologyDimension S.structureMap (L.pow n).sheaf 0)
    (d : ℕ) (hd : OMA.S_wp_nagata_biran_conjecture.HasProjectiveDegree S.embedding 2 d) :
    (d : ℤ) = selfIntersection S L := by
  obtain ⟨n₀, hn₀⟩ := hmatch
  obtain ⟨b, c, e, z, hB⟩ := (Fact.out (p := OMA.R_wp_nagata_biran_conjecture_R2.H4)).2.1 S L hL
  have hlo : Tendsto (fun n : ℕ => ((selfIntersection S L : ℝ) * (n : ℝ) ^ 2 + (b : ℝ) * n + c) / (n : ℝ) ^ 2)
      atTop (𝓝 (selfIntersection S L : ℝ)) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        ((selfIntersection S L : ℝ) * (n : ℝ) ^ 2 + (b : ℝ) * n + c) / (n : ℝ) ^ 2 =
        (selfIntersection S L : ℝ) + (b : ℝ) / (n : ℝ) + (c : ℝ) / (n : ℝ) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn']
    rw [tendsto_congr' hev]
    have h1 : Tendsto (fun n : ℕ => (b : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (c : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds.add h1).add h2
  have hhi : Tendsto (fun n : ℕ => ((selfIntersection S L : ℝ) * (n : ℝ) ^ 2 + (e : ℝ) * n + z) / (n : ℝ) ^ 2)
      atTop (𝓝 (selfIntersection S L : ℝ)) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        ((selfIntersection S L : ℝ) * (n : ℝ) ^ 2 + (e : ℝ) * n + z) / (n : ℝ) ^ 2 =
        (selfIntersection S L : ℝ) + (e : ℝ) / (n : ℝ) + (z : ℝ) / (n : ℝ) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn']
    rw [tendsto_congr' hev]
    have h1 : Tendsto (fun n : ℕ => (e : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (z : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds.add h1).add h2
  have hsq : Tendsto (fun n : ℕ => (2 : ℝ) * (OMA.S_wp_nagata_biran_conjecture.projectiveHilbertFunction S.embedding n : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (selfIntersection S L : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      rw [hn₀ n (le_trans (le_max_left _ _) hn)]
      refine div_le_div_of_nonneg_right ?_ hn'.le
      exact_mod_cast (hB n).1
    · filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      rw [hn₀ n (le_trans (le_max_left _ _) hn)]
      refine div_le_div_of_nonneg_right ?_ hn'.le
      exact_mod_cast (hB n).2
  have huniq : (d : ℝ) = (selfIntersection S L : ℝ) :=
    tendsto_nhds_unique (by simpa [Nat.factorial] using hd.2) hsq
  exact_mod_cast huniq
/-- Curve Hilbert-polynomial leading coefficient matches `curveDegree S L C`. -/
lemma curve_degree_iff_curveDegree (S : Surface) (L : LineBundle S.scheme) (hL : L.IsAmple)
    (C : IntegralCurve S) (hdeg_pos : 0 < curveDegree S L C)
    (hmatch : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      OMA.S_wp_nagata_biran_conjecture.projectiveHilbertFunction (C.embedding ≫ S.embedding) n =
        cohomologyDimension (C.embedding ≫ S.structureMap) ((L.pullback C.embedding).pow n).sheaf 0)
    (dC : ℕ) :
    OMA.S_wp_nagata_biran_conjecture.HasProjectiveDegree (C.embedding ≫ S.embedding) 1 dC ↔
      (dC : ℤ) = curveDegree S L C := by
  obtain ⟨n₀, hn₀⟩ := hmatch
  let p := C.embedding ≫ S.structureMap
  let χ0 : ℤ := eulerCharacteristic p 1 (O C.scheme)
  let h10 : ℤ := cohomologyDimension p (O C.scheme) 1
  have hbounds (n : ℕ) :
      curveDegree S L C * (n : ℤ) + χ0 ≤ (cohomologyDimension p ((L.pullback C.embedding).pow n).sheaf 0 : ℤ) ∧
      (cohomologyDimension p ((L.pullback C.embedding).pow n).sheaf 0 : ℤ) ≤
        curveDegree S L C * (n : ℤ) + χ0 + h10 := by
    have heul := (Fact.out (p := OMA.R_wp_nagata_biran_conjecture_R2.H4)).2.2.1 S C L hL L n
    have hdeg_n : 0 ≤ eulerCharacteristic p 1 ((L.pullback C.embedding).pow n).sheaf -
        eulerCharacteristic p 1 (O C.scheme) := by
      rw [heul]; nlinarith
    have hH1 : (cohomologyDimension p ((L.pullback C.embedding).pow n).sheaf 1 : ℤ) ≤ h10 := by
      have h : cohomologyDimension p ((L.pullback C.embedding).pow n).sheaf 1 ≤
          cohomologyDimension p (O C.scheme) 1 := (Fact.out (p := OMA.R_wp_nagata_biran_conjecture_R2.H4)).2.2.2.2 S C L hL ((L.pullback C.embedding).pow n) hdeg_n
      dsimp only [h10]; exact_mod_cast h
    have hexp : eulerCharacteristic p 1 ((L.pullback C.embedding).pow n).sheaf =
        (cohomologyDimension p ((L.pullback C.embedding).pow n).sheaf 0 : ℤ) -
        (cohomologyDimension p ((L.pullback C.embedding).pow n).sheaf 1 : ℤ) := by
      unfold eulerCharacteristic; simp [Finset.sum_range_succ, sub_eq_add_neg]
    have h0 : (0 : ℤ) ≤ cohomologyDimension p ((L.pullback C.embedding).pow n).sheaf 1 := Nat.cast_nonneg _
    have heul' : eulerCharacteristic p 1 ((L.pullback C.embedding).pow n).sheaf - χ0 =
        (n : ℤ) * curveDegree S L C := heul
    rw [hexp] at heul'
    dsimp [h10] at hH1 ⊢
    constructor <;> nlinarith
  have hlo : Tendsto (fun n : ℕ => ((curveDegree S L C : ℝ) * (n : ℝ) + χ0) / (n : ℝ))
      atTop (𝓝 (curveDegree S L C : ℝ)) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        ((curveDegree S L C : ℝ) * (n : ℝ) + χ0) / (n : ℝ) =
        (curveDegree S L C : ℝ) + (χ0 : ℝ) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn']
    rw [tendsto_congr' hev]
    have h1 : Tendsto (fun n : ℕ => (χ0 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h1
  have hhi : Tendsto (fun n : ℕ => ((curveDegree S L C : ℝ) * (n : ℝ) + χ0 + h10) / (n : ℝ))
      atTop (𝓝 (curveDegree S L C : ℝ)) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        ((curveDegree S L C : ℝ) * (n : ℝ) + χ0 + h10) / (n : ℝ) =
        (curveDegree S L C : ℝ) + ((χ0 : ℝ) + (h10 : ℝ)) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn']; ring
    rw [tendsto_congr' hev]
    have h1 : Tendsto (fun n : ℕ => ((χ0 : ℝ) + (h10 : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h1
  have hsq : Tendsto (fun n : ℕ => (1 : ℝ) * (OMA.S_wp_nagata_biran_conjecture.projectiveHilbertFunction (C.embedding ≫ S.embedding) n : ℝ) / (n : ℝ) ^ 1)
      atTop (𝓝 (curveDegree S L C : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn' : (0 : ℝ) < n := by positivity
      simp only [one_mul, pow_one, hn₀ n (le_trans (le_max_left _ _) hn)]
      refine div_le_div_of_nonneg_right ?_ hn'.le
      exact_mod_cast (hbounds n).1
    · filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn' : (0 : ℝ) < n := by positivity
      simp only [one_mul, pow_one, hn₀ n (le_trans (le_max_left _ _) hn)]
      refine div_le_div_of_nonneg_right ?_ hn'.le
      exact_mod_cast (hbounds n).2
  constructor
  · intro hd
    have huniq : (dC : ℝ) = (curveDegree S L C : ℝ) :=
      tendsto_nhds_unique (by simpa [Nat.factorial] using hd.2) hsq
    exact_mod_cast huniq
  · intro heq
    refine ⟨by omega, ?_⟩
    have hr : (dC : ℝ) = (curveDegree S L C : ℝ) := by exact_mod_cast heq
    rw [hr]; simpa [Nat.factorial] using hsq
/-- Homogeneous vanishing ideal of a closed subscheme `e : Z ↪ ℙ^N_ℂ`. -/
public def homIdeal {Z : Scheme} {N : ℕ} (e : Z ⟶ complexProjectiveSpace N) :
    Ideal (CechSerre.PolyS N) :=
  ⨅ z : Z, (projPt e z).asHomogeneousIdeal.toIdeal
lemma homIdeal_isHomogeneous {Z : Scheme} {N : ℕ} (e : Z ⟶ complexProjectiveSpace N) :
    (homIdeal e).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) := by
  intro i p hp
  rw [homIdeal, Ideal.mem_iInf] at hp ⊢
  intro z
  exact (projPt e z).asHomogeneousIdeal.isHomogeneous i (hp z)
/-- Evaluation of a homogeneous polynomial `F` of degree `d` as a section `F / X_k^d ∈ Γ(Z, U_k)`. -/
public def evalChart {Z : Scheme} {N : ℕ} (e : Z ⟶ complexProjectiveSpace N) (k : Fin (N + 1)) (d : ℕ)
    (F : CechSerre.PolyS N) (hF : F.IsHomogeneous d) : Γ(Z, chart e k) :=
  e.app (projChart N k)
    (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)
      (HomogeneousLocalization.mk
        ⟨d, ⟨F, hF⟩, ⟨MvPolynomial.X k ^ d, by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow d⟩,
          pow_mem (Submonoid.mem_powers (MvPolynomial.X k)) d⟩))
lemma evalChart_add {Z : Scheme} {N : ℕ} (e : Z ⟶ complexProjectiveSpace N) (k : Fin (N + 1)) (d : ℕ)
    (F G : CechSerre.PolyS N) (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous d) :
    evalChart e k d (F + G) (hF.add hG) = evalChart e k d F hF + evalChart e k d G hG := by
  unfold evalChart
  have hadd : (HomogeneousLocalization.mk
        ⟨d, ⟨F + G, hF.add hG⟩, ⟨MvPolynomial.X k ^ d, by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow d⟩,
          pow_mem (Submonoid.mem_powers (MvPolynomial.X k)) d⟩ :
        HomogeneousLocalization.Away (PGrading N) (MvPolynomial.X k)) =
      HomogeneousLocalization.mk
        ⟨d, ⟨F, hF⟩, ⟨MvPolynomial.X k ^ d, by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow d⟩,
          pow_mem (Submonoid.mem_powers (MvPolynomial.X k)) d⟩ +
      HomogeneousLocalization.mk
        ⟨d, ⟨G, hG⟩, ⟨MvPolynomial.X k ^ d, by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow d⟩,
          pow_mem (Submonoid.mem_powers (MvPolynomial.X k)) d⟩ := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_add]
    exact (Localization.add_mk_self F ⟨MvPolynomial.X k ^ d, pow_mem (Submonoid.mem_powers (MvPolynomial.X k)) d⟩ G).symm
  rw [hadd]
  have h1 : (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k))
      (HomogeneousLocalization.mk ⟨d, ⟨F, hF⟩, ⟨MvPolynomial.X k ^ d, by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow d⟩,
          pow_mem (Submonoid.mem_powers (MvPolynomial.X k)) d⟩ +
       HomogeneousLocalization.mk ⟨d, ⟨G, hG⟩, ⟨MvPolynomial.X k ^ d, by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow d⟩,
          pow_mem (Submonoid.mem_powers (MvPolynomial.X k)) d⟩) =
      (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)) _ +
      (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)) _ :=
    map_add (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)).hom _ _
  rw [h1]
  exact map_add (e.app (projChart N k)).hom _ _
set_option maxHeartbeats 400000 in
lemma evalChart_smul {Z : Scheme} {N : ℕ} (e : Z ⟶ complexProjectiveSpace N) (k : Fin (N + 1)) (d : ℕ)
    (c : ℂ) (F : CechSerre.PolyS N) (hF : F.IsHomogeneous d) :
    evalChart e k d (c • F) (by
      rw [MvPolynomial.smul_eq_C_mul]
      simpa using (MvPolynomial.isHomogeneous_C (Fin (N + 1)) c).mul hF) =
      (OAI.MaximalSeshadri.ProjectiveBertini.openScalars (e ≫ projectiveSpaceToSpec N) (chart e k) c) *
        evalChart e k d F hF := by
  unfold evalChart
  have hcmul : (HomogeneousLocalization.mk
      ⟨d, ⟨c • F, by
          rw [MvPolynomial.smul_eq_C_mul]
          simpa using (MvPolynomial.isHomogeneous_C (Fin (N + 1)) c).mul hF⟩,
        ⟨MvPolynomial.X k ^ d, by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow d⟩,
        pow_mem (Submonoid.mem_powers (MvPolynomial.X k)) d⟩ :
        HomogeneousLocalization.Away (PGrading N) (MvPolynomial.X k)) =
      HomogeneousLocalization.mk
        ⟨0, ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩, ⟨1, MvPolynomial.isHomogeneous_one _ _⟩,
          one_mem (Submonoid.powers (MvPolynomial.X k))⟩ *
      HomogeneousLocalization.mk
        ⟨d, ⟨F, hF⟩, ⟨MvPolynomial.X k ^ d, by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow d⟩,
          pow_mem (Submonoid.mem_powers (MvPolynomial.X k)) d⟩ := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul]
    change Localization.mk (c • F) ⟨MvPolynomial.X k ^ d, _⟩ =
      Localization.mk (MvPolynomial.C c) 1 * Localization.mk F ⟨MvPolynomial.X k ^ d, _⟩
    rw [Localization.mk_mul]
    exact congrArg₂ Localization.mk (MvPolynomial.smul_eq_C_mul F c) (one_mul _).symm
  rw [hcmul]
  have h1 : (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k))
      (HomogeneousLocalization.mk ⟨0, ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩, ⟨1, MvPolynomial.isHomogeneous_one _ _⟩,
          one_mem (Submonoid.powers (MvPolynomial.X k))⟩ *
       HomogeneousLocalization.mk ⟨d, ⟨F, hF⟩, ⟨MvPolynomial.X k ^ d, by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow d⟩,
          pow_mem (Submonoid.mem_powers (MvPolynomial.X k)) d⟩) =
      (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)) _ *
      (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)) _ :=
    map_mul (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)).hom _ _
  rw [h1]
  refine (map_mul (e.app (projChart N k)).hom _ _).trans ?_
  congr 1
  have hproj_c : ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)
      (HomogeneousLocalization.mk
        ⟨0, ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩, ⟨1, MvPolynomial.isHomogeneous_one _ _⟩,
          one_mem (Submonoid.powers (MvPolynomial.X k))⟩) =
      OAI.MaximalSeshadri.ProjectiveBertini.openScalars (projectiveSpaceToSpec N) (projChart N k) c := by
    let c0 : PGrading N 0 := constantsInDegreeZero N c
    have ha1 : (Spec.map (CommRingCat.ofHom (constantsInDegreeZero N))).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) =
        (Scheme.ΓSpecIso (CommRingCat.of (PGrading N 0))).inv c0 := by
      have h1 := congrArg (fun g => g c) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (constantsInDegreeZero N)))
      exact h1.symm
    have ha2 : (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (PGrading N) (Submonoid.powers 1)))).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (PGrading N 0))).inv c0) =
        (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away (PGrading N) 1))).inv
          (HomogeneousLocalization.fromZeroRingHom (PGrading N) (Submonoid.powers 1) c0) := by
      have h2 := congrArg (fun g => g c0)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (PGrading N) (Submonoid.powers 1))))
      exact h2.symm
    have hcomp1 : (projectiveSpaceToSpec N).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) =
        ((Proj (PGrading N)).topIso.inv.appTop)
          (((Proj (PGrading N)).isoOfEq (Proj.basicOpen_one (PGrading N))).inv.appTop
            ((Proj.basicOpenToSpec (PGrading N) 1).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away (PGrading N) 1))).inv
                (HomogeneousLocalization.fromZeroRingHom (PGrading N) (Submonoid.powers 1) c0)))) := by
      have hstep : ∀ {X Y W : Scheme} (g : X ⟶ Y) (h : Y ⟶ W) (s : Γ(W, ⊤)),
          (g ≫ h).appTop s = g.appTop (h.appTop s) := fun _ _ _ => rfl
      have h_eq : (projectiveSpaceToSpec N).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) =
          (Proj.toSpecZero (PGrading N)).appTop
            ((Spec.map (CommRingCat.ofHom (constantsInDegreeZero N))).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) := rfl
      rw [h_eq, ha1]
      unfold Proj.toSpecZero
      exact (hstep _ _ _).trans (congrArg _ ((hstep _ _ _).trans (congrArg _ ((hstep _ _ _).trans (congrArg _ ha2)))))
    have hspec : (projectiveSpaceToSpec N).appLE ⊤ (projChart N k) (by intro x _; exact trivial)
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) =
        (complexProjectiveSpace N).presheaf.map (homOfLE (by intro x _; rw [Proj.basicOpen_one]; exact Set.mem_univ _ : projChart N k ≤ Proj.basicOpen (PGrading N) 1)).op
          (ProjectiveSpectrum.Proj.awayToSection (PGrading N) 1
            (HomogeneousLocalization.fromZeroRingHom (PGrading N) (Submonoid.powers 1) c0)) := by
      have htop_le : projChart N k ≤ ⊤ := le_top
      rw [show (projectiveSpaceToSpec N).appLE ⊤ (projChart N k) (by intro x _; exact trivial) =
          (projectiveSpaceToSpec N).appTop ≫ (complexProjectiveSpace N).presheaf.map (homOfLE htop_le).op by
        simp [Scheme.Hom.appLE, Scheme.Hom.appTop]]
      rw [CommRingCat.comp_apply, hcomp1,
        show (Proj.basicOpenToSpec (PGrading N) 1).appTop = (Proj.basicOpenToSpec (PGrading N) 1).app ⊤ from rfl,
        Proj.basicOpenToSpec_app_top]
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
      set X := Proj (PGrading N)
      set U1 : X.Opens := Proj.basicOpen (PGrading N) 1
      have hfac1 : (X.isoOfEq (Proj.basicOpen_one (PGrading N))).inv ≫ U1.ι = (⊤ : X.Opens).ι :=
        IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
      have hfac2 : X.topIso.inv ≫ (⊤ : X.Opens).ι = 𝟙 X := X.toIso_inv_ι
      have hfac : X.topIso.inv ≫ (X.isoOfEq (Proj.basicOpen_one (PGrading N))).inv ≫ U1.ι = 𝟙 X := by
        rw [hfac1, hfac2]
      have htop_eq : U1.ι ''ᵁ ⊤ = U1 := U1.ι_image_top
      have htop_pre : U1.ι ⁻¹ᵁ U1 = ⊤ := U1.ι_preimage_self
      have htop_app : U1.ι.app U1 = U1.topIso.inv ≫ U1.toScheme.presheaf.map (eqToHom htop_pre).op := by
        simp only [Scheme.Opens.topIso, Scheme.Opens.ι_app]
        exact (congrArg X.presheaf.map (Subsingleton.elim _ _)).trans (X.presheaf.map_comp _ _)
      have h_le1 : projChart N k ≤ U1 := by intro x _; change x ∈ Proj.basicOpen (PGrading N) 1; rw [Proj.basicOpen_one]; exact Set.mem_univ _
      have h_le1' : projChart N k ≤ (X.topIso.inv ≫ (X.isoOfEq (Proj.basicOpen_one (PGrading N))).inv ≫ U1.ι) ⁻¹ᵁ U1 := by
        intro x hx; rw [hfac]; exact h_le1 hx
      have h_id_app := congrArg (· ≫ X.presheaf.map (homOfLE h_le1').op) (Scheme.Hom.congr_app hfac U1)
      rw [Scheme.Hom.comp_app, Scheme.Hom.comp_app, Scheme.Hom.id_app] at h_id_app
      have h_id_app2 : (U1.ι.app U1 ≫ (X.isoOfEq (Proj.basicOpen_one (PGrading N))).inv.app (U1.ι ⁻¹ᵁ U1)) ≫
          X.topIso.inv.app (((X.isoOfEq (Proj.basicOpen_one (PGrading N))).inv ≫ U1.ι) ⁻¹ᵁ U1) ≫
          X.presheaf.map (homOfLE h_le1').op = X.presheaf.map (homOfLE h_le1).op := by
        refine (Category.assoc _ _ _).symm.trans (h_id_app.trans ?_)
        refine (congrArg (· ≫ X.presheaf.map (homOfLE h_le1').op) (Category.id_comp _)).trans ?_
        exact (X.presheaf.map_comp _ _).symm.trans (congrArg X.presheaf.map (Subsingleton.elim _ _))
      have h_id_app' : (U1.topIso.inv ≫ (X.isoOfEq (Proj.basicOpen_one (PGrading N))).inv.app ⊤ ≫
          X.topIso.inv.app ⊤) ≫ X.presheaf.map (homOfLE htop_le).op =
          X.presheaf.map (homOfLE h_le1).op := by
        rw [← h_id_app2]
        have hpre_eq : ((X.isoOfEq (Proj.basicOpen_one (PGrading N))).inv ≫ U1.ι) ⁻¹ᵁ U1 = ⊤ :=
          TopologicalSpace.Opens.ext (by ext y; exact ⟨fun _ => trivial, fun _ => (SetLike.ext_iff.mp (Proj.basicOpen_one (PGrading N)) (((X.isoOfEq (Proj.basicOpen_one (PGrading N))).inv ≫ U1.ι) y)).mpr trivial⟩)
        have h_le1'' : projChart N k ≤ X.topIso.inv ⁻¹ᵁ (((X.isoOfEq (Proj.basicOpen_one (PGrading N))).inv ≫ U1.ι) ⁻¹ᵁ U1) := h_le1'
        have h1 : (U1.ι.app U1 ≫ (X.isoOfEq (Proj.basicOpen_one (PGrading N))).inv.app (U1.ι ⁻¹ᵁ U1)) =
            U1.topIso.inv ≫ (X.isoOfEq (Proj.basicOpen_one (PGrading N))).inv.app ⊤ ≫
              (⊤ : X.Opens).toScheme.presheaf.map (eqToHom hpre_eq).op := by
          rw [htop_app, Category.assoc, Scheme.Hom.naturality]
          rfl
        have h2 : (X.isoOfEq (Proj.basicOpen_one (PGrading N))).inv.app ⊤ ≫ (X.topIso.inv.app ⊤ ≫
            X.presheaf.map (homOfLE htop_le).op) =
            ((X.isoOfEq (Proj.basicOpen_one (PGrading N))).inv.app ⊤ ≫
              (⊤ : X.Opens).toScheme.presheaf.map (eqToHom hpre_eq).op) ≫
            X.topIso.inv.app (((X.isoOfEq (Proj.basicOpen_one (PGrading N))).inv ≫ U1.ι) ⁻¹ᵁ U1) ≫
            X.presheaf.map (homOfLE h_le1'').op := by
          rw [Category.assoc]
          refine congrArg ((X.isoOfEq (Proj.basicOpen_one (PGrading N))).inv.app ⊤ ≫ ·) ?_
          have hnat : (X.topIso.inv.c.app (Opposite.op ⊤)) ≫
              X.presheaf.map ((TopologicalSpace.Opens.map X.topIso.inv.base).map (eqToHom hpre_eq)).op =
              (⊤ : X.Opens).toScheme.presheaf.map (eqToHom hpre_eq).op ≫
                X.topIso.inv.c.app (Opposite.op (((X.isoOfEq (Proj.basicOpen_one (PGrading N))).inv ≫ U1.ι) ⁻¹ᵁ U1)) :=
            (X.topIso.inv.c.naturality (eqToHom hpre_eq).op).symm
          have hnat' : (⊤ : X.Opens).toScheme.presheaf.map (eqToHom hpre_eq).op ≫
              X.topIso.inv.app (((X.isoOfEq (Proj.basicOpen_one (PGrading N))).inv ≫ U1.ι) ⁻¹ᵁ U1) =
              X.topIso.inv.app ⊤ ≫ X.presheaf.map ((TopologicalSpace.Opens.map X.topIso.inv.base).map (eqToHom hpre_eq)).op :=
            hnat.symm
          have hrhs_eq : ((⊤ : X.Opens).toScheme.presheaf.map (eqToHom hpre_eq).op ≫
              X.topIso.inv.app (((X.isoOfEq (Proj.basicOpen_one (PGrading N))).inv ≫ U1.ι) ⁻¹ᵁ U1)) ≫
              X.presheaf.map (homOfLE h_le1'').op =
              X.topIso.inv.app ⊤ ≫ X.presheaf.map (homOfLE htop_le).op := by
            refine (congrArg (· ≫ X.presheaf.map (homOfLE h_le1'').op) hnat').trans ?_
            refine (Category.assoc _ _ _).trans (congrArg (X.topIso.inv.app ⊤ ≫ ·) ?_)
            exact (X.presheaf.map_comp _ _).symm.trans (congrArg X.presheaf.map (Subsingleton.elim _ _))
          exact hrhs_eq.symm.trans (Category.assoc _ _ _)
        rw [Category.assoc U1.topIso.inv]
        refine (congrArg (U1.topIso.inv ≫ ·) (Category.assoc _ _ _)).trans ?_
        rw [h2, ← Category.assoc U1.topIso.inv, ← h1]
        exact Category.assoc _ _ _
      exact congrArg (fun g => g (ProjectiveSpectrum.Proj.awayToSection (PGrading N) 1
        (HomogeneousLocalization.fromZeroRingHom (PGrading N) (Submonoid.powers 1) c0))) h_id_app'
    rw [OAI.MaximalSeshadri.ProjectiveBertini.openScalars, RingHom.comp_apply, hspec]
    apply Subtype.ext; funext p; apply HomogeneousLocalization.val_injective
    have hp1 : (p.1 : ProjectiveSpectrum (PGrading N)) ∈ Proj.basicOpen (PGrading N) 1 := by
      rw [Proj.basicOpen_one]; exact trivial
    have hL := ProjectiveSpectrum.Proj.awayToSection_apply (PGrading N) (MvPolynomial.X k)
      (HomogeneousLocalization.mk ⟨0, ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩, ⟨1, MvPolynomial.isHomogeneous_one _ _⟩,
        one_mem (Submonoid.powers (MvPolynomial.X k))⟩) p
    have hR := ProjectiveSpectrum.Proj.awayToSection_apply (PGrading N) 1
      (HomogeneousLocalization.fromZeroRingHom (PGrading N) (Submonoid.powers 1) c0) ⟨p.1, hp1⟩
    refine hL.trans (Eq.trans ?_ hR.symm)
    change IsLocalization.map _ (RingHom.id _) _ (Localization.mk (MvPolynomial.C c) 1) =
      IsLocalization.map _ (RingHom.id _) _ (Localization.mk (MvPolynomial.C c) 1)
    simp only [Localization.mk_eq_mk', IsLocalization.map_mk', RingHom.id_apply]
    congr 1
  rw [hproj_c]
  have hcomp : OAI.MaximalSeshadri.ProjectiveBertini.openScalars (e ≫ projectiveSpaceToSpec N) (chart e k) c =
      e.app (projChart N k) (OAI.MaximalSeshadri.ProjectiveBertini.openScalars (projectiveSpaceToSpec N) (projChart N k) c) := by
    simp only [OAI.MaximalSeshadri.ProjectiveBertini.openScalars, RingHom.comp_apply]
    have hle_p : projChart N k ≤ (projectiveSpaceToSpec N) ⁻¹ᵁ ⊤ := fun _ _ => trivial
    have h1 := Scheme.Hom.comp_appLE e (projectiveSpaceToSpec N) ⊤ (chart e k) (by simp)
    have h2 : e.appLE ((projectiveSpaceToSpec N) ⁻¹ᵁ ⊤) (chart e k) (by simp) =
        (complexProjectiveSpace N).presheaf.map (homOfLE hle_p).op ≫ e.app (projChart N k) := by
      have hn := (e.naturality (homOfLE hle_p).op).symm
      exact hn.trans rfl
    have h3 : (projectiveSpaceToSpec N).app ⊤ ≫
        (complexProjectiveSpace N).presheaf.map (homOfLE hle_p).op =
        (projectiveSpaceToSpec N).appLE ⊤ (projChart N k) hle_p := rfl
    have h123 : (e ≫ projectiveSpaceToSpec N).appLE ⊤ (chart e k) (by simp) =
        (projectiveSpaceToSpec N).appLE ⊤ (projChart N k) hle_p ≫ e.app (projChart N k) := by
      rw [h1, h2]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.app (projChart N k)) h3)
    exact congrArg (fun g => g ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) h123
  exact hcomp.symm
lemma evalChart_mul_X {Z : Scheme} {N : ℕ} (e : Z ⟶ complexProjectiveSpace N) (k : Fin (N + 1))
    (d m : ℕ) (F : CechSerre.PolyS N) (hF : F.IsHomogeneous d) :
    evalChart e k (d + m) (F * MvPolynomial.X k ^ m)
      (hF.mul (by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow m)) =
      evalChart e k d F hF := by
  unfold evalChart; congr 2; apply HomogeneousLocalization.val_injective
  change Localization.mk (F * MvPolynomial.X k ^ m) ⟨MvPolynomial.X k ^ (d + m), _⟩ =
    Localization.mk F ⟨MvPolynomial.X k ^ d, _⟩
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Subtype.coe_mk, pow_add]
  ring
lemma evalChart_zero_eq {Z : Scheme} {N : ℕ} (e : Z ⟶ complexProjectiveSpace N) (k : Fin (N + 1)) (d : ℕ) :
    evalChart e k d 0 (MvPolynomial.isHomogeneous_zero _ _ _) = 0 := by
  unfold evalChart
  have hz : (HomogeneousLocalization.mk
      ⟨d, ⟨0, MvPolynomial.isHomogeneous_zero _ _ _⟩,
        ⟨MvPolynomial.X k ^ d, by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow d⟩,
        pow_mem (Submonoid.mem_powers (MvPolynomial.X k)) d⟩ :
      HomogeneousLocalization.Away (PGrading N) (MvPolynomial.X k)) = 0 := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_zero]
    dsimp only [HomogeneousLocalization.val_mk]
    exact Localization.mk_zero _
  rw [hz, map_zero (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)).hom]
  exact map_zero (e.app (projChart N k)).hom
lemma mem_primeIdeal_evalChart_iff {Z : Scheme} [IsIntegral Z] {N : ℕ}
    (e : Z ⟶ complexProjectiveSpace N) [IsClosedImmersion e]
    (k : Fin (N + 1)) (d : ℕ) (F : CechSerre.PolyS N) (hF : F.IsHomogeneous d)
    (z : Z) (hzk : z ∈ chart e k) :
    evalChart e k d F hF ∈ ((isAffineOpen_chart e k).primeIdealOf ⟨z, hzk⟩).asIdeal ↔
      F ∈ (projPt e z).asHomogeneousIdeal := by
  let hUk := isAffineOpen_chart e k
  let hPk := isAffineOpen_projChart N k
  have hcomap := IsAffineOpen.comap_primeIdealOf_appLE (projChart N k) hPk (chart e k) hUk le_rfl hzk
  have hmem : evalChart e k d F hF ∈ (hUk.primeIdealOf ⟨z, hzk⟩).asIdeal ↔
      ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)
        (HomogeneousLocalization.mk
          ⟨d, ⟨F, hF⟩, ⟨MvPolynomial.X k ^ d, by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow d⟩,
            pow_mem (Submonoid.mem_powers (MvPolynomial.X k)) d⟩) ∈ (hPk.primeIdealOf ⟨e z, hzk⟩).asIdeal := by
    have hcomap' : (hUk.primeIdealOf ⟨z, hzk⟩).comap (e.app (projChart N k)).hom =
        hPk.primeIdealOf ⟨e z, hzk⟩ := by
      have heq_f : (e.app (projChart N k)).hom = (e.appLE (projChart N k) (chart e k) le_rfl).hom := by
        dsimp only [Scheme.Hom.appLE]
        change (e.app (projChart N k)).hom =
          (e.app (projChart N k) ≫ Z.presheaf.map (homOfLE (le_rfl : e ⁻¹ᵁ projChart N k ≤ e ⁻¹ᵁ projChart N k)).op).hom
        have hid : homOfLE (le_rfl : e ⁻¹ᵁ projChart N k ≤ e ⁻¹ᵁ projChart N k) = 𝟙 (e ⁻¹ᵁ projChart N k) :=
          Subsingleton.elim _ _
        rw [hid, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
      rw [heq_f]; exact hcomap
    exact Iff.of_eq (congrArg (fun p => _ ∈ p.asIdeal) hcomap')
  rw [hmem]
  have hproj := ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply (PGrading N) ⟨e z, hzk⟩
    ⟨d, ⟨F, hF⟩, ⟨MvPolynomial.X k ^ d, by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow d⟩,
      ⟨d, rfl⟩⟩
  rw [← hproj]
  have heq_p : (hPk.primeIdealOf ⟨e z, hzk⟩).comap
      (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)).hom =
      (ProjectiveSpectrum.Proj.toSpec (PGrading N) (MvPolynomial.X k)).base ⟨e z, hzk⟩ := by
    rw [hPk.primeIdealOf_eq_map_closedPoint ⟨e z, hzk⟩]
    refine Eq.trans ?_ (ProjectiveSpectrum.Proj.toSpec_base_apply_eq_comap (PGrading N) ⟨e z, hzk⟩).symm
    have hg := ProjectiveSpectrum.Proj.awayToSection_germ (PGrading N) (MvPolynomial.X k) (projPt e z) hzk
    let x0 : ProjectiveSpectrum.top (PGrading N) := projPt e z
    let eSt := (Proj.stalkIso' (PGrading N) x0).toCommRingCatIso.commRingCatIsoToRingEquiv
    letI : IsLocalRing ((ProjectiveSpectrum.Proj.structureSheaf (PGrading N)).presheaf.stalk x0) :=
      eSt.symm.isLocalRing
    change PrimeSpectrum.comap
      ((ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k) ≫
        (ProjectiveSpectrum.Proj.structureSheaf (PGrading N)).presheaf.germ _ x0 hzk).hom)
      (IsLocalRing.closedPoint _) = _
    rw [hg, CommRingCat.hom_comp, PrimeSpectrum.comap_comp]
    have hcl : PrimeSpectrum.comap (Proj.stalkIso' (PGrading N) x0).toCommRingCatIso.inv.hom
        (IsLocalRing.closedPoint _) = IsLocalRing.closedPoint _ := by
      apply PrimeSpectrum.ext; ext a
      change eSt.symm a ∈ IsLocalRing.maximalIdeal _ ↔ a ∈ IsLocalRing.maximalIdeal _
      rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, mem_nonunits_iff]
      exact not_congr ⟨fun h => by simpa using h.map eSt.toRingHom, fun h => h.map eSt.symm.toRingHom⟩
    exact congrArg (PrimeSpectrum.comap (HomogeneousLocalization.mapId (PGrading N) _)) hcl
  exact Iff.of_eq (congrArg (fun p => _ ∈ p.asIdeal) heq_p)
lemma evalChart_eq_zero_iff {Z : Scheme} [IsIntegral Z] {N : ℕ}
    (e : Z ⟶ complexProjectiveSpace N) [IsClosedImmersion e]
    (k : Fin (N + 1)) (hk : Nonempty (chart e k)) (d : ℕ)
    (F : CechSerre.PolyS N) (hF : F.IsHomogeneous d) :
    evalChart e k d F hF = 0 ↔ ∀ z : Z, z ∈ chart e k → F ∈ (projPt e z).asHomogeneousIdeal := by
  letI := hk
  let hUk := isAffineOpen_chart e k
  haveI : IsDomain Γ(Z, chart e k) :=
    Function.Injective.isDomain (Z.germToFunctionField (chart e k)).hom (Z.germToFunctionField_injective _)
  constructor
  · intro h0 z hz
    refine (mem_primeIdeal_evalChart_iff e k d F hF z hz).mp ?_
    rw [h0]; exact Ideal.zero_mem _
  · intro hvan
    have hbot : evalChart e k d F hF ∈ nilradical Γ(Z, chart e k) := by
      rw [nilradical_eq_sInf]
      apply Ideal.mem_sInf.mpr
      intro P hP; haveI := hP
      let z : Z := hUk.fromSpec ⟨P, hP⟩
      have hzk : z ∈ chart e k := by
        have hm : z ∈ Set.range hUk.fromSpec := Set.mem_range_self _
        rwa [hUk.range_fromSpec] at hm
      have hp : (hUk.primeIdealOf ⟨z, hzk⟩).asIdeal = P :=
        congrArg PrimeSpectrum.asIdeal (congrArg (fun g => g ⟨P, hP⟩) hUk.isoSpec.inv_hom_id)
      rw [← hp]
      exact (mem_primeIdeal_evalChart_iff e k d F hF z hzk).mpr (hvan z hzk)
    rwa [nilradical_eq_zero] at hbot
lemma evalChart_germ_compat {Z : Scheme} [IsIntegral Z] {N : ℕ}
    (e : Z ⟶ complexProjectiveSpace N) [IsClosedImmersion e]
    (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀)
    (k : Fin (N + 1)) (hk : Nonempty (chart e k)) (n : ℕ)
    (F : CechSerre.PolyS N) (hF : F.IsHomogeneous n) :
    letI : Nonempty (chart e i₀) := ⟨⟨genericPoint Z, hi₀⟩⟩
    letI : Nonempty (chart e k) := hk
    Z.germToFunctionField (chart e i₀) (evalChart e i₀ n F hF) *
      ((transUnit e i₀ hi₀ k hk : Z.functionFieldˣ) : Z.functionField) ^ n =
    Z.germToFunctionField (chart e k) (evalChart e k n F hF) := by
  letI : Nonempty (chart e i₀) := ⟨⟨genericPoint Z, hi₀⟩⟩
  letI : Nonempty (chart e k) := hk
  have hW : Nonempty (chart e i₀ ⊓ chart e k : Z.Opens) := by
    have h := PreirreducibleSpace.isPreirreducible_univ (X := Z) (chart e i₀) (chart e k)
      (chart e i₀).isOpen (chart e k).isOpen
      ⟨genericPoint Z, trivial, hi₀⟩ ⟨hk.some.1, trivial, hk.some.2⟩
    obtain ⟨z, _, h1, h2⟩ := h; exact ⟨⟨z, h1, h2⟩⟩
  letI := hW
  let W : Z.Opens := chart e i₀ ⊓ chart e k
  let WP : (complexProjectiveSpace N).Opens := projChart N i₀ ⊓ projChart N k
  have hp : (complexProjectiveSpace N).presheaf.map (homOfLE (inf_le_left : WP ≤ projChart N i₀)).op
      (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X i₀)
        (HomogeneousLocalization.mk ⟨n, ⟨F, hF⟩, ⟨MvPolynomial.X i₀ ^ n, by simpa using (MvPolynomial.isHomogeneous_X ℂ i₀).pow n⟩, ⟨n, rfl⟩⟩)) *
      ((complexProjectiveSpace N).presheaf.map (homOfLE (inf_le_right : WP ≤ projChart N k)).op (projRatio N i₀ k)) ^ n =
      (complexProjectiveSpace N).presheaf.map (homOfLE (inf_le_right : WP ≤ projChart N k)).op
        (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)
          (HomogeneousLocalization.mk ⟨n, ⟨F, hF⟩, ⟨MvPolynomial.X k ^ n, by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow n⟩, ⟨n, rfl⟩⟩)) := by
    apply Subtype.ext; funext p; apply HomogeneousLocalization.val_injective
    let p0 : ProjectiveSpectrum (PGrading N) := p.1
    haveI : p0.asHomogeneousIdeal.toIdeal.IsPrime := p0.isPrime
    have h1 := ProjectiveSpectrum.Proj.awayToSection_apply (PGrading N) (MvPolynomial.X i₀)
      (HomogeneousLocalization.mk ⟨n, ⟨F, hF⟩, ⟨MvPolynomial.X i₀ ^ n, by simpa using (MvPolynomial.isHomogeneous_X ℂ i₀).pow n⟩, ⟨n, rfl⟩⟩) ⟨p0, p.2.1⟩
    have h2 := ProjectiveSpectrum.Proj.awayToSection_apply (PGrading N) (MvPolynomial.X k) (homRatio N i₀ k) ⟨p0, p.2.2⟩
    have h3 := ProjectiveSpectrum.Proj.awayToSection_apply (PGrading N) (MvPolynomial.X k)
      (HomogeneousLocalization.mk ⟨n, ⟨F, hF⟩, ⟨MvPolynomial.X k ^ n, by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow n⟩, ⟨n, rfl⟩⟩) ⟨p0, p.2.2⟩
    change ((ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X i₀) _).val ⟨p0, p.2.1⟩ *
      ((ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k) (homRatio N i₀ k)).val ⟨p0, p.2.2⟩) ^ n).val =
      ((ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k) _).val ⟨p0, p.2.2⟩).val
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow]
    refine (congrArg₂ (· * ·) h1 (congrArg (· ^ n) h2)).trans (Eq.trans ?_ h3.symm)
    change IsLocalization.map _ (RingHom.id _) _ (Localization.mk F ⟨MvPolynomial.X i₀ ^ n, _⟩) *
      (IsLocalization.map _ (RingHom.id _) _ (Localization.mk (MvPolynomial.X i₀) ⟨MvPolynomial.X k, _⟩)) ^ n =
      IsLocalization.map _ (RingHom.id _) _ (Localization.mk F ⟨MvPolynomial.X k ^ n, _⟩)
    simp only [Localization.mk_eq_mk', IsLocalization.map_mk', RingHom.id_apply]
    rw [← IsLocalization.mk'_pow, ← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq_mul]
    simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow]
    rw [← mul_assoc, show algebraMap (MvPolynomial (Fin (N + 1)) ℂ) _ (MvPolynomial.X k) ^ n =
        algebraMap (MvPolynomial (Fin (N + 1)) ℂ) _ (MvPolynomial.X k ^ n) from (map_pow _ _ _).symm,
      mul_right_comm (IsLocalization.mk' _ _ _), IsLocalization.mk'_spec]
  have he := congrArg (e.appLE WP W (fun _ hx => hx)) hp
  rw [map_mul, map_pow] at he
  have hmap (U₁ U₂ : (complexProjectiveSpace N).Opens) (hU : U₁ ≤ U₂) (hV : W ≤ e ⁻¹ᵁ U₁)
      (hV' : W ≤ e ⁻¹ᵁ U₂) (s : Γ(complexProjectiveSpace N, U₂)) :
      e.appLE U₁ W hV ((complexProjectiveSpace N).presheaf.map (homOfLE hU).op s) =
      Z.presheaf.map (homOfLE hV').op (e.appLE U₂ (e ⁻¹ᵁ U₂) le_rfl s) :=
    congrArg (fun g => g s)
      ((Scheme.Hom.map_appLE e hV (homOfLE hU).op).trans
        (Scheme.Hom.appLE_map e (le_rfl : e ⁻¹ᵁ U₂ ≤ e ⁻¹ᵁ U₂) (homOfLE hV').op).symm)
  have he1 := hmap WP (projChart N i₀) inf_le_left (fun _ hx => hx) (inf_le_left : W ≤ chart e i₀)
    (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X i₀)
      (HomogeneousLocalization.mk ⟨n, ⟨F, hF⟩, ⟨MvPolynomial.X i₀ ^ n, by simpa using (MvPolynomial.isHomogeneous_X ℂ i₀).pow n⟩, ⟨n, rfl⟩⟩))
  have he2 := hmap WP (projChart N k) inf_le_right (fun _ hx => hx) (inf_le_right : W ≤ chart e k) (projRatio N i₀ k)
  have he3 := hmap WP (projChart N k) inf_le_right (fun _ hx => hx) (inf_le_right : W ≤ chart e k)
    (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)
      (HomogeneousLocalization.mk ⟨n, ⟨F, hF⟩, ⟨MvPolynomial.X k ^ n, by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow n⟩, ⟨n, rfl⟩⟩))
  rw [he1, he2, he3] at he
  have hg := congrArg (Z.germToFunctionField W) he
  have hgr (U : Z.Opens) [Nonempty U] (hU : W ≤ U) (s : Γ(Z, U)) :
      Z.germToFunctionField W (Z.presheaf.map (homOfLE hU).op s) = Z.germToFunctionField U s :=
    TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE hU) (genericPoint Z) _ s
  haveI : Nonempty (e ⁻¹ᵁ projChart N i₀ : Z.Opens) := ⟨⟨genericPoint Z, hi₀⟩⟩
  haveI : Nonempty (e ⁻¹ᵁ projChart N k : Z.Opens) := hk
  rw [map_mul, map_pow] at hg
  rw [hgr (e ⁻¹ᵁ projChart N i₀) (inf_le_left : W ≤ chart e i₀)] at hg
  rw [hgr (e ⁻¹ᵁ projChart N k) (inf_le_right : W ≤ chart e k)] at hg
  rw [hgr (e ⁻¹ᵁ projChart N k) (inf_le_right : W ≤ chart e k)] at hg
  have hle_eq (q : Fin (N + 1)) : e.appLE (projChart N q) (e ⁻¹ᵁ projChart N q) le_rfl = e.app (projChart N q) := by
    dsimp only [Scheme.Hom.appLE]
    rw [show homOfLE (le_rfl : e ⁻¹ᵁ projChart N q ≤ e ⁻¹ᵁ projChart N q) = 𝟙 _ from Subsingleton.elim _ _,
      op_id, Z.presheaf.map_id, Category.comp_id]
  have htu_eq : ((transUnit e i₀ hi₀ k hk : Z.functionFieldˣ) : Z.functionField) =
      Z.germToFunctionField (e ⁻¹ᵁ projChart N k) (e.app (projChart N k) (projRatio N i₀ k)) := by
    change Z.germToFunctionField (chart e k) (e.appLE (projChart N k) (chart e k) le_rfl (projRatio N i₀ k)) = _
    have hk_eq := congrArg (fun g => g (projRatio N i₀ k)) (hle_eq k)
    exact congrArg (Z.germToFunctionField (e ⁻¹ᵁ projChart N k)) hk_eq
  rw [hle_eq i₀, hle_eq k] at hg
  rw [htu_eq]
  exact hg
/-- Helper: every section `s ∈ Γ(Z, chart e k)` lifts to `evalChart e k d G` for some `d`. -/
lemma exists_lift_evalChart {Z : Scheme} {N : ℕ} (e : Z ⟶ complexProjectiveSpace N)
    [IsClosedImmersion e] (k : Fin (N + 1)) (s : Γ(Z, chart e k)) :
    ∃ (d : ℕ) (G : CechSerre.PolyS N) (hG : G.IsHomogeneous d), evalChart e k d G hG = s := by
  have hsurj_e : Function.Surjective (e.app (projChart N k)) :=
    e.app_surjective (projChart N k) (isAffineOpen_projChart N k)
  obtain ⟨t, ht⟩ := hsurj_e s
  have hiso : IsIso (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)) :=
    (Proj.basicOpenIsoAway (PGrading N) (MvPolynomial.X k)
      (MvPolynomial.isHomogeneous_X ℂ k) Nat.zero_lt_one).isIso_hom
  obtain ⟨q, hq⟩ := (ConcreteCategory.bijective_of_isIso
    (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k))).2 t
  obtain ⟨⟨d, num, den, m, hm⟩, rfl⟩ := HomogeneousLocalization.mk_surjective q
  have hden : den.1 = MvPolynomial.X k ^ m := hm.symm
  have hd_eq : m = d := by
    by_cases h0 : (MvPolynomial.X k ^ m : CechSerre.PolyS N) = 0
    · exfalso
      have : (MvPolynomial.X k ^ m : CechSerre.PolyS N).eval (fun _ => (1 : ℂ)) = 0 := by rw [h0, map_zero]
      simp at this
    · have h1 := den.2
      rw [hden] at h1
      have h2 : (MvPolynomial.X k ^ m : CechSerre.PolyS N).IsHomogeneous m := by
        simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow m
      exact h2.inj_right h1 h0
  subst hd_eq
  refine ⟨m, num.1, num.2, ?_⟩
  rw [← ht, ← hq]
  unfold evalChart; congr 2; apply HomogeneousLocalization.val_injective
  dsimp [HomogeneousLocalization.val_mk]
  exact congrArg₂ (Localization.mk) rfl (Subtype.ext hden.symm)
set_option maxHeartbeats 800000 in
/-- Main Bridge 3 theorem: for `n ≫ 0`, `projectiveHilbertFunction e n = h^0(Z, O_Z(1)^⊗n)`. -/
theorem projectiveHilbertFunction_eq_h0 {Z : Scheme} [IsIntegral Z]
    (f : Z ⟶ Spec (CommRingCat.of ℂ)) {N : ℕ} (hN : 1 ≤ N)
    (e : Z ⟶ complexProjectiveSpace N) [IsClosedImmersion e]
    (hover : e ≫ projectiveSpaceToSpec N = f)
    (i₀ : Fin (N + 1)) (hi₀ : genericPoint Z ∈ chart e i₀) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      OMA.S_wp_nagata_biran_conjecture.projectiveHilbertFunction e n =
        cohomologyDimension f ((O1 e i₀ hi₀).pow n).sheaf 0 := by
  classical
  obtain ⟨n₀, hn₀⟩ := CechSerre.exists_surj_homogeneous_to_cech_H0 N hN (homIdeal e) (homIdeal_isHomogeneous e)
  refine ⟨n₀, fun n hn => ?_⟩
  letI : Nonempty (chart e i₀) := ⟨⟨genericPoint Z, hi₀⟩⟩
  letI : Module ℂ (cohomology ((O1 e i₀ hi₀).pow n).sheaf 0) :=
    Module.compHom _ (baseScalars f)
  letI : Module ℂ (cohomology (twistSheaf e i₀ hi₀ n) 0) :=
    Module.compHom _ (baseScalars f)
  have hcoh_iso : cohomologyDimension f ((O1 e i₀ hi₀).pow n).sheaf 0 =
      cohomologyDimension f (twistSheaf e i₀ hi₀ n) 0 :=
    (Fact.out (p := OMA.R_wp_nagata_biran_conjecture_R2.H1)).2.2.2.2.1 f (O1PowIso e i₀ hi₀ n) 0
  rw [hcoh_iso, (Fact.out (p := OMA.R_wp_nagata_biran_conjecture_R2.H1)).2.2.2.1]
  letI : Module ℂ (TwistSec e i₀ hi₀ n ⊤) := Module.compHom _ (baseScalars f)
  let vanishing : Submodule ℂ (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ n) :=
    Submodule.span ℂ {h | ∀ z : Z, h.val ∈ (projPt e z).asHomogeneousIdeal}
  have hvan_mem (h : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ n) :
      h ∈ vanishing ↔ ∀ z : Z, h.val ∈ (projPt e z).asHomogeneousIdeal := by
    constructor
    · intro hh
      refine Submodule.span_induction (fun x hx => hx) (fun z => (projPt e z).asHomogeneousIdeal.zero_mem)
        (fun x y _ _ hx hy z => (projPt e z).asHomogeneousIdeal.add_mem (hx z) (hy z))
        (fun c x _ hx z => by
          change (c • x.val) ∈ (projPt e z).asHomogeneousIdeal
          rw [MvPolynomial.smul_eq_C_mul]
          exact (projPt e z).asHomogeneousIdeal.toIdeal.mul_mem_left _ (hx z)) hh
    · exact fun hh => Submodule.subset_span hh
  let evalGlobal : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ n →ₗ[ℂ]
      TwistSec e i₀ hi₀ n ⊤ :=
    { toFun := fun F =>
        ⟨Z.germToFunctionField (chart e i₀) (evalChart e i₀ n F.1 F.2),
         fun h => absurd ⟨⟨genericPoint Z, trivial⟩⟩ h,
         fun k hk => by
           letI : Nonempty (chart e k) := ⟨⟨hk.some.1, hk.some.2.2⟩⟩
           refine ⟨Z.presheaf.map (homOfLE (inf_le_right : (⊤ ⊓ chart e k : Z.Opens) ≤ chart e k)).op
             (evalChart e k n F.1 F.2), ?_⟩
           rw [TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE inf_le_right) (genericPoint Z) _ _]
           have hcompat := evalChart_germ_compat e i₀ hi₀ k inferInstance n F.1 F.2
           rw [← Units.val_zpow_eq_zpow_val, zpow_natCast]
           exact hcompat.symm⟩
      map_add' := fun F G => TwistSec.ext <| by
        change Z.germToFunctionField (chart e i₀) (evalChart e i₀ n (F.1 + G.1) (F.2.add G.2)) = _
        have hG_hom : G.1.IsHomogeneous n := G.2
        rw [evalChart_add e i₀ n F.1 G.1 F.2 hG_hom, map_add]; rfl
      map_smul' := fun c F => TwistSec.ext <| by
        letI : Nonempty (⊤ : Z.Opens) := ⟨⟨genericPoint Z, trivial⟩⟩
        have hF_hom : F.1.IsHomogeneous n := F.2
        have hsm := evalChart_smul e i₀ n c F.1 hF_hom
        change Z.germToFunctionField (chart e i₀) (evalChart e i₀ n (c • F.1) _) =
          (if h : Nonempty (⊤ : Z.Opens) then Z.germToFunctionField ⊤ (baseScalars f c) *
            Z.germToFunctionField (chart e i₀) (evalChart e i₀ n F.1 hF_hom) else 0)
        rw [dif_pos (⟨⟨genericPoint Z, trivial⟩⟩ : Nonempty (⊤ : Z.Opens)), hsm, map_mul]
        congr 1
        subst hover
        exact TopCat.Presheaf.germ_res_apply Z.presheaf (chart e i₀).leTop (genericPoint Z) _ _ }
  have hker : LinearMap.ker evalGlobal = vanishing := by
    ext F; rw [LinearMap.mem_ker, hvan_mem]
    constructor
    · intro h0 z
      have hv : Z.germToFunctionField (chart e i₀) (evalChart e i₀ n F.1 F.2) = 0 := congrArg TwistSec.val h0
      have hc : evalChart e i₀ n F.1 F.2 = 0 := Z.germToFunctionField_injective (chart e i₀) (by rwa [map_zero])
      have hgen : F.1 ∈ (projPt e (genericPoint Z)).asHomogeneousIdeal :=
        (evalChart_eq_zero_iff e i₀ inferInstance n F.1 F.2).mp hc (genericPoint Z) hi₀
      have hspec : genericPoint Z ⤳ z :=
        (genericPoint_spec Z).specializes trivial
      have he_spec : projPt e (genericPoint Z) ⤳ projPt e z := hspec.map e.continuous
      have hle : (projPt e (genericPoint Z)).asHomogeneousIdeal.toIdeal ≤ (projPt e z).asHomogeneousIdeal.toIdeal :=
        proj_specializes_le he_spec
      exact hle hgen
    · intro hvan
      apply TwistSec.ext
      letI : Nonempty (⊤ : Z.Opens) := ⟨⟨genericPoint Z, trivial⟩⟩
      change Z.germToFunctionField (chart e i₀) (evalChart e i₀ n F.1 F.2) = 0
      rw [(evalChart_eq_zero_iff e i₀ inferInstance n F.1 F.2).mpr (fun z _ => hvan z), map_zero]
  have hsurj : Function.Surjective evalGlobal := by
    intro s
    have hlift_chart (k : Fin (N + 1)) : ∃ (a : ℕ) (p : CechSerre.PolyS N),
        ∃ hp : p.IsHomogeneous (n + a),
        ∀ hk : Nonempty (chart e k),
          letI := hk
          Z.germToFunctionField (chart e k) (evalChart e k (n + a) p hp) =
            s.val * ((transUnit e i₀ hi₀ k hk : Z.functionFieldˣ) : Z.functionField) ^ n := by
      by_cases hk : Nonempty (chart e k)
      · letI := hk
        have htop : (⊤ ⊓ chart e k : Z.Opens) = chart e k := top_inf_eq _
        have hmem := s.mem_chart k (htop.symm ▸ hk)
        let sk : Γ(Z, chart e k) := Z.presheaf.map (eqToHom htop.symm).op hmem.choose
        obtain ⟨d, G, hG, hGeq⟩ := exists_lift_evalChart e k sk
        refine ⟨d, G * MvPolynomial.X k ^ n,
          add_comm d n ▸ hG.mul (by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow n), fun _ => ?_⟩
        rw [show evalChart e k (n + d) (G * MvPolynomial.X k ^ n) _ = evalChart e k d G hG from by
          have := evalChart_mul_X e k d n G hG; convert this using 2; omega]
        rw [hGeq]
        have hg := TopCat.Presheaf.germ_res_apply Z.presheaf (eqToHom htop.symm) (genericPoint Z)
          ((genericPoint_spec Z).mem_open_set_iff (chart e k).isOpen |>.mpr
            ⟨hk.some.1, trivial, hk.some.2⟩) hmem.choose
        exact hg.trans (by simpa [zpow_natCast] using hmem.choose_spec)
      · exact ⟨0, 0, MvPolynomial.isHomogeneous_zero _ _ _, fun h => absurd h hk⟩
    choose a p hp_hom hp_val using hlift_chart
    let t : CechSerre.Cech (CechSerre.GrMod.poly N) n 0 := fun A =>
      let k := (Finset.card_eq_one.mp A.2).choose
      have hkA : A.1 = {k} := (Finset.card_eq_one.mp A.2).choose_spec
      ⟨LocalizedModule.mk (S := Submonoid.powers (CechSerre.ProdX N A.1)) (p k) (CechSerre.powEl N A.1 (a k)),
       ⟨p k, a k, by
         change p k ∈ if 0 ≤ ((n : ℤ) + (a k : ℤ) * (A.1.card : ℤ)) then
           MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ ((n : ℤ) + (a k : ℤ) * (A.1.card : ℤ)).toNat else ⊥
         have hc : A.1.card = 1 := A.2
         rw [hc, Nat.cast_one, mul_one, if_pos (by omega)]
         exact (by exact_mod_cast (show (n : ℤ) + (a k : ℤ) = (n + a k : ℕ) by push_cast; ring) :
           ((n : ℤ) + (a k : ℤ)).toNat = n + a k) ▸ hp_hom k, rfl⟩⟩
    have hcompat (A : CechSerre.Simp N 1) :
        ∃ u : (CechSerre.GrMod.ofIdeal N (homIdeal e) (homIdeal_isHomogeneous e)).loc A.1 n,
          LocalizedModule.map (Submonoid.powers (CechSerre.ProdX N A.1)) (homIdeal e).subtype u.1 =
            (CechSerre.cechDiff (CechSerre.GrMod.poly N) n 0 t A).1 := by
      obtain ⟨j, k, hjk, hAeq⟩ := Finset.card_eq_two.mp A.2
      have hdiff_ex : ∃ (H : CechSerre.PolyS N) (m : ℕ),
          H.IsHomogeneous (n + 2 * m) ∧
          (CechSerre.cechDiff (CechSerre.GrMod.poly N) n 0 t A).1 =
            LocalizedModule.mk H (CechSerre.powEl N A.1 m) := by
        obtain ⟨y, m, hy, hyeq⟩ := (CechSerre.cechDiff (CechSerre.GrMod.poly N) n 0 t A).2
        have hcard : A.1.card = 2 := A.2
        change y ∈ if 0 ≤ ((n : ℤ) + (m : ℤ) * (A.1.card : ℤ)) then
          MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ ((n : ℤ) + (m : ℤ) * (A.1.card : ℤ)).toNat else ⊥ at hy
        rw [hcard, if_pos (by omega)] at hy
        have hdeg : ((n : ℤ) + (m : ℤ) * (2 : ℕ)).toNat = n + 2 * m := by
          have : (n : ℤ) + (m : ℤ) * ((2 : ℕ) : ℤ) = ((n + 2 * m : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.toNat_natCast]
        exact ⟨y, m, hdeg ▸ hy, hyeq⟩
      obtain ⟨H, m, hH_hom, hH_eq⟩ := hdiff_ex
      have hH_van (z : Z) (hzj : z ∈ chart e j) (hzk : z ∈ chart e k) :
          H ∈ (projPt e z).asHomogeneousIdeal := by
        have hne_j : Nonempty (chart e j) := ⟨⟨z, hzj⟩⟩
        have hne_k : Nonempty (chart e k) := ⟨⟨z, hzk⟩⟩
        have hdiff_laur := congrArg (CechSerre.polyLocToLaur N A.1 n)
          (show CechSerre.cechDiff (CechSerre.GrMod.poly N) n 0 t A =
            ⟨LocalizedModule.mk H (CechSerre.powEl N A.1 m),
              ⟨H, m, by
                show H ∈ if 0 ≤ ((n : ℤ) + (m : ℤ) * (A.1.card : ℤ)) then
                  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ ((n : ℤ) + (m : ℤ) * (A.1.card : ℤ)).toNat else ⊥
                rw [show A.1.card = 2 from A.2, if_pos (by omega)]
                have hdeg : ((n : ℤ) + (m : ℤ) * ((2 : ℕ) : ℤ)).toNat = n + 2 * m := by
                  have : (n : ℤ) + (m : ℤ) * ((2 : ℕ) : ℤ) = ((n + 2 * m : ℕ) : ℤ) := by push_cast; ring
                  rw [this, Int.toNat_natCast]
                rw [hdeg]; exact hH_hom, rfl⟩⟩ from Subtype.ext hH_eq)
        have hjk_eval : ∀ (d : ℕ) (P : CechSerre.PolyS N) (hP : P.IsHomogeneous (n + 2 * d)),
            LocalizedModule.mk (S := Submonoid.powers (CechSerre.ProdX N A.1)) P (CechSerre.powEl N A.1 d) =
              (CechSerre.cechDiff (CechSerre.GrMod.poly N) n 0 t A).1 →
            ∀ w : Z, w ∈ chart e j → w ∈ chart e k → P ∈ (projPt e w).asHomogeneousIdeal := by
          intro d P hP hPeq w hwj hwk
          have hchoose_s (x : Fin (N + 1)) :
              (Finset.card_eq_one.mp (Finset.card_singleton x)).choose = x :=
            (Finset.singleton_injective (Finset.card_eq_one.mp (Finset.card_singleton x)).choose_spec).symm
          have hdiff_laur := congrArg (fun z =>
              AddMonoidAlgebra.single (((d + a j + a k : ℕ) : ℤ) • CechSerre.chiA N A.1) (1 : ℂ) *
                CechSerre.polyLocToLaur N A.1 n z)
            (show (⟨LocalizedModule.mk (S := Submonoid.powers (CechSerre.ProdX N A.1)) P (CechSerre.powEl N A.1 d),
              ⟨P, d, by
                show P ∈ if 0 ≤ ((n : ℤ) + (d : ℤ) * (A.1.card : ℤ)) then
                  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ ((n : ℤ) + (d : ℤ) * (A.1.card : ℤ)).toNat else ⊥
                rw [show A.1.card = 2 from A.2, if_pos (by omega)]
                have hdeg : ((n : ℤ) + (d : ℤ) * ((2 : ℕ) : ℤ)).toNat = n + 2 * d := by
                  have : (n : ℤ) + (d : ℤ) * ((2 : ℕ) : ℤ) = ((n + 2 * d : ℕ) : ℤ) := by push_cast; ring
                  rw [this, Int.toNat_natCast]
                rw [hdeg]; exact hP, rfl⟩⟩ : (CechSerre.GrMod.poly N).loc A.1 n) =
              CechSerre.cechDiff (CechSerre.GrMod.poly N) n 0 t A from Subtype.ext hPeq)
          have hP_gr : P ∈ (CechSerre.GrMod.poly N).gr ((n : ℤ) + (d : ℤ) * (A.1.card : ℤ)) := by
            show P ∈ if 0 ≤ ((n : ℤ) + (d : ℤ) * (A.1.card : ℤ)) then
              MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ ((n : ℤ) + (d : ℤ) * (A.1.card : ℤ)).toNat else ⊥
            rw [show A.1.card = 2 from A.2, if_pos (by omega)]
            have hdeg : ((n : ℤ) + (d : ℤ) * ((2 : ℕ) : ℤ)).toNat = n + 2 * d := by
              have : (n : ℤ) + (d : ℤ) * ((2 : ℕ) : ℤ) = ((n + 2 * d : ℕ) : ℤ) := by push_cast; ring
              rw [this, Int.toNat_natCast]
            rw [hdeg]; exact hP
          have hL : AddMonoidAlgebra.single (((d + a j + a k : ℕ) : ℤ) • CechSerre.chiA N A.1) (1 : ℂ) *
              CechSerre.polyLocToLaur N A.1 n
                ⟨LocalizedModule.mk P (CechSerre.powEl N A.1 d), ⟨P, d, hP_gr, rfl⟩⟩ =
              CechSerre.toLaur N (MvPolynomial.X j ^ (a j + a k) * MvPolynomial.X k ^ (a j + a k) * P) := by
            rw [CechSerre.polyLocToLaur_mk N A.1 n P d hP_gr, ← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul,
              map_mul, map_mul, map_pow, map_pow]
            have hchi : ((d + a j + a k : ℕ) : ℤ) • CechSerre.chiA N A.1 + -(d : ℤ) • CechSerre.chiA N A.1 =
                ((a j + a k : ℕ) : ℤ) • CechSerre.chiA N A.1 := by funext i; simp; ring
            rw [hchi, show CechSerre.toLaur N (MvPolynomial.X j) = AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1 by simp [CechSerre.toLaur],
              show CechSerre.toLaur N (MvPolynomial.X k) = AddMonoidAlgebra.single (Pi.single k (1 : ℤ)) 1 by simp [CechSerre.toLaur],
              AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_pow, one_pow,
              AddMonoidAlgebra.single_mul_single, one_mul]
            congr 1; congr 1; funext i
            simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.single_apply, CechSerre.chiA, hAeq,
              Finset.mem_insert, Finset.mem_singleton]
            by_cases hij : i = j
            · subst hij; simp [hjk]
            · by_cases hik : i = k
              · subst hik; simp [hjk.symm]
              · simp [hij, hik]
          have hR_raw : CechSerre.polyLocToLaur N A.1 n (CechSerre.cechDiff (CechSerre.GrMod.poly N) n 0 t A) =
              CechSerre.sgn A.1 j • (AddMonoidAlgebra.single (-(a k : ℤ) • CechSerre.chiA N {k}) (1 : ℂ) * CechSerre.toLaur N (p k)) +
              CechSerre.sgn A.1 k • (AddMonoidAlgebra.single (-(a j : ℤ) • CechSerre.chiA N {j}) (1 : ℂ) * CechSerre.toLaur N (p j)) := by
            unfold CechSerre.cechDiff
            rw [map_sum]
            have hmem_j : j ∈ A.1 := by rw [hAeq]; simp
            have hmem_k : k ∈ A.1 := by rw [hAeq]; simp
            have hattach : A.1.attach = {⟨j, hmem_j⟩, ⟨k, hmem_k⟩} := by
              ext ⟨x, hx⟩; simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton,
                Subtype.mk.injEq, true_iff]
              simpa [hAeq] using hx
            rw [hattach, Finset.sum_pair (by intro h; exact hjk (congrArg Subtype.val h)), map_smul, map_smul]
            have h1 : A.1.erase j = {k} := by rw [hAeq, Finset.erase_insert (by simp [hjk])]
            have h2 : A.1.erase k = {j} := by
              rw [hAeq, Finset.pair_comm, Finset.erase_insert (by simp [hjk.symm])]
            have ht_eq (B : CechSerre.Simp N 0) (x : Fin (N + 1)) (hB : B.1 = {x}) :
                CechSerre.polyLocToLaur N B.1 n (t B) =
                  AddMonoidAlgebra.single (-(a x : ℤ) • CechSerre.chiA N {x}) (1 : ℂ) * CechSerre.toLaur N (p x) := by
              have hch : (Finset.card_eq_one.mp B.2).choose = x :=
                Finset.singleton_injective ((Finset.card_eq_one.mp B.2).choose_spec.symm.trans hB)
              have hpx_gr : p x ∈ (CechSerre.GrMod.poly N).gr ((n : ℤ) + (a x : ℤ) * (({x} : Finset (Fin (N + 1))).card : ℤ)) := by
                show p x ∈ if 0 ≤ ((n : ℤ) + (a x : ℤ) * (({x} : Finset (Fin (N + 1))).card : ℤ)) then
                  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ _ else ⊥
                rw [Finset.card_singleton, Nat.cast_one, mul_one, if_pos (by omega)]
                exact (by exact_mod_cast (show (n : ℤ) + (a x : ℤ) = (n + a x : ℕ) by push_cast; ring) :
                  ((n : ℤ) + (a x : ℤ)).toNat = n + a x) ▸ hp_hom x
              have hmem_x : LocalizedModule.mk (S := Submonoid.powers (CechSerre.ProdX N {x})) (p x)
                  (CechSerre.powEl N {x} (a x)) ∈ (CechSerre.GrMod.poly N).loc {x} n :=
                ⟨p x, a x, hpx_gr, rfl⟩
              have hsub_t : CechSerre.polyLocToLaur N B.1 n (t B) =
                  CechSerre.polyLocToLaur N {x} n
                    ⟨LocalizedModule.mk (S := Submonoid.powers (CechSerre.ProdX N {x})) (p x)
                      (CechSerre.powEl N {x} (a x)), hmem_x⟩ := by
                have hB' : B = ⟨{x}, Finset.card_singleton x⟩ := Subtype.ext hB
                subst hB'
                congr 1; apply Subtype.ext
                dsimp only [t]; rw [hch]
              rw [hsub_t]
              exact CechSerre.polyLocToLaur_mk N {x} n (p x) (a x) hpx_gr
            have hr1 : CechSerre.polyLocToLaur N A.1 n
                ((CechSerre.GrMod.poly N).locRes (Finset.erase_subset j A.1) n
                  (t ⟨A.1.erase j, by rw [h1]; exact Finset.card_singleton k⟩)) =
                AddMonoidAlgebra.single (-(a k : ℤ) • CechSerre.chiA N {k}) (1 : ℂ) * CechSerre.toLaur N (p k) :=
              (CechSerre.polyLocToLaur_locRes _ _ _ _).trans (ht_eq ⟨A.1.erase j, by rw [h1]; exact Finset.card_singleton k⟩ k h1)
            have hr2 : CechSerre.polyLocToLaur N A.1 n
                ((CechSerre.GrMod.poly N).locRes (Finset.erase_subset k A.1) n
                  (t ⟨A.1.erase k, by rw [h2]; exact Finset.card_singleton j⟩)) =
                AddMonoidAlgebra.single (-(a j : ℤ) • CechSerre.chiA N {j}) (1 : ℂ) * CechSerre.toLaur N (p j) :=
              (CechSerre.polyLocToLaur_locRes _ _ _ _).trans (ht_eq ⟨A.1.erase k, by rw [h2]; exact Finset.card_singleton j⟩ j h2)
            rw [hr1, hr2]
          have hpoly_P : MvPolynomial.X j ^ (a j + a k) * MvPolynomial.X k ^ (a j + a k) * P =
              MvPolynomial.C (CechSerre.sgn A.1 j) * (MvPolynomial.X j ^ (d + a j + a k) * MvPolynomial.X k ^ (d + a j) * p k) +
              MvPolynomial.C (CechSerre.sgn A.1 k) * (MvPolynomial.X k ^ (d + a j + a k) * MvPolynomial.X j ^ (d + a k) * p j) := by
            apply CechSerre.toLaur_injective N
            rw [← hL, hdiff_laur, hR_raw, mul_add, map_add]
            have hterm (x y : Fin (N + 1)) (hxy : x ≠ y) (hAxy : A.1 = {x, y})
                (ax : ℕ) (hax : ax = a j ∨ ax = a k) (px : CechSerre.PolyS N) (sx : ℂ) :
                AddMonoidAlgebra.single (((d + a j + a k : ℕ) : ℤ) • CechSerre.chiA N A.1) (1 : ℂ) *
                  (sx • (AddMonoidAlgebra.single (-(ax : ℤ) • CechSerre.chiA N {x}) (1 : ℂ) * CechSerre.toLaur N px)) =
                CechSerre.toLaur N (MvPolynomial.C sx *
                  (MvPolynomial.X y ^ (d + a j + a k) * MvPolynomial.X x ^ (d + a j + a k - ax) * px)) := by
              have hle : ax ≤ d + a j + a k := by rcases hax with rfl | rfl <;> omega
              rw [mul_smul_comm, ← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul,
                ← smul_mul_assoc, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
                map_mul, map_mul, map_mul, map_pow, map_pow,
                show CechSerre.toLaur N (MvPolynomial.C sx) = AddMonoidAlgebra.single 0 sx by
                  simp [CechSerre.toLaur, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def],
                show CechSerre.toLaur N (MvPolynomial.X y) = AddMonoidAlgebra.single (Pi.single y (1 : ℤ)) 1 by simp [CechSerre.toLaur],
                show CechSerre.toLaur N (MvPolynomial.X x) = AddMonoidAlgebra.single (Pi.single x (1 : ℤ)) 1 by simp [CechSerre.toLaur],
                AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_pow, one_pow,
                AddMonoidAlgebra.single_mul_single, one_mul, ← mul_assoc, AddMonoidAlgebra.single_mul_single,
                zero_add, mul_one]
              have h_exp : ((d + a j + a k : ℕ) : ℤ) • CechSerre.chiA N A.1 + -(ax : ℤ) • CechSerre.chiA N {x} =
                  (d + a j + a k) • Pi.single y (1 : ℤ) + (d + a j + a k - ax) • Pi.single x (1 : ℤ) := by
                funext i
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.single_apply,
                  CechSerre.chiA, hAxy, Finset.mem_insert, Finset.mem_singleton]
                by_cases hi1 : i = x
                · subst hi1; simp [hxy]; omega
                · by_cases hi2 : i = y
                  · subst hi2; simp [hxy.symm]
                  · simp [hi1, hi2]
              rw [h_exp]
            have hA_kj : A.1 = {k, j} := by rw [hAeq, Finset.pair_comm]
            have ht1 := hterm k j hjk.symm hA_kj (a k) (Or.inr rfl) (p k) (CechSerre.sgn A.1 j)
            have ht2 := hterm j k hjk hAeq (a j) (Or.inl rfl) (p j) (CechSerre.sgn A.1 k)
            rw [ht1, ht2]
            rw [show d + a j + a k - a k = d + a j by omega,
              show d + a j + a k - a j = d + a k by omega]
          have hsign_opp : CechSerre.sgn A.1 j = -CechSerre.sgn A.1 k := by
            unfold CechSerre.sgn CechSerre.pos
            rw [hAeq]
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · have h1 : (({j, k} : Finset (Fin (N + 1))).filter (· < j)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x hx
                simp at hx; rcases hx with rfl | rfl <;> [exact lt_irrefl _; exact not_lt.mpr hlt.le]
              have h2 : (({j, k} : Finset (Fin (N + 1))).filter (· < k)).card = 1 := by
                rw [show ({j, k} : Finset (Fin (N + 1))).filter (· < k) = {j} by
                  ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl, hx⟩; rfl; exact absurd hx (lt_irrefl _)
                  · rintro rfl; exact ⟨Or.inl rfl, hlt⟩, Finset.card_singleton]
              rw [h1, h2]; norm_num
            · have h1 : (({j, k} : Finset (Fin (N + 1))).filter (· < j)).card = 1 := by
                rw [show ({j, k} : Finset (Fin (N + 1))).filter (· < j) = {k} by
                  ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl, hx⟩; exact absurd hx (lt_irrefl _); rfl
                  · rintro rfl; exact ⟨Or.inr rfl, hgt⟩, Finset.card_singleton]
              have h2 : (({j, k} : Finset (Fin (N + 1))).filter (· < k)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x hx
                simp at hx; rcases hx with rfl | rfl <;> [exact not_lt.mpr hgt.le; exact lt_irrefl _]
              rw [h1, h2]; norm_num
          have hsec_eq : Z.germToFunctionField (chart e j) (evalChart e j (n + a j) (p j) (hp_hom j)) *
              ((transUnit e i₀ hi₀ k hne_k : Z.functionFieldˣ) : Z.functionField) ^ n =
              Z.germToFunctionField (chart e k) (evalChart e k (n + a k) (p k) (hp_hom k)) *
              ((transUnit e i₀ hi₀ j hne_j : Z.functionFieldˣ) : Z.functionField) ^ n := by
            rw [hp_val j hne_j, hp_val k hne_k]; ring
          have hvan_diff : MvPolynomial.X j ^ (d + a j + a k) * MvPolynomial.X k ^ (d + a j) * p k -
              MvPolynomial.X k ^ (d + a j + a k) * MvPolynomial.X j ^ (d + a k) * p j ∈
              (projPt e w).asHomogeneousIdeal := by
            let Q : CechSerre.PolyS N := MvPolynomial.X j ^ (a j) * p k - MvPolynomial.X k ^ (a k) * p j
            have hQ1 : (MvPolynomial.X j ^ a j * p k).IsHomogeneous (n + a j + a k) :=
              (show a j + (n + a k) = n + a j + a k by omega) ▸
                (show (MvPolynomial.X j ^ a j : CechSerre.PolyS N).IsHomogeneous (a j) by
                  simpa using (MvPolynomial.isHomogeneous_X ℂ j).pow (a j)).mul (hp_hom k)
            have hQ2 : (MvPolynomial.X k ^ a k * p j).IsHomogeneous (n + a j + a k) :=
              (show a k + (n + a j) = n + a j + a k by omega) ▸
                (show (MvPolynomial.X k ^ a k : CechSerre.PolyS N).IsHomogeneous (a k) by
                  simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow (a k)).mul (hp_hom j)
            have hQ_hom : Q.IsHomogeneous (n + a j + a k) := hQ1.sub hQ2
            have hfac : MvPolynomial.X j ^ (d + a j + a k) * MvPolynomial.X k ^ (d + a j) * p k -
                MvPolynomial.X k ^ (d + a j + a k) * MvPolynomial.X j ^ (d + a k) * p j =
                MvPolynomial.X j ^ (d + a k) * MvPolynomial.X k ^ (d + a j) * Q := by
              dsimp [Q]; ring
            rw [hfac]
            apply (projPt e w).asHomogeneousIdeal.toIdeal.mul_mem_left
            have hQ_zero : Z.germToFunctionField (chart e k) (evalChart e k (n + a j + a k) Q hQ_hom) = 0 := by
              have hWjk : Nonempty (chart e j ⊓ chart e k : Z.Opens) := ⟨⟨w, hwj, hwk⟩⟩
              letI := hWjk
              letI := hne_j; letI := hne_k
              have h1 : evalChart e k (n + a j + a k) Q hQ_hom =
                  evalChart e k (n + a j + a k) (MvPolynomial.X j ^ a j * p k) hQ1 -
                  evalChart e k (n + a j + a k) (MvPolynomial.X k ^ a k * p j) hQ2 := by
                have hQ2_neg : ((-1 : ℂ) • (MvPolynomial.X k ^ a k * p j)).IsHomogeneous (n + a j + a k) := by
                  rw [MvPolynomial.smul_eq_C_mul]
                  simpa using (MvPolynomial.isHomogeneous_C (Fin (N + 1)) (-1 : ℂ)).mul hQ2
                have hev_eq : evalChart e k (n + a j + a k) Q hQ_hom =
                    evalChart e k (n + a j + a k) (MvPolynomial.X j ^ a j * p k + (-1 : ℂ) • (MvPolynomial.X k ^ a k * p j)) (hQ1.add hQ2_neg) := by
                  have hsub : Q = MvPolynomial.X j ^ a j * p k + (-1 : ℂ) • (MvPolynomial.X k ^ a k * p j) := by
                    dsimp [Q]; simp [sub_eq_add_neg]
                  unfold evalChart; congr 2; apply HomogeneousLocalization.val_injective
                  dsimp [HomogeneousLocalization.val_mk]
                  exact congrArg (fun g => Localization.mk g _) hsub
                rw [hev_eq, evalChart_add e k (n + a j + a k) _ _ hQ1 hQ2_neg,
                  evalChart_smul e k (n + a j + a k) (-1 : ℂ) _ hQ2]
                simp [sub_eq_add_neg]
              have hdiv_1 : evalChart e k (n + a j + a k) (MvPolynomial.X j ^ a j * p k) hQ1 =
                  chartRatio e j k ^ a j * evalChart e k (n + a k) (p k) (hp_hom k) := by
                unfold evalChart chartRatio projRatio
                have hle_k : e.appLE (projChart N k) (chart e k) le_rfl = e.app (projChart N k) := by
                  dsimp only [Scheme.Hom.appLE, chart]
                  rw [show homOfLE (le_rfl : e ⁻¹ᵁ projChart N k ≤ e ⁻¹ᵁ projChart N k) = 𝟙 _ from Subsingleton.elim _ _,
                    op_id, Z.presheaf.map_id, Category.comp_id]
                rw [hle_k]
                have hm_e : ∀ x y, (e.app (projChart N k)) (x * y) =
                    (e.app (projChart N k)) x * (e.app (projChart N k)) y :=
                  fun x y => map_mul (e.app (projChart N k)).hom x y
                have hp_e : ∀ x m, (e.app (projChart N k)) (x ^ m) =
                    (e.app (projChart N k)) x ^ m :=
                  fun x m => map_pow (e.app (projChart N k)).hom x m
                have hm_a : ∀ x y, (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)) (x * y) =
                    (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)) x *
                    (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)) y :=
                  fun x y => map_mul (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)).hom x y
                have hp_a : ∀ x m, (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)) (x ^ m) =
                    (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)) x ^ m :=
                  fun x m => map_pow (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)).hom x m
                have hloc_eq : (HomogeneousLocalization.mk
                    ⟨n + a j + a k, ⟨MvPolynomial.X j ^ a j * p k, hQ1⟩,
                      ⟨MvPolynomial.X k ^ (n + a j + a k), by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow (n + a j + a k)⟩,
                      pow_mem (Submonoid.mem_powers (MvPolynomial.X k)) (n + a j + a k)⟩ : HomogeneousLocalization.Away (PGrading N) (MvPolynomial.X k)) =
                    homRatio N j k ^ a j *
                    HomogeneousLocalization.mk
                      ⟨n + a k, ⟨p k, hp_hom k⟩,
                        ⟨MvPolynomial.X k ^ (n + a k), by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow (n + a k)⟩,
                        pow_mem (Submonoid.mem_powers (MvPolynomial.X k)) (n + a k)⟩ := by
                  apply HomogeneousLocalization.val_injective
                  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow]
                  dsimp [homRatio, HomogeneousLocalization.val_mk]
                  simp only [Localization.mk_eq_mk']
                  rw [← IsLocalization.mk'_pow, ← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq_mul]
                  simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow]
                  rw [show (algebraMap (MvPolynomial (Fin (N + 1)) ℂ) (Localization (Submonoid.powers (MvPolynomial.X k)))) (MvPolynomial.X k) ^ (n + a j + a k) =
                      algebraMap (MvPolynomial (Fin (N + 1)) ℂ) (Localization (Submonoid.powers (MvPolynomial.X k)))
                        ((⟨MvPolynomial.X k, Submonoid.mem_powers _⟩ ^ a j *
                          ⟨MvPolynomial.X k ^ (n + a k), pow_mem (Submonoid.mem_powers _) _⟩ :
                          Submonoid.powers (MvPolynomial.X k)).1) by
                      rw [← map_pow]; congr 1
                      simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, ← pow_add]; congr 1; omega,
                    IsLocalization.mk'_spec, map_mul, map_pow]
                exact (congrArg (e.app (projChart N k))
                  ((congrArg (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)) hloc_eq).trans
                    ((hm_a _ _).trans (congrArg (· * _) (hp_a _ _))))).trans
                  ((hm_e _ _).trans (congrArg (· * _) (hp_e _ _)))
              have hdiv_2 : Z.germToFunctionField (chart e k) (evalChart e k (n + a j + a k) (MvPolynomial.X k ^ a k * p j) hQ2) =
                  Z.germToFunctionField (chart e k) (chartRatio e j k) ^ (n + a j) *
                  Z.germToFunctionField (chart e j) (evalChart e j (n + a j) (p j) (hp_hom j)) := by
                have hmul_k : evalChart e k (n + a j + a k) (MvPolynomial.X k ^ a k * p j) hQ2 =
                    evalChart e k (n + a j) (p j) (hp_hom j) := by
                  have hsw : MvPolynomial.X k ^ a k * p j = p j * MvPolynomial.X k ^ a k := mul_comm _ _
                  have h1 : evalChart e k (n + a j + a k) (MvPolynomial.X k ^ a k * p j) hQ2 =
                      evalChart e k (n + a j + a k) (p j * MvPolynomial.X k ^ a k)
                        ((hp_hom j).mul (by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow (a k))) := by
                    unfold evalChart; congr 2; apply HomogeneousLocalization.val_injective
                    exact congrArg (fun g => Localization.mk g _) hsw
                  exact h1.trans (evalChart_mul_X e k (n + a j) (a k) (p j) (hp_hom j))
                rw [hmul_k]
                let Wjk : Z.Opens := chart e j ⊓ chart e k
                let WPjk : (complexProjectiveSpace N).Opens := projChart N j ⊓ projChart N k
                have hp : (complexProjectiveSpace N).presheaf.map (homOfLE (inf_le_right : WPjk ≤ projChart N k)).op
                    (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)
                      (HomogeneousLocalization.mk ⟨n + a j, ⟨p j, hp_hom j⟩,
                        ⟨MvPolynomial.X k ^ (n + a j), by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow (n + a j)⟩,
                        ⟨n + a j, rfl⟩⟩)) =
                    (complexProjectiveSpace N).presheaf.map (homOfLE (inf_le_right : WPjk ≤ projChart N k)).op
                      (projRatio N j k) ^ (n + a j) *
                    (complexProjectiveSpace N).presheaf.map (homOfLE (inf_le_left : WPjk ≤ projChart N j)).op
                      (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X j)
                        (HomogeneousLocalization.mk ⟨n + a j, ⟨p j, hp_hom j⟩,
                          ⟨MvPolynomial.X j ^ (n + a j), by simpa using (MvPolynomial.isHomogeneous_X ℂ j).pow (n + a j)⟩,
                          ⟨n + a j, rfl⟩⟩)) := by
                  apply Subtype.ext; funext pt; apply HomogeneousLocalization.val_injective
                  let p0 : ProjectiveSpectrum (PGrading N) := pt.1
                  haveI : p0.asHomogeneousIdeal.toIdeal.IsPrime := p0.isPrime
                  have ha := ProjectiveSpectrum.Proj.awayToSection_apply (PGrading N) (MvPolynomial.X k)
                    (HomogeneousLocalization.mk ⟨n + a j, ⟨p j, hp_hom j⟩,
                      ⟨MvPolynomial.X k ^ (n + a j), by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow (n + a j)⟩,
                      pow_mem (Submonoid.mem_powers _) _⟩) ⟨p0, pt.2.2⟩
                  have hb := ProjectiveSpectrum.Proj.awayToSection_apply (PGrading N) (MvPolynomial.X k) (homRatio N j k) ⟨p0, pt.2.2⟩
                  have hc := ProjectiveSpectrum.Proj.awayToSection_apply (PGrading N) (MvPolynomial.X j)
                    (HomogeneousLocalization.mk ⟨n + a j, ⟨p j, hp_hom j⟩,
                      ⟨MvPolynomial.X j ^ (n + a j), by simpa using (MvPolynomial.isHomogeneous_X ℂ j).pow (n + a j)⟩,
                      pow_mem (Submonoid.mem_powers _) _⟩) ⟨p0, pt.2.1⟩
                  change ((ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k) _).val ⟨p0, pt.2.2⟩).val =
                    (((ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k) (homRatio N j k)).val ⟨p0, pt.2.2⟩) ^ (n + a j) *
                      (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X j) _).val ⟨p0, pt.2.1⟩).val
                  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow]
                  refine ha.trans (Eq.trans ?_ (congrArg₂ (· * ·) (congrArg (· ^ (n + a j)) hb) hc).symm)
                  change IsLocalization.map _ (RingHom.id _) _ (Localization.mk (p j) ⟨MvPolynomial.X k ^ (n + a j), _⟩) =
                    (IsLocalization.map _ (RingHom.id _) _ (Localization.mk (MvPolynomial.X j) ⟨MvPolynomial.X k, _⟩)) ^ (n + a j) *
                    IsLocalization.map _ (RingHom.id _) _ (Localization.mk (p j) ⟨MvPolynomial.X j ^ (n + a j), _⟩)
                  simp only [Localization.mk_eq_mk', IsLocalization.map_mk', RingHom.id_apply]
                  rw [← IsLocalization.mk'_pow, ← IsLocalization.mk'_mul,
                    ← Localization.mk_eq_mk', Localization.mk_eq_mk_iff]
                  rw [Localization.r_iff_exists]
                  refine ⟨1, ?_⟩
                  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow]
                  ring
                have he := congrArg (e.appLE WPjk Wjk (fun _ hx => hx)) hp
                rw [map_mul, map_pow] at he
                have hmap (U₁ U₂ : (complexProjectiveSpace N).Opens) (hU : U₁ ≤ U₂) (hV : Wjk ≤ e ⁻¹ᵁ U₁)
                    (hV' : Wjk ≤ e ⁻¹ᵁ U₂) (sec : Γ(complexProjectiveSpace N, U₂)) :
                    e.appLE U₁ Wjk hV ((complexProjectiveSpace N).presheaf.map (homOfLE hU).op sec) =
                    Z.presheaf.map (homOfLE hV').op (e.appLE U₂ (e ⁻¹ᵁ U₂) le_rfl sec) :=
                  congrArg (fun g => g sec)
                    ((Scheme.Hom.map_appLE e hV (homOfLE hU).op).trans
                      (Scheme.Hom.appLE_map e (le_rfl : e ⁻¹ᵁ U₂ ≤ e ⁻¹ᵁ U₂) (homOfLE hV').op).symm)
                have he1 := hmap WPjk (projChart N k) inf_le_right (fun _ hx => hx) (inf_le_right : Wjk ≤ chart e k)
                  (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X k)
                    (HomogeneousLocalization.mk ⟨n + a j, ⟨p j, hp_hom j⟩,
                      ⟨MvPolynomial.X k ^ (n + a j), by simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow (n + a j)⟩,
                      pow_mem (Submonoid.mem_powers _) _⟩))
                have he2 := hmap WPjk (projChart N k) inf_le_right (fun _ hx => hx) (inf_le_right : Wjk ≤ chart e k) (projRatio N j k)
                have he3 := hmap WPjk (projChart N j) inf_le_left (fun _ hx => hx) (inf_le_left : Wjk ≤ chart e j)
                  (ProjectiveSpectrum.Proj.awayToSection (PGrading N) (MvPolynomial.X j)
                    (HomogeneousLocalization.mk ⟨n + a j, ⟨p j, hp_hom j⟩,
                      ⟨MvPolynomial.X j ^ (n + a j), by simpa using (MvPolynomial.isHomogeneous_X ℂ j).pow (n + a j)⟩,
                      pow_mem (Submonoid.mem_powers _) _⟩))
                rw [he1, he2, he3] at he
                have hg := congrArg (Z.germToFunctionField Wjk) he
                haveI : Nonempty (e ⁻¹ᵁ projChart N k : Z.Opens) := hne_k
                haveI : Nonempty (e ⁻¹ᵁ projChart N j : Z.Opens) := hne_j
                have hgr (U : Z.Opens) [Nonempty U] (hU : Wjk ≤ U) (sec : Γ(Z, U)) :
                    Z.germToFunctionField Wjk (Z.presheaf.map (homOfLE hU).op sec) = Z.germToFunctionField U sec :=
                  TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE hU) (genericPoint Z) _ sec
                rw [map_mul, map_pow] at hg
                rw [hgr (e ⁻¹ᵁ projChart N k) (inf_le_right : Wjk ≤ e ⁻¹ᵁ projChart N k)] at hg
                rw [hgr (e ⁻¹ᵁ projChart N k) (inf_le_right : Wjk ≤ e ⁻¹ᵁ projChart N k)] at hg
                rw [hgr (e ⁻¹ᵁ projChart N j) (inf_le_left : Wjk ≤ e ⁻¹ᵁ projChart N j)] at hg
                have hle_eq (q : Fin (N + 1)) : e.appLE (projChart N q) (e ⁻¹ᵁ projChart N q) le_rfl = e.app (projChart N q) := by
                  dsimp only [Scheme.Hom.appLE]
                  rw [show homOfLE (le_rfl : e ⁻¹ᵁ projChart N q ≤ e ⁻¹ᵁ projChart N q) = 𝟙 _ from Subsingleton.elim _ _,
                    op_id, Z.presheaf.map_id, Category.comp_id]
                rw [hle_eq k, hle_eq j] at hg
                have hcr : chartRatio e j k = e.app (projChart N k) (projRatio N j k) :=
                  congrArg (fun g => g (projRatio N j k)) (hle_eq k)
                rw [hcr]
                exact hg
              rw [h1, map_sub, hdiv_1, map_mul, map_pow, hdiv_2,
                hp_val k hne_k, hp_val j hne_j,
                chartRatio_germ_eq e i₀ hi₀ j k hne_j hne_k]
              have huj : (transUnit e i₀ hi₀ j hne_j : Z.functionField) ≠ 0 := Units.ne_zero _
              have huk : (transUnit e i₀ hi₀ k hne_k : Z.functionField) ≠ 0 := Units.ne_zero _
              rw [mul_pow, mul_pow, inv_pow, inv_pow, pow_add, pow_add]
              field_simp [huj, huk]
              ring
            have hev_Q : evalChart e k (n + a j + a k) Q hQ_hom = 0 :=
              Z.germToFunctionField_injective (chart e k) (by rwa [map_zero])
            exact (evalChart_eq_zero_iff e k hne_k _ Q hQ_hom).mp hev_Q w hwk
          have hmul_in : MvPolynomial.X j ^ (a j + a k) * MvPolynomial.X k ^ (a j + a k) * P ∈
              (projPt e w).asHomogeneousIdeal := by
            rw [hpoly_P, hsign_opp, map_neg, neg_mul, ← sub_eq_neg_add]
            rw [show MvPolynomial.C (CechSerre.sgn A.1 k) * (MvPolynomial.X k ^ (d + a j + a k) * MvPolynomial.X j ^ (d + a k) * p j) -
                MvPolynomial.C (CechSerre.sgn A.1 k) * (MvPolynomial.X j ^ (d + a j + a k) * MvPolynomial.X k ^ (d + a j) * p k) =
                -(MvPolynomial.C (CechSerre.sgn A.1 k) * (MvPolynomial.X j ^ (d + a j + a k) * MvPolynomial.X k ^ (d + a j) * p k -
                  MvPolynomial.X k ^ (d + a j + a k) * MvPolynomial.X j ^ (d + a k) * p j)) by ring]
            exact (projPt e w).asHomogeneousIdeal.toIdeal.neg_mem
              ((projPt e w).asHomogeneousIdeal.toIdeal.mul_mem_left _ hvan_diff)
          have hxj_not : MvPolynomial.X j ∉ (projPt e w).asHomogeneousIdeal := hwj
          have hxk_not : MvPolynomial.X k ∉ (projPt e w).asHomogeneousIdeal := hwk
          have hp_w := (projPt e w).isPrime
          rcases hp_w.mem_or_mem hmul_in with h1 | h2
          · rcases hp_w.mem_or_mem h1 with h11 | h12
            · exact absurd (hp_w.mem_of_pow_mem (a j + a k) h11) hxj_not
            · exact absurd (hp_w.mem_of_pow_mem (a j + a k) h12) hxk_not
          · exact h2
        exact hjk_eval m H hH_hom hH_eq.symm z hzj hzk
      have hmem_I : CechSerre.ProdX N A.1 * H ∈ homIdeal e := by
        rw [homIdeal, Ideal.mem_iInf]; intro z
        by_cases hzj : z ∈ chart e j
        · by_cases hzk : z ∈ chart e k
          · exact (projPt e z).asHomogeneousIdeal.toIdeal.mul_mem_left _ (hH_van z hzj hzk)
          · apply (projPt e z).asHomogeneousIdeal.toIdeal.mul_mem_right
            have hx : MvPolynomial.X k ∈ (projPt e z).asHomogeneousIdeal := by
              change projPt e z ∉ ProjectiveSpectrum.basicOpen (PGrading N) (MvPolynomial.X k) at hzk
              simpa [ProjectiveSpectrum.mem_basicOpen] using hzk
            rw [CechSerre.ProdX, hAeq, Finset.prod_pair hjk]
            exact (projPt e z).asHomogeneousIdeal.toIdeal.mul_mem_left _ hx
        · apply (projPt e z).asHomogeneousIdeal.toIdeal.mul_mem_right
          have hx : MvPolynomial.X j ∈ (projPt e z).asHomogeneousIdeal := by
            change projPt e z ∉ ProjectiveSpectrum.basicOpen (PGrading N) (MvPolynomial.X j) at hzj
            simpa [ProjectiveSpectrum.mem_basicOpen] using hzj
          rw [CechSerre.ProdX, hAeq, Finset.prod_pair hjk]
          exact (projPt e z).asHomogeneousIdeal.toIdeal.mul_mem_right _ hx
      let yI : (homIdeal e) := ⟨CechSerre.ProdX N A.1 * H, hmem_I⟩
      have hyI_hom : yI.1.IsHomogeneous (n + 2 * (m + 1)) := by
        have := (CechSerre.prodX_isHomogeneous N A.1).mul hH_hom
        rw [show A.1.card = 2 from A.2] at this
        have hdeg_y : 2 + (n + 2 * m) = n + 2 * (m + 1) := by omega
        exact hdeg_y ▸ this
      refine ⟨⟨LocalizedModule.mk yI (CechSerre.powEl N A.1 (m + 1)),
        ⟨yI, m + 1, by
          show yI ∈ (CechSerre.GrMod.ofIdeal N (homIdeal e) (homIdeal_isHomogeneous e)).gr _
          dsimp only [CechSerre.GrMod.ofIdeal, CechSerre.GrMod.poly]
          show yI.1 ∈ if 0 ≤ ((n : ℤ) + ((m + 1 : ℕ) : ℤ) * (A.1.card : ℤ)) then
            MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ _ else ⊥
          rw [show A.1.card = 2 from A.2, if_pos (by omega)]
          have hdeg_y : ((n : ℤ) + ((m + 1 : ℕ) : ℤ) * ((2 : ℕ) : ℤ)).toNat = n + 2 * (m + 1) := by
            have : (n : ℤ) + ((m + 1 : ℕ) : ℤ) * ((2 : ℕ) : ℤ) = ((n + 2 * (m + 1) : ℕ) : ℤ) := by push_cast; ring
            rw [this, Int.toNat_natCast]
          rw [hdeg_y]; exact hyI_hom, rfl⟩⟩, ?_⟩
      change LocalizedModule.map (Submonoid.powers (CechSerre.ProdX N A.1)) (homIdeal e).subtype
        (LocalizedModule.mk yI (CechSerre.powEl N A.1 (m + 1))) = _
      rw [hH_eq, LocalizedModule.map_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp [yI, CechSerre.powEl, Submonoid.smul_def, pow_succ]; ring
    obtain ⟨F, hF_hom, hF_eq⟩ := hn₀ n hn t hcompat
    refine ⟨⟨F, hF_hom⟩, TwistSec.ext ?_⟩
    obtain ⟨v, hv⟩ := hF_eq ⟨{i₀}, Finset.card_singleton i₀⟩
    obtain ⟨q₀, b₀, hq₀_hom, hq₀_eq⟩ := v.2
    have hi₀_k : (Finset.card_eq_one.mp (Finset.card_singleton i₀)).choose = i₀ := by
      have := (Finset.card_eq_one.mp (Finset.card_singleton i₀)).choose_spec
      exact (Finset.singleton_injective this).symm
    let q0_I : homIdeal e := q₀
    have ht_i₀ : CechSerre.polyLocToLaur N {i₀} n (t ⟨{i₀}, Finset.card_singleton i₀⟩) =
        AddMonoidAlgebra.single (-(a i₀ : ℤ) • CechSerre.chiA N {i₀}) (1 : ℂ) * CechSerre.toLaur N (p i₀) := by
      have hsub_t : t ⟨{i₀}, Finset.card_singleton i₀⟩ =
          ⟨LocalizedModule.mk (S := Submonoid.powers (CechSerre.ProdX N {i₀})) (p i₀) (CechSerre.powEl N {i₀} (a i₀)),
           ⟨p i₀, a i₀, by
             show p i₀ ∈ if 0 ≤ ((n : ℤ) + (a i₀ : ℤ) * (({i₀} : Finset (Fin (N + 1))).card : ℤ)) then
               MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ _ else ⊥
             rw [Finset.card_singleton, Nat.cast_one, mul_one, if_pos (by omega)]
             have hdeg : ((n : ℤ) + (a i₀ : ℤ)).toNat = n + a i₀ := by
               have : (n : ℤ) + (a i₀ : ℤ) = ((n + a i₀ : ℕ) : ℤ) := by push_cast; ring
               rw [this, Int.toNat_natCast]
             rw [hdeg]; exact hp_hom i₀, rfl⟩⟩ := by
        apply Subtype.ext; dsimp only [t]; rw [hi₀_k]
      rw [hsub_t]
      exact CechSerre.polyLocToLaur_mk N {i₀} n (p i₀) (a i₀) (by
        show p i₀ ∈ if 0 ≤ ((n : ℤ) + (a i₀ : ℤ) * (({i₀} : Finset (Fin (N + 1))).card : ℤ)) then
          MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ _ else ⊥
        rw [Finset.card_singleton, Nat.cast_one, mul_one, if_pos (by omega)]
        have hdeg : ((n : ℤ) + (a i₀ : ℤ)).toNat = n + a i₀ := by
          have : (n : ℤ) + (a i₀ : ℤ) = ((n + a i₀ : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.toNat_natCast]
        rw [hdeg]; exact hp_hom i₀)
    have hq0_gr : q0_I.1 ∈ (CechSerre.GrMod.poly N).gr ((n : ℤ) + (b₀ : ℤ) * (({i₀} : Finset (Fin (N + 1))).card : ℤ)) := by
      show q0_I.1 ∈ if 0 ≤ ((n : ℤ) + (b₀ : ℤ) * (({i₀} : Finset (Fin (N + 1))).card : ℤ)) then
        MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ _ else ⊥
      change q0_I ∈ (CechSerre.GrMod.ofIdeal N (homIdeal e) (homIdeal_isHomogeneous e)).gr
        ((n : ℤ) + (b₀ : ℤ) * (({i₀} : Finset (Fin (N + 1))).card : ℤ)) at hq₀_hom
      exact hq₀_hom
    have hmap_v : LocalizedModule.map (Submonoid.powers (CechSerre.ProdX N {i₀})) (homIdeal e).subtype v.1 =
        LocalizedModule.mk q0_I.1 (CechSerre.powEl N {i₀} b₀) := by
      rw [hq₀_eq]
      exact LocalizedModule.map_mk (Submonoid.powers (CechSerre.ProdX N {i₀})) (homIdeal e).subtype q0_I (CechSerre.powEl N {i₀} b₀)
    have hmem_v : LocalizedModule.map (Submonoid.powers (CechSerre.ProdX N {i₀})) (homIdeal e).subtype v.1 ∈
        (CechSerre.GrMod.poly N).loc {i₀} n :=
      ⟨q0_I.1, b₀, hq0_gr, hmap_v⟩
    have hq₀_laur : CechSerre.polyLocToLaur N {i₀} n
        ⟨LocalizedModule.map (Submonoid.powers (CechSerre.ProdX N {i₀})) (homIdeal e).subtype v.1, hmem_v⟩ =
        AddMonoidAlgebra.single (-(b₀ : ℤ) • CechSerre.chiA N {i₀}) (1 : ℂ) * CechSerre.toLaur N q0_I.1 := by
      have hsub_v : (⟨LocalizedModule.map (Submonoid.powers (CechSerre.ProdX N {i₀})) (homIdeal e).subtype v.1, hmem_v⟩ :
          (CechSerre.GrMod.poly N).loc {i₀} n) =
          ⟨LocalizedModule.mk q0_I.1 (CechSerre.powEl N {i₀} b₀), ⟨q0_I.1, b₀, hq0_gr, rfl⟩⟩ :=
        Subtype.ext hmap_v
      rw [hsub_v]
      exact CechSerre.polyLocToLaur_mk N {i₀} n q0_I.1 b₀ hq0_gr
    have hpoly_eq : MvPolynomial.X i₀ ^ (a i₀ + b₀) * F - MvPolynomial.X i₀ ^ b₀ * p i₀ =
        MvPolynomial.X i₀ ^ a i₀ * q0_I.1 := by
      apply CechSerre.toLaur_injective N
      have hmul := congrArg (fun z => AddMonoidAlgebra.single (((a i₀ + b₀ : ℕ) : ℤ) • CechSerre.chiA N {i₀}) (1 : ℂ) * z) hv
      simp only [mul_sub] at hmul
      have hX : CechSerre.ProdX N {i₀} = MvPolynomial.X i₀ := by simp [CechSerre.ProdX]
      rw [ht_i₀, hq₀_laur] at hmul
      have htoX : CechSerre.toLaur N (MvPolynomial.X i₀) = AddMonoidAlgebra.single (CechSerre.chiA N {i₀}) (1 : ℂ) := by
        rw [← hX, CechSerre.toLaur_prodX]
      rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, htoX,
        AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_pow, one_pow,
        AddMonoidAlgebra.single_pow, one_pow]
      rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul,
        ← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul] at hmul
      have e1 : ((a i₀ + b₀ : ℕ) : ℤ) • CechSerre.chiA N {i₀} + -(a i₀ : ℤ) • CechSerre.chiA N {i₀} =
          (b₀ : ℤ) • CechSerre.chiA N {i₀} := by funext i; simp; ring
      have e2 : ((a i₀ + b₀ : ℕ) : ℤ) • CechSerre.chiA N {i₀} + -(b₀ : ℤ) • CechSerre.chiA N {i₀} =
          (a i₀ : ℤ) • CechSerre.chiA N {i₀} := by funext i; simp; ring
      rw [e1, e2] at hmul
      simpa [Nat.cast_add, add_comm] using hmul
    have hq0_isHom : q0_I.1.IsHomogeneous (n + b₀) := by
      have hg := hq0_gr
      rw [Finset.card_singleton, Nat.cast_one, mul_one] at hg
      change q0_I.1 ∈ if 0 ≤ ((n : ℤ) + (b₀ : ℤ)) then
        MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ ((n : ℤ) + (b₀ : ℤ)).toNat else ⊥ at hg
      rw [if_pos (by omega)] at hg
      have hdeg : ((n : ℤ) + (b₀ : ℤ)).toNat = n + b₀ := by
        have : (n : ℤ) + (b₀ : ℤ) = ((n + b₀ : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]
      exact hdeg ▸ hg
    have hq₀_zero : evalChart e i₀ (n + b₀) q0_I.1 hq0_isHom = 0 :=
      (evalChart_eq_zero_iff e i₀ inferInstance (n + b₀) q0_I.1 hq0_isHom).mpr fun z _ =>
        (Ideal.mem_iInf.mp q0_I.2) z
    have hF_lhs_hom : (MvPolynomial.X i₀ ^ (a i₀ + b₀) * F).IsHomogeneous (n + a i₀ + b₀) :=
      (show (a i₀ + b₀) + n = n + a i₀ + b₀ by omega) ▸
        (show (MvPolynomial.X i₀ ^ (a i₀ + b₀) : CechSerre.PolyS N).IsHomogeneous (a i₀ + b₀) by
          simpa using (MvPolynomial.isHomogeneous_X ℂ i₀).pow (a i₀ + b₀)).mul hF_hom
    have hp_rhs_hom : (MvPolynomial.X i₀ ^ b₀ * p i₀).IsHomogeneous (n + a i₀ + b₀) :=
      (show b₀ + (n + a i₀) = n + a i₀ + b₀ by omega) ▸
        (show (MvPolynomial.X i₀ ^ b₀ : CechSerre.PolyS N).IsHomogeneous b₀ by
          simpa using (MvPolynomial.isHomogeneous_X ℂ i₀).pow b₀).mul (hp_hom i₀)
    have hF_eval : evalChart e i₀ (n + a i₀ + b₀) (MvPolynomial.X i₀ ^ (a i₀ + b₀) * F) hF_lhs_hom =
        evalChart e i₀ (n + a i₀ + b₀) (MvPolynomial.X i₀ ^ b₀ * p i₀) hp_rhs_hom := by
      have hq_mul_hom : (MvPolynomial.X i₀ ^ a i₀ * q0_I.1).IsHomogeneous (n + a i₀ + b₀) :=
        (show a i₀ + (n + b₀) = n + a i₀ + b₀ by omega) ▸
          (show (MvPolynomial.X i₀ ^ a i₀ : CechSerre.PolyS N).IsHomogeneous (a i₀) by
            simpa using (MvPolynomial.isHomogeneous_X ℂ i₀).pow (a i₀)).mul hq0_isHom
      have hsub_hom : (MvPolynomial.X i₀ ^ (a i₀ + b₀) * F - MvPolynomial.X i₀ ^ b₀ * p i₀).IsHomogeneous (n + a i₀ + b₀) :=
        hF_lhs_hom.sub hp_rhs_hom
      have hsub : evalChart e i₀ (n + a i₀ + b₀) (MvPolynomial.X i₀ ^ (a i₀ + b₀) * F - MvPolynomial.X i₀ ^ b₀ * p i₀) hsub_hom =
          evalChart e i₀ (n + a i₀ + b₀) (MvPolynomial.X i₀ ^ a i₀ * q0_I.1) hq_mul_hom := by
        unfold evalChart; congr 2; apply HomogeneousLocalization.val_injective
        exact congrArg (fun g => Localization.mk g ⟨MvPolynomial.X i₀ ^ (n + a i₀ + b₀), pow_mem (Submonoid.mem_powers _) _⟩) hpoly_eq
      have hrhs : evalChart e i₀ (n + a i₀ + b₀) (MvPolynomial.X i₀ ^ a i₀ * q0_I.1) hq_mul_hom = 0 := by
        have hsw : evalChart e i₀ (n + a i₀ + b₀) (MvPolynomial.X i₀ ^ a i₀ * q0_I.1) hq_mul_hom =
            evalChart e i₀ ((n + b₀) + a i₀) (q0_I.1 * MvPolynomial.X i₀ ^ a i₀)
              (hq0_isHom.mul (by simpa using (MvPolynomial.isHomogeneous_X ℂ i₀).pow (a i₀))) := by
          unfold evalChart; congr 2; apply HomogeneousLocalization.val_injective
          dsimp [HomogeneousLocalization.val_mk]
          exact congrArg₂ Localization.mk (mul_comm _ _) (Subtype.ext (congrArg (MvPolynomial.X i₀ ^ ·) (by omega)))
        rw [hsw, evalChart_mul_X e i₀ (n + b₀) (a i₀) q0_I.1 hq0_isHom, hq₀_zero]
      have hlhs : evalChart e i₀ (n + a i₀ + b₀) (MvPolynomial.X i₀ ^ (a i₀ + b₀) * F - MvPolynomial.X i₀ ^ b₀ * p i₀) hsub_hom =
          evalChart e i₀ (n + a i₀ + b₀) (MvPolynomial.X i₀ ^ (a i₀ + b₀) * F) hF_lhs_hom -
          evalChart e i₀ (n + a i₀ + b₀) (MvPolynomial.X i₀ ^ b₀ * p i₀) hp_rhs_hom := by
        have hneg : ((-1 : ℂ) • (MvPolynomial.X i₀ ^ b₀ * p i₀)).IsHomogeneous (n + a i₀ + b₀) := by
          rw [MvPolynomial.smul_eq_C_mul]
          simpa using (MvPolynomial.isHomogeneous_C (Fin (N + 1)) (-1 : ℂ)).mul hp_rhs_hom
        have heq_s : evalChart e i₀ (n + a i₀ + b₀) (MvPolynomial.X i₀ ^ (a i₀ + b₀) * F - MvPolynomial.X i₀ ^ b₀ * p i₀) hsub_hom =
            evalChart e i₀ (n + a i₀ + b₀) (MvPolynomial.X i₀ ^ (a i₀ + b₀) * F + (-1 : ℂ) • (MvPolynomial.X i₀ ^ b₀ * p i₀)) (hF_lhs_hom.add hneg) := by
          unfold evalChart; congr 2; apply HomogeneousLocalization.val_injective
          exact congrArg (fun g => Localization.mk g ⟨MvPolynomial.X i₀ ^ (n + a i₀ + b₀), pow_mem (Submonoid.mem_powers _) _⟩) (by simp [sub_eq_add_neg])
        rw [heq_s, evalChart_add e i₀ _ _ _ hF_lhs_hom hneg,
          evalChart_smul e i₀ _ (-1 : ℂ) _ hp_rhs_hom]
        simp [sub_eq_add_neg]
      exact sub_eq_zero.mp (hlhs.symm.trans (hsub.trans hrhs))
    have heq_chart : evalChart e i₀ n F hF_hom = evalChart e i₀ (n + a i₀) (p i₀) (hp_hom i₀) := by
      have hL : evalChart e i₀ (n + a i₀ + b₀) (MvPolynomial.X i₀ ^ (a i₀ + b₀) * F) hF_lhs_hom =
          evalChart e i₀ n F hF_hom := by
        have hsw : evalChart e i₀ (n + a i₀ + b₀) (MvPolynomial.X i₀ ^ (a i₀ + b₀) * F) hF_lhs_hom =
            evalChart e i₀ (n + (a i₀ + b₀)) (F * MvPolynomial.X i₀ ^ (a i₀ + b₀))
              (hF_hom.mul (by simpa using (MvPolynomial.isHomogeneous_X ℂ i₀).pow (a i₀ + b₀))) := by
          unfold evalChart; congr 2; apply HomogeneousLocalization.val_injective
          dsimp [HomogeneousLocalization.val_mk]
          exact congrArg₂ Localization.mk (mul_comm _ _) (Subtype.ext (congrArg (MvPolynomial.X i₀ ^ ·) (by omega)))
        rw [hsw, evalChart_mul_X e i₀ n (a i₀ + b₀) F hF_hom]
      have hR : evalChart e i₀ (n + a i₀ + b₀) (MvPolynomial.X i₀ ^ b₀ * p i₀) hp_rhs_hom =
          evalChart e i₀ (n + a i₀) (p i₀) (hp_hom i₀) := by
        have hsw : evalChart e i₀ (n + a i₀ + b₀) (MvPolynomial.X i₀ ^ b₀ * p i₀) hp_rhs_hom =
            evalChart e i₀ ((n + a i₀) + b₀) (p i₀ * MvPolynomial.X i₀ ^ b₀)
              ((hp_hom i₀).mul (by simpa using (MvPolynomial.isHomogeneous_X ℂ i₀).pow b₀)) := by
          unfold evalChart; congr 2; apply HomogeneousLocalization.val_injective
          dsimp [HomogeneousLocalization.val_mk]
          exact congrArg₂ Localization.mk (mul_comm _ _) (Subtype.ext rfl)
        rw [hsw, evalChart_mul_X e i₀ (n + a i₀) b₀ (p i₀) (hp_hom i₀)]
      exact hL.symm.trans (hF_eval.trans hR)
    change Z.germToFunctionField (chart e i₀) (evalChart e i₀ n F hF_hom) = s.val
    rw [heq_chart, hp_val i₀ inferInstance, transUnit_self e i₀ hi₀, one_pow, mul_one]
  let eLin : (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ n ⧸ vanishing) ≃ₗ[ℂ]
      TwistSec e i₀ hi₀ n ⊤ :=
    (Submodule.quotEquivOfEq vanishing (LinearMap.ker evalGlobal) hker.symm).trans
      (evalGlobal.quotKerEquivOfSurjective hsurj)
  exact eLin.finrank_eq
end
end NagataDegree
/-!
Bridges 4–5 for `wp-nagata-biran-conjecture`:
- Bridge 4 (`hasImageMultiplicity_iff_eq_curveMultiplicity`):
  for an integral curve `C` on a smooth complex surface `S` and a complex point `p`,
  `HasImageMultiplicity S.structureMap C.embedding p m ↔ m = curveMultiplicity S C p`.
- Bridge 5 (`main_of_surface_bridges`):
  translates `(Fact.out (p := OMA.R_wp_nagata_biran_conjecture_R2.H4)).1` directly into
  `OMA.S_wp_nagata_biran_conjecture.main`.
-/
namespace NagataBiranBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Order TopologicalSpace
open OAI.MaximalSeshadri.Geometry
open scoped AlgebraicGeometry BigOperators Topology
noncomputable section
variable [_hR2_1 : Fact OMA.R_wp_nagata_biran_conjecture_R2.H1] [_hR2_2 : Fact OMA.R_wp_nagata_biran_conjecture_R2.H2] [_hR2_3 : Fact OMA.R_wp_nagata_biran_conjecture_R2.H3] [_hR2_4 : Fact OMA.R_wp_nagata_biran_conjecture_R2.H4]
/-- Helper: for any maximal ideal `M = ker ρ` of a `ℂ`-algebra `A`,
the natural map `A ⧸ M ^ n → Localization.AtPrime M ⧸ maximalIdeal ^ n` is a `ℂ`-algebra equiv. -/
public def quotientPowEquivLoc (A : Type) [CommRing A] [Algebra ℂ A] (ρ : A →ₐ[ℂ] ℂ)
    (n : ℕ) :
    let M := RingHom.ker ρ
    haveI : M.IsPrime := RingHom.ker_isPrime ρ.toRingHom
    (A ⧸ M ^ n) ≃ₐ[ℂ]
      (Localization.AtPrime M ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime M)) ^ n) := by
  dsimp only
  let M : Ideal A := RingHom.ker ρ
  haveI : M.IsPrime := RingHom.ker_isPrime ρ.toRingHom
  let Q := A ⧸ M ^ n
  let π : A →ₐ[ℂ] Q := Ideal.Quotient.mkₐ ℂ (M ^ n)
  have hunit (s : M.primeCompl) : IsUnit (π s.1) := by
    have hc : ρ s.1 ≠ 0 := s.2
    have hnil : IsNilpotent (π (s.1 - algebraMap ℂ A (ρ s.1))) := by
      refine ⟨n, ?_⟩
      rw [← map_pow]
      change Ideal.Quotient.mk (M ^ n) _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (by change ρ (s.1 - algebraMap ℂ A (ρ s.1)) = 0; simp [AlgHom.commutes]) n
    have huc : IsUnit (π (algebraMap ℂ A (ρ s.1))) := by
      rw [π.commutes]
      exact (isUnit_iff_ne_zero.mpr hc).map (algebraMap ℂ Q)
    have hsum : π s.1 = π (algebraMap ℂ A (ρ s.1)) + π (s.1 - algebraMap ℂ A (ρ s.1)) := by
      rw [← map_add]; congr 1; ring
    rw [hsum]
    exact hnil.isUnit_add_left_of_commute huc (Commute.all _ _)
  let φ_loc : Localization.AtPrime M →ₐ[ℂ] Q :=
    { IsLocalization.lift (M := M.primeCompl) (S := Localization.AtPrime M) (g := π.toRingHom) hunit with
      commutes' := fun c => by
        change IsLocalization.lift hunit (algebraMap A _ (algebraMap ℂ A c)) = algebraMap ℂ Q c
        rw [IsLocalization.lift_eq, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, π.commutes] }
  have hker_le : (IsLocalRing.maximalIdeal (Localization.AtPrime M)) ^ n ≤ RingHom.ker φ_loc.toRingHom := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M (Localization.AtPrime M), ← Ideal.map_pow,
      Ideal.map_le_iff_le_comap]
    intro a ha
    change φ_loc (algebraMap A _ a) = 0
    change IsLocalization.lift hunit (algebraMap A _ a) = 0
    rw [IsLocalization.lift_eq]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr ha
  let bwd : (Localization.AtPrime M ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime M)) ^ n) →ₐ[ℂ] Q :=
    Ideal.Quotient.liftₐ _ φ_loc hker_le
  let fwd_raw : A →ₐ[ℂ] (Localization.AtPrime M ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime M)) ^ n) :=
    (Ideal.Quotient.mkₐ ℂ _).comp (IsScalarTower.toAlgHom ℂ A (Localization.AtPrime M))
  have hfwd_ker : M ^ n ≤ RingHom.ker fwd_raw.toRingHom := by
    intro a ha
    change Ideal.Quotient.mk _ (algebraMap A (Localization.AtPrime M) a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal M (Localization.AtPrime M), ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ha
  let fwd : Q →ₐ[ℂ] (Localization.AtPrime M ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime M)) ^ n) :=
    Ideal.Quotient.liftₐ _ fwd_raw hfwd_ker
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    apply IsLocalization.algHom_ext M.primeCompl
    ext a
    change fwd (bwd (Ideal.Quotient.mk _ (algebraMap A _ a))) =
      Ideal.Quotient.mk _ (algebraMap A _ a)
    change fwd (IsLocalization.lift hunit (algebraMap A _ a)) = _
    rw [IsLocalization.lift_eq]; rfl
  · apply Ideal.Quotient.algHom_ext; ext a
    change bwd (fwd (Ideal.Quotient.mk _ a)) = Ideal.Quotient.mk _ a
    change IsLocalization.lift hunit (algebraMap A _ a) = _
    rw [IsLocalization.lift_eq]; rfl
/-- Helper: principal ideal order in `Localization.AtPrime (ker ρ)` matches `f.order` under
an analytic Taylor embedding `τ : A' →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ`. -/
lemma idealOrder_eq_powerSeries_order (A' : Type) [CommRing A'] [Algebra ℂ A']
    (ρ : A' →ₐ[ℂ] ℂ) (τ : A' →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ)
    (hdet : ∀ n : ℕ, 0 < n → ∀ a : A',
      (∀ d : Fin 2 →₀ ℕ, d.degree < n → MvPowerSeries.coeff d (τ a) = 0) ↔ a ∈ (RingHom.ker ρ) ^ n)
    (c' : A') (m₀ : ℕ) (hord : (τ c').order = (m₀ : ℕ∞)) :
    let M : Ideal A' := RingHom.ker ρ
    haveI : M.IsPrime := RingHom.ker_isPrime ρ.toRingHom
    idealOrder (Ideal.span {algebraMap A' (Localization.AtPrime M) c'}) = m₀ := by
  dsimp only
  let M : Ideal A' := RingHom.ker ρ
  haveI : M.IsPrime := RingHom.ker_isPrime ρ.toRingHom
  have hiff (n : ℕ) :
      ¬ Ideal.span {algebraMap A' (Localization.AtPrime M) c'} ≤
        IsLocalRing.maximalIdeal (Localization.AtPrime M) ^ (n + 1) ↔ m₀ ≤ n := by
    rw [Ideal.span_singleton_le_iff_mem]
    have hmem_iff : algebraMap A' (Localization.AtPrime M) c' ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime M) ^ (n + 1) ↔ c' ∈ M ^ (n + 1) := by
      constructor
      · intro h
        have hq : Ideal.Quotient.mk (IsLocalRing.maximalIdeal (Localization.AtPrime M) ^ (n + 1))
            (algebraMap A' _ c') = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
        have h0 := congrArg (quotientPowEquivLoc A' ρ (n + 1)).symm hq
        rw [map_zero] at h0
        have heq : (quotientPowEquivLoc A' ρ (n + 1)).symm
            (Ideal.Quotient.mk _ (algebraMap A' _ c')) = Ideal.Quotient.mk (M ^ (n + 1)) c' := by
          apply (quotientPowEquivLoc A' ρ (n + 1)).injective
          rw [AlgEquiv.apply_symm_apply]; rfl
        rw [heq, Ideal.Quotient.eq_zero_iff_mem] at h0
        exact h0
      · intro h
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M (Localization.AtPrime M), ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ h
    rw [hmem_iff, ← hdet (n + 1) (Nat.succ_pos n) c']
    constructor
    · intro hnot
      by_contra hlt; push Not at hlt
      apply hnot; intro d hd
      exact MvPowerSeries.coeff_of_lt_order (by rw [hord]; exact_mod_cast lt_of_lt_of_le hd hlt)
    · intro hle hzero
      have hord_ge : ((n + 1 : ℕ) : ℕ∞) ≤ (τ c').order := by
        apply MvPowerSeries.nat_le_order; intro d hd
        exact hzero d hd
      rw [hord] at hord_ge
      have : n + 1 ≤ m₀ := by exact_mod_cast hord_ge
      omega
  unfold idealOrder
  have heq : {n : ℕ | ¬ Ideal.span {algebraMap A' (Localization.AtPrime M) c'} ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime M) ^ (n + 1)} = {n : ℕ | m₀ ≤ n} :=
    Set.ext hiff
  rw [heq]
  exact le_antisymm (Nat.sInf_le (show m₀ ≤ m₀ from le_rfl)) (le_csInf ⟨m₀, show m₀ ≤ m₀ from le_rfl⟩ fun _ h => h)
/-- `pointOf p` agrees with `ComplexPoint.image p`. -/
lemma pointOf_eq_image {S : Surface} (p : ComplexPoint S) :
    OMA.S_wp_nagata_biran_conjecture.pointOf p = p.image :=
  congrArg p.left (genericPoint_eq_bot_of_affine (CommRingCat.of ℂ))
/-- Every `tuplePoint p` agrees with `tupleImage S r p`. -/
lemma tuplePoint_eq_tupleImage (S : Surface) (r : ℕ) (p : Fin r → ComplexPoint S) :
    OMA.S_wp_nagata_biran_conjecture.tuplePoint (f := S.structureMap) p = tupleImage S r p :=
  congrArg ((Limits.Pi.lift p).left) (genericPoint_eq_bot_of_affine (CommRingCat.of ℂ))
/-- `idealOrder` is invariant under ring isomorphisms. -/
lemma idealOrder_map_ringEquiv {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    (e : R ≃+* S) (I : Ideal R) :
    idealOrder (I.map e.toRingHom) = idealOrder I := by
  unfold idealOrder
  congr 1; ext n
  have hm : IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map e.toRingHom :=
    (IsLocalRing.map_ringEquiv_maximalIdeal e).symm
  rw [hm]; simp only [Set.mem_setOf_eq, ← Ideal.map_pow]
  constructor
  · intro hnot hle
    exact hnot (Ideal.map_mono hle)
  · intro hnot hle
    apply hnot; intro x hx
    have hmem : e x ∈ (IsLocalRing.maximalIdeal R ^ (n + 1)).map e.toRingHom :=
      hle (Ideal.mem_map_of_mem e.toRingHom hx)
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hmem
    obtain ⟨y, hy, hye⟩ := hmem
    rwa [e.injective hye] at hy
/-- `((R ⧸ I) ⧸ m^n) ≃ₐ[ℂ] (R ⧸ (I ⊔ m^n))` for a local `ℂ`-algebra `R` and proper ideal `I`. -/
public def localQuotMaxPowEquiv {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R]
    (I : Ideal R) (hI : I ≠ ⊤) (n : ℕ) :
    letI : IsLocalRing (R ⧸ I) :=
      haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    ((R ⧸ I) ⧸ (IsLocalRing.maximalIdeal (R ⧸ I)) ^ n) ≃ₐ[ℂ]
      (R ⧸ (I ⊔ (IsLocalRing.maximalIdeal R) ^ n)) := by
  letI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  letI : IsLocalRing (R ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hmax : IsLocalRing.maximalIdeal (R ⧸ I) =
      (IsLocalRing.maximalIdeal R).map (Ideal.Quotient.mk I) :=
    (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).symm
  have hpow : (IsLocalRing.maximalIdeal (R ⧸ I)) ^ n =
      ((IsLocalRing.maximalIdeal R) ^ n).map (Ideal.Quotient.mk I) := by
    rw [hmax, Ideal.map_pow]
  let π : R →ₐ[ℂ] ((R ⧸ I) ⧸ (IsLocalRing.maximalIdeal (R ⧸ I)) ^ n) :=
    (Ideal.Quotient.mkₐ ℂ _).comp (Ideal.Quotient.mkₐ ℂ I)
  have hker_π : RingHom.ker π.toRingHom = I ⊔ (IsLocalRing.maximalIdeal R) ^ n := by
    ext x
    change Ideal.Quotient.mk _ (Ideal.Quotient.mk I x) = 0 ↔ x ∈ I ⊔ (IsLocalRing.maximalIdeal R) ^ n
    rw [Ideal.Quotient.eq_zero_iff_mem, hpow,
      Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨y, hy, hye⟩
      have hxy : x - y ∈ I := Ideal.Quotient.eq.mp hye.symm
      simpa using Ideal.add_mem _ (Ideal.mem_sup_left hxy) (Ideal.mem_sup_right hy)
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      refine ⟨b, hb, ?_⟩
      change Ideal.Quotient.mk I b = Ideal.Quotient.mk I (a + b)
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
  have hsurj : Function.Surjective π :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  exact ((Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.trans
    (Ideal.quotientEquivAlgOfEq ℂ hker_π))
/-- `((R ⧸ (span {c} ⊔ m^n))) ≃ₐ[ℂ] ((R ⧸ m^n) ⧸ span {mk c})`. -/
public def quotSupSpanEquiv {R : Type} [CommRing R] [Algebra ℂ R] (J : Ideal R) (c : R) (n : ℕ) :
    (R ⧸ (Ideal.span {c} ⊔ J)) ≃ₐ[ℂ]
      ((R ⧸ J) ⧸ Ideal.span {Ideal.Quotient.mk J c}) := by
  let _ := n
  let π : R →ₐ[ℂ] ((R ⧸ J) ⧸ Ideal.span {Ideal.Quotient.mk J c}) :=
    (Ideal.Quotient.mkₐ ℂ _).comp (Ideal.Quotient.mkₐ ℂ J)
  have hsurj : Function.Surjective π :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π.toRingHom = Ideal.span {c} ⊔ J := by
    ext x
    change Ideal.Quotient.mk _ (Ideal.Quotient.mk J x) = 0 ↔ x ∈ Ideal.span {c} ⊔ J
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hsub : x - c * r ∈ J := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_sub, map_mul, hq, sub_self]
      exact (show x = c * r + (x - c * r) by ring) ▸ Ideal.add_mem (Ideal.span {c} ⊔ J)
        (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩))
        (Ideal.mem_sup_right hsub)
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      refine ⟨Ideal.Quotient.mk J r, ?_⟩
      change Ideal.Quotient.mk J (c * r + b) = Ideal.Quotient.mk J c * Ideal.Quotient.mk J r
      rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero]
  exact ((Ideal.quotientEquivAlgOfEq ℂ hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj))
/-- Helper: given a `ℂ`-algebra equiv `e : R ≃ₐ[ℂ] S` of local rings, `R ⧸ m^n ≃ₐ[ℂ] S ⧸ m^n`. -/
public def localMaxPowEquivOfAlgEquiv {R S : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R]
    [CommRing S] [IsLocalRing S] [Algebra ℂ S] (e : R ≃ₐ[ℂ] S) (n : ℕ) :
    (R ⧸ (IsLocalRing.maximalIdeal R) ^ n) ≃ₐ[ℂ]
      (S ⧸ (IsLocalRing.maximalIdeal S) ^ n) :=
  Ideal.quotientEquivAlg ((IsLocalRing.maximalIdeal R) ^ n) ((IsLocalRing.maximalIdeal S) ^ n) e (by
    rw [Ideal.map_pow]
    exact congrArg (· ^ n) (IsLocalRing.map_ringEquiv_maximalIdeal e.toRingEquiv).symm)
/-- **Bridge 4:** Hilbert–Samuel multiplicity of an integral curve `C` on a smooth complex
surface `S` at a complex point `p` equals `curveMultiplicity S C p`. -/
theorem hasImageMultiplicity_iff_eq_curveMultiplicity
    (S : Surface) (C : IntegralCurve S) (p : ComplexPoint S) (m : ℕ) :
    OMA.S_wp_nagata_biran_conjecture.HasImageMultiplicity S.structureMap C.embedding p m ↔
      m = curveMultiplicity S C p := by
  classical
  by_cases hex : ∃ q : C.scheme, C.embedding q = p.image
  · obtain ⟨q, hq⟩ := hex
    have hcm : curveMultiplicity S C p = idealOrder (RingHom.ker (C.embedding.stalkMap q).hom) := by
      have huniq : ∀ q' : C.scheme, C.embedding q' = p.image → q' = q := fun q' hq' =>
        C.closedImmersion.isClosedEmbedding.injective (hq'.trans hq.symm)
      unfold curveMultiplicity
      rw [dif_pos ⟨q, hq⟩]
      have huniq_ex : ∀ (hex' : ∃ q' : C.scheme, C.embedding q' = p.image), hex'.choose = q :=
        fun hex' => huniq hex'.choose hex'.choose_spec
      generalize_proofs hp
      have hch : hp.choose = q := huniq_ex hp
      cases hch
      rfl
    rw [hcm]
    have hrange : OMA.S_wp_nagata_biran_conjecture.pointOf p ∈ Set.range C.embedding := by
      rw [pointOf_eq_image]; exact ⟨q, hq⟩
    simp only [OMA.S_wp_nagata_biran_conjecture.HasImageMultiplicity,
      hrange, not_true_eq_false, and_false, false_or]
    have hq_only (x : C.scheme) (hx : C.embedding x = OMA.S_wp_nagata_biran_conjecture.pointOf p) : x = q :=
      C.closedImmersion.isClosedEmbedding.injective (hx.trans ((pointOf_eq_image p).trans hq.symm))
    haveI := S.integral; haveI := S.smooth; haveI := C.integral; haveI := C.closedImmersion
    let point : Spec (CommRingCat.of ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
    obtain ⟨U₀, _, V, hV, hpV, eUV, hg⟩ :=
      SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
        (n := 2) (f := S.structureMap) p.image
    have hUtop : U₀ = ⊤ := top_unique fun y _ => by
      rw [show y = S.structureMap p.image from Subsingleton.elim _ _]; exact eUV hpV
    subst U₀
    let A := Γ(S.scheme, V)
    let gA : CommRingCat.of ℂ ⟶ A :=
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ S.structureMap.appLE ⊤ V eUV
    have hng : RingHom.IsStandardSmoothOfRelativeDimension 2 gA.hom := by
      let e₀ : ℂ ≃+* Γ(Spec (CommRingCat.of ℂ), ⊤) :=
        RingEquiv.ofBijective (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv)
      convert hg.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv e₀) using 1
      rfl
    letI : Algebra ℂ A := gA.hom.toAlgebra
    letI : Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ A := hng.toAlgebra
    haveI : Nonempty V := ⟨⟨p.image, hpV⟩⟩
    haveI : IsDomain A :=
      Function.Injective.isDomain (S.scheme.germToFunctionField V).hom
        (S.scheme.germToFunctionField_injective V)
    have hps : Set.range p.left ⊆ Set.range hV.fromSpec := by
      rintro _ ⟨z, rfl⟩
      have hz : z = point := @Subsingleton.elim (Spec (CommRingCat.of ℂ)) inferInstance z point
      rw [hz]
      change p.image ∈ Set.range hV.fromSpec
      rwa [hV.range_fromSpec]
    let l := IsOpenImmersion.lift hV.fromSpec p.left hps
    have hlj : l ≫ hV.fromSpec = p.left := IsOpenImmersion.lift_fac hV.fromSpec p.left hps
    let rA := Spec.preimage l
    have hrA : Spec.map rA = l := Spec.map_preimage l
    have hmapA : Spec.map gA = hV.fromSpec ≫ S.structureMap := by
      dsimp only [gA]
      rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
      exact IsAffineOpen.SpecMap_appLE_fromSpec S.structureMap (isAffineOpen_top _) hV eUV
    have hrg : gA ≫ rA = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hrA, hmapA, ← Category.assoc, hlj]
      exact p.w.trans (by simp : 𝟙 (Spec (CommRingCat.of ℂ)) = Spec.map (𝟙 (CommRingCat.of ℂ)))
    let ρ : A →ₐ[ℂ] ℂ := { rA.hom with commutes' := fun c => CategoryTheory.congr_fun hrg c }
    have hρ_prime : (⟨RingHom.ker ρ, RingHom.ker_isPrime ρ.toRingHom⟩ : PrimeSpectrum A) =
        hV.primeIdealOf ⟨p.image, hpV⟩ := by
      have hev : hV.fromSpec (Spec.map rA point) = p.image := by
        rw [hrA]; exact congrArg (fun φ => φ point) hlj
      have hpt : Spec.map rA point = ⟨RingHom.ker ρ, RingHom.ker_isPrime ρ.toRingHom⟩ := by
        apply PrimeSpectrum.ext; ext a; change rA.hom a ∈ (⊥ : Ideal ℂ) ↔ ρ a = 0; simp [ρ]
      rw [← hpt]
      have hev' : (⟨hV.fromSpec (Spec.map rA point), by rw [hev]; exact hpV⟩ : V) = ⟨p.image, hpV⟩ :=
        Subtype.ext hev
      have h := congrArg hV.isoSpec.hom hev'
      change hV.primeIdealOf ⟨hV.fromSpec (Spec.map rA point), _⟩ = hV.primeIdealOf ⟨p.image, hpV⟩ at h
      exact (congrArg (fun φ => φ (Spec.map rA point)) hV.isoSpec.inv_hom_id).symm.trans h
    let W : C.scheme.Opens := C.embedding ⁻¹ᵁ V
    have hW : IsAffineOpen W := hV.preimage C.embedding
    have hqW : q ∈ W := by change C.embedding q ∈ V; rwa [hq]
    haveI : Nonempty W := ⟨⟨q, hqW⟩⟩
    haveI : IsDomain Γ(C.scheme, W) :=
      Function.Injective.isDomain (C.scheme.germToFunctionField W).hom
        (C.scheme.germToFunctionField_injective W)
    let φC : A →+* Γ(C.scheme, W) := (C.embedding.app V).hom
    have hφC_surj : Function.Surjective φC := C.embedding.app_surjective V hV
    let I : Ideal A := C.embedding.ker.ideal ⟨V, hV⟩
    have hI_eq : I = RingHom.ker φC := by
      change C.embedding.ker.ideal ⟨V, hV⟩ = RingHom.ker (C.embedding.app V).hom
      rw [Scheme.Hom.ker_apply]
    haveI hI_prime : I.IsPrime := by rw [hI_eq]; exact RingHom.ker_isPrime φC
    have hI_le : I ≤ RingHom.ker ρ := by
      have hcomap := IsAffineOpen.comap_primeIdealOf_appLE V hV W hW le_rfl hqW
      have hcomap' : (hW.primeIdealOf ⟨q, hqW⟩).asIdeal.comap φC = RingHom.ker ρ := by
        have hcm_id := congrArg PrimeSpectrum.asIdeal hcomap
        have hp_eq : (hV.primeIdealOf ⟨C.embedding q, hqW⟩).asIdeal = RingHom.ker ρ := by
          have := congrArg PrimeSpectrum.asIdeal hρ_prime.symm
          exact (congrArg (fun x => (hV.primeIdealOf x).asIdeal) (Subtype.ext hq)).trans this
        have hcm_id' : (hW.primeIdealOf ⟨q, hqW⟩).asIdeal.comap φC =
            (hV.primeIdealOf ⟨C.embedding q, hqW⟩).asIdeal := by
          have heq_f : φC = (C.embedding.appLE V W le_rfl).hom := by
            dsimp only [φC, Scheme.Hom.appLE]
            have hid : (homOfLE (le_rfl : W ≤ C.embedding ⁻¹ᵁ V)) = 𝟙 W := rfl
            rw [hid, op_id, C.scheme.presheaf.map_id, Category.comp_id]
          rw [heq_f]; exact hcm_id
        exact hcm_id'.trans hp_eq
      rw [hI_eq, ← hcomap']
      intro a ha
      change φC a ∈ (hW.primeIdealOf ⟨q, hqW⟩).asIdeal
      rw [ha]; exact Ideal.zero_mem _
    have hI_ne_max : I ≠ RingHom.ker ρ := by
      intro heq
      have hbij_ρ : Function.Bijective (Ideal.Quotient.liftₐ (RingHom.ker ρ) ρ (fun _ h => h)) := by
        constructor
        · intro x y hxy
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          exact Ideal.Quotient.eq.mpr (show ρ (a - b) = 0 by rw [map_sub]; exact sub_eq_zero.mpr hxy)
        · intro c; exact ⟨Ideal.Quotient.mk _ (algebraMap ℂ A c), by simp [AlgHom.commutes]⟩
      let eW : Γ(C.scheme, W) ≃+* ℂ :=
        (RingHom.quotientKerEquivOfSurjective hφC_surj).symm.trans
          ((Ideal.quotEquivOfEq (hI_eq.symm.trans heq)).trans
            (AlgEquiv.ofBijective _ hbij_ρ).toRingEquiv)
      have hsub_spec : Subsingleton (Spec Γ(C.scheme, W)) :=
        (PrimeSpectrum.comapEquiv eW).toEquiv.subsingleton
      have hsub_W : Subsingleton W :=
        letI : Subsingleton (Spec Γ(C.scheme, W)) := hsub_spec
        ((TopCat.isIso_iff_isHomeomorph _).mp
          (inferInstance : IsIso hW.isoSpec.hom.base)).bijective.injective.subsingleton
      have hq_open : IsOpen ({q} : Set C.scheme) := by
        have : ({q} : Set C.scheme) = (W : Set C.scheme) := by
          ext x; constructor
          · rintro rfl; exact hqW
          · intro hx; exact congrArg Subtype.val (@Subsingleton.elim W hsub_W ⟨x, hx⟩ ⟨q, hqW⟩)
        rw [this]; exact W.isOpen
      haveI : IsClosedImmersion p.left := isClosedImmersion_of_comp_eq_id S.structureMap p.left p.w
      have hp_cl : IsClosed ({p.image} : Set S.scheme) := by
        have hrange_p : Set.range p.left = {p.image} := by
          ext y; constructor
          · rintro ⟨z, rfl⟩
            have hz : z = point := @Subsingleton.elim (Spec (CommRingCat.of ℂ)) inferInstance z point
            rw [hz]; rfl
          · rintro rfl; exact ⟨point, rfl⟩
        rw [← hrange_p]
        exact (inferInstance : IsClosedImmersion p.left).isClosedEmbedding.isClosed_range
      have hq_cl : IsClosed ({q} : Set C.scheme) := by
        have : ({q} : Set C.scheme) = C.embedding ⁻¹' {p.image} := by
          ext x; constructor
          · rintro rfl; exact hq
          · intro hx; exact C.closedImmersion.isClosedEmbedding.injective (hx.trans hq.symm)
        rw [this]; exact hp_cl.preimage C.embedding.continuous
      have huniv : ({q} : Set C.scheme) = Set.univ :=
        IsClopen.eq_univ ⟨hq_cl, hq_open⟩ ⟨q, rfl⟩
      haveI : Subsingleton C.scheme := ⟨fun x y => by
        have hx : x = q := Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ x)
        have hy : y = q := Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ y)
        exact hx.trans hy.symm⟩
      have hle0 : topologicalKrullDim C.scheme ≤ 0 := by
        have hsub : Subsingleton (IrreducibleCloseds C.scheme) := ⟨fun a b => by
          apply IrreducibleCloseds.ext; ext x
          obtain ⟨ya, hya⟩ := a.isIrreducible.nonempty
          obtain ⟨yb, hyb⟩ := b.isIrreducible.nonempty
          exact ⟨fun _ => by rw [Subsingleton.elim x yb]; exact hyb,
                 fun _ => by rw [Subsingleton.elim x ya]; exact hya⟩⟩
        exact Order.krullDim_nonpos_of_subsingleton
      rw [C.dimension] at hle0
      exact absurd hle0 (by decide)
    have hI_ne_bot : I ≠ ⊥ := by
      intro hbot
      have hφC_inj : Function.Injective φC := by
        rw [RingHom.injective_iff_ker_eq_bot, ← hI_eq, hbot]
      let eAC : A ≃+* Γ(C.scheme, W) := RingEquiv.ofBijective φC ⟨hφC_inj, hφC_surj⟩
      have hdimA : ringKrullDim A = 2 := NagataSurface.ringKrullDim_eq_of_isStandardSmooth 2
      have hdimW : topologicalKrullDim W = 2 := by
        have h1 : topologicalKrullDim W = topologicalKrullDim (PrimeSpectrum Γ(C.scheme, W)) :=
          ((TopCat.isIso_iff_isHomeomorph _).mp (inferInstance : IsIso hW.isoSpec.hom.base)).topologicalKrullDim_eq
        have h2 : topologicalKrullDim (PrimeSpectrum Γ(C.scheme, W)) =
            topologicalKrullDim (PrimeSpectrum A) :=
          (Homeomorph.mk (PrimeSpectrum.comapEquiv eAC.symm).toEquiv
            (by simpa [PrimeSpectrum.comapEquiv] using PrimeSpectrum.continuous_comap eAC.toRingHom)
            (by simpa [PrimeSpectrum.comapEquiv] using PrimeSpectrum.continuous_comap eAC.symm.toRingHom)
          ).isHomeomorph.topologicalKrullDim_eq
        rw [h1, h2, PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, hdimA]
      have hle1 : topologicalKrullDim W ≤ topologicalKrullDim C.scheme :=
        W.isOpenEmbedding'.topologicalKrullDim_le
      rw [hdimW, C.dimension] at hle1
      exact absurd hle1 (by decide)
    obtain ⟨c, hcI, s, hs, hprin⟩ :=
      (Fact.out (p := OMA.R_wp_nagata_biran_conjecture_R2.H3)) ρ I hI_le hI_ne_max
    have hs_ne : s ≠ 0 := fun h0 => hs (by rw [h0, map_zero])
    have hle_nzd : Submonoid.powers s ≤ nonZeroDivisors A := by
      intro x hx; obtain ⟨k, rfl⟩ := hx; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hs_ne)
    let A' := Localization.Away s
    haveI : IsDomain A' := IsLocalization.isDomain_localization hle_nzd
    haveI : Algebra.IsStandardSmoothOfRelativeDimension 0 A A' :=
      Algebra.IsStandardSmoothOfRelativeDimension.localization_away s
    haveI : Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ A' := by
      simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans 2 0 ℂ A A'
    haveI : Algebra.IsStandardSmooth ℂ A' :=
      Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 2 (R := ℂ) (S := A')
    haveI : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing ℂ A'
    let ρ' : A' →ₐ[ℂ] ℂ :=
      { IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr hs) with
        commutes' := fun t => by
          change IsLocalization.Away.lift s _ (algebraMap A A' (algebraMap ℂ A t)) = t
          rw [IsLocalization.Away.lift_eq]; exact ρ.commutes t }
    let c' : A' := algebraMap A A' c
    have hc'_ne : c' ≠ 0 := by
      intro h0
      have hbot' : I ≠ ⊥ := hI_ne_bot
      rw [Submodule.ne_bot_iff] at hbot'
      obtain ⟨a, haI, ha0⟩ := hbot'
      have ha' : algebraMap A A' a ∈ Ideal.span {c'} := by
        rw [← hprin]; exact Ideal.mem_map_of_mem _ haI
      rw [h0, Ideal.span_singleton_zero, Ideal.mem_bot] at ha'
      exact ha0 (IsLocalization.injective A' hle_nzd (by rwa [map_zero]))
    obtain ⟨τ, hτ_inj, hτ_const, hτ_jets, hτ_surj⟩ :=
      (Fact.out (p := OMA.R_wp_nagata_biran_conjecture_R2.H2)).2.2 ρ'
    have hτc_ne : τ c' ≠ 0 := fun h0 => hc'_ne (hτ_inj (by rwa [map_zero]))
    have hord_ne : (τ c').order ≠ ⊤ := by rwa [ne_eq, MvPowerSeries.order_eq_top_iff]
    let m₀ : ℕ := (τ c').order.toNat
    have hord : (τ c').order = (m₀ : ℕ∞) := (ENat.natCast_toNat hord_ne).symm
    have hρ'c : ρ' c' = 0 := by
      change IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr hs) (algebraMap A A' c) = 0
      rw [IsLocalization.Away.lift_eq]
      exact hI_le hcI
    have hm₀_pos : 0 < m₀ := by
      by_contra h0; push Not at h0
      have hm0 : m₀ = 0 := Nat.eq_zero_of_le_zero h0
      rw [hm0] at hord
      have hconst := hτ_const c'
      rw [hρ'c] at hconst
      have h1 : (1 : ℕ∞) ≤ (τ c').order := by
        simpa using MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero 1 hconst
      rw [hord] at h1
      exact absurd h1 (by decide)
    letI : Algebra ℂ (S.scheme.presheaf.stalk (C.embedding q)) :=
      (OMA.S_wp_nagata_biran_conjecture.stalkConstants S.structureMap (C.embedding q)).toAlgebra
    letI : Algebra ℂ (C.scheme.presheaf.stalk q) :=
      (OMA.S_wp_nagata_biran_conjecture.stalkConstants (C.embedding ≫ S.structureMap) q).toAlgebra
    letI : Algebra A (S.scheme.presheaf.stalk (C.embedding q)) :=
      TopCat.Presheaf.algebra_section_stalk S.scheme.presheaf ⟨C.embedding q, hqW⟩
    let M : Ideal A := RingHom.ker ρ
    let M' : Ideal A' := RingHom.ker ρ'
    haveI : M.IsPrime := RingHom.ker_isPrime ρ.toRingHom
    haveI : M'.IsPrime := RingHom.ker_isPrime ρ'.toRingHom
    haveI : IsLocalization.AtPrime (S.scheme.presheaf.stalk (C.embedding q)) M := by
      have hp_eq : hV.primeIdealOf ⟨C.embedding q, hqW⟩ = ⟨M, inferInstance⟩ :=
        (congrArg hV.primeIdealOf (Subtype.ext hq)).trans hρ_prime.symm
      have := hV.isLocalization_stalk ⟨C.embedding q, hqW⟩
      rwa [hp_eq] at this
    have hM_comap : M'.comap (algebraMap A A') = M := by
      ext a; change ρ' (algebraMap A A' a) = 0 ↔ ρ a = 0
      change IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr hs) (algebraMap A A' a) = 0 ↔ ρ a = 0
      rw [IsLocalization.Away.lift_eq]; rfl
    have hst_to_A : IsLocalization.AtPrime (Localization.AtPrime M') M := by
      refine IsLocalization.isLocalization_of_algEquiv (R := A) M.primeCompl
        (S := Localization.AtPrime M) (P := Localization.AtPrime M') ?_
      have hsM : s ∈ M.primeCompl := hs
      have hunit_loc (x : Submonoid.powers s) : IsUnit (algebraMap A (Localization.AtPrime M) x.1) := by
        obtain ⟨k, hk⟩ := x.2
        change s ^ k = x.1 at hk
        rw [← hk, map_pow]
        exact (IsLocalization.map_units (Localization.AtPrime M) ⟨s, hsM⟩).pow k
      let f1 : A' →ₐ[A] Localization.AtPrime M :=
        { IsLocalization.lift hunit_loc with
          commutes' := fun a => IsLocalization.lift_eq hunit_loc a }
      have hunit_M' (x : M'.primeCompl) : IsUnit (f1 x.1) := by
        obtain ⟨⟨a, t⟩, hx_eq⟩ := IsLocalization.surj (Submonoid.powers s) x.1
        dsimp only at hx_eq
        have hmul_eq : f1 (x.1 * algebraMap A A' t.1) = f1 (algebraMap A A' a) := by
          rw [hx_eq]
        have hx_M : a ∈ M.primeCompl := by
          intro haM
          apply x.2
          change ρ' x.1 = 0
          have h1 : ρ' (x.1 * algebraMap A A' t.1) = ρ' (algebraMap A A' a) := congrArg ρ' hx_eq
          rw [map_mul] at h1
          have ht0 : ρ' (algebraMap A A' t.1) ≠ 0 := by
            obtain ⟨k, hk⟩ := t.2
            change s ^ k = t.1 at hk
            rw [← hk, map_pow, map_pow]
            exact pow_ne_zero k (by
              have hl : ρ' (algebraMap A A' s) = ρ s := by
                change IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr hs) (algebraMap A A' s) = ρ s
                exact IsLocalization.Away.lift_eq s (isUnit_iff_ne_zero.mpr hs) s
              rw [hl]; exact hs)
          have ha0 : ρ' (algebraMap A A' a) = 0 := by
            change IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr hs) (algebraMap A A' a) = 0
            rw [IsLocalization.Away.lift_eq]; exact haM
          rw [ha0] at h1; exact (mul_eq_zero.mp h1).resolve_right ht0
        have hua : IsUnit (f1 (algebraMap A A' a)) := by
          rw [f1.commutes]; exact IsLocalization.map_units _ ⟨a, hx_M⟩
        rw [← hmul_eq, map_mul] at hua
        exact isUnit_of_mul_isUnit_left hua
      let fwd : Localization.AtPrime M' →ₐ[A] Localization.AtPrime M :=
        { IsLocalization.lift hunit_M' with
          commutes' := fun a => by
            change IsLocalization.lift hunit_M' (algebraMap A' _ (algebraMap A A' a)) = _
            rw [IsLocalization.lift_eq]
            exact f1.commutes a }
      have hunit_M (x : M.primeCompl) : IsUnit (algebraMap A (Localization.AtPrime M') x.1) := by
        have hx' : algebraMap A A' x.1 ∈ M'.primeCompl := by
          intro hmem; apply x.2
          exact (Ideal.ext_iff.mp hM_comap x.1).mp hmem
        exact IsLocalization.map_units (Localization.AtPrime M') ⟨algebraMap A A' x.1, hx'⟩
      let bwd : Localization.AtPrime M →ₐ[A] Localization.AtPrime M' :=
        { IsLocalization.lift hunit_M with
          commutes' := fun a => IsLocalization.lift_eq hunit_M a }
      exact AlgEquiv.ofAlgHom bwd fwd
        (by
          apply IsLocalization.algHom_ext M'.primeCompl
          exact IsLocalization.algHom_ext (Submonoid.powers s) (AlgHom.ext fun a => by
            have h1 : fwd (algebraMap A' _ (algebraMap A A' a)) = algebraMap A _ a := by
              change IsLocalization.lift hunit_M' (algebraMap A' _ (algebraMap A A' a)) = _
              rw [IsLocalization.lift_eq]; exact f1.commutes a
            have h2 : bwd (algebraMap A _ a) = algebraMap A _ a := bwd.commutes a
            change bwd (fwd (algebraMap A' _ (algebraMap A A' a))) =
              algebraMap A (Localization.AtPrime M') a
            rw [h1, h2]))
        (by
          apply IsLocalization.algHom_ext M.primeCompl
          exact AlgHom.ext fun a => by
            change fwd (bwd (algebraMap A _ a)) = algebraMap A (Localization.AtPrime M) a
            rw [bwd.commutes, fwd.commutes])
    let eSt : S.scheme.presheaf.stalk (C.embedding q) ≃ₐ[ℂ] Localization.AtPrime M' :=
      let eA : S.scheme.presheaf.stalk (C.embedding q) ≃ₐ[A] Localization.AtPrime M' :=
        IsLocalization.algEquiv M.primeCompl (S.scheme.presheaf.stalk (C.embedding q)) (Localization.AtPrime M')
      { eA.toRingEquiv with
        commutes' := fun t => by
          have h1 : algebraMap ℂ (S.scheme.presheaf.stalk (C.embedding q)) t =
              algebraMap A (S.scheme.presheaf.stalk (C.embedding q)) (algebraMap ℂ A t) := by
            change S.scheme.presheaf.germ ⊤ (C.embedding q) trivial
                (S.structureMap.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv t)) =
              S.scheme.presheaf.germ V (C.embedding q) hqW
                (S.scheme.presheaf.map V.leTop.op
                  (S.structureMap.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv t)))
            exact (TopCat.Presheaf.germ_res_apply S.scheme.presheaf V.leTop (C.embedding q) hqW _).symm
          rw [h1]
          exact eA.commutes (algebraMap ℂ A t) }
    have hker_map : (RingHom.ker (C.embedding.stalkMap q).hom).map eSt.toRingHom =
        Ideal.span {algebraMap A' (Localization.AtPrime M') c'} := by
      have hk := OAI.MaximalSeshadri.Geometry.closedImmersion_stalk_kernel C.embedding ⟨V, hV⟩ q hqW
      rw [hk, Ideal.map_map]
      have hcomp : eSt.toRingHom.comp (S.scheme.presheaf.germ V (C.embedding q) hqW).hom =
          (algebraMap A' (Localization.AtPrime M')).comp (algebraMap A A') := by
        ext a; exact eSt.toRingEquiv.toRingHom_eq_coe ▸
          (IsLocalization.algEquiv M.primeCompl (S.scheme.presheaf.stalk (C.embedding q)) (Localization.AtPrime M')).commutes a
      rw [hcomp, ← Ideal.map_map, hprin, Ideal.map_span, Set.image_singleton]
    have hord_eq : idealOrder (RingHom.ker (C.embedding.stalkMap q).hom) = m₀ := by
      rw [← idealOrder_map_ringEquiv eSt.toRingEquiv, hker_map]
      exact idealOrder_eq_powerSeries_order A' ρ' τ hτ_jets c' m₀ hord
    let truncMap (n : ℕ) : A' →ₐ[ℂ] Colength2D.Trunc2 n :=
      ((MvPowerSeries.truncTotalAlgHom (Fin 2) ℂ n).restrictScalars ℂ).comp τ
    have hker_trunc (n : ℕ) (hn : 0 < n) : RingHom.ker (truncMap n).toRingHom = M' ^ n := by
      ext a
      change Ideal.Quotient.mk (Colength2D.Vars2 ^ n) (MvPowerSeries.truncTotal n (τ a)) = 0 ↔ a ∈ M' ^ n
      rw [Ideal.Quotient.eq_zero_iff_mem, Colength2D.mem_vars2_pow_iff, ← hτ_jets n hn a]
      constructor
      · intro hz d hd
        have := hz d (by rwa [← Colength2D.deg2])
        rwa [MvPowerSeries.coeff_truncTotal _ hd] at this
      · intro hz d hd
        have hd' : d.degree < n := by rwa [← Colength2D.deg2] at hd
        rw [MvPowerSeries.coeff_truncTotal _ hd']
        exact hz d hd'
    have hsurj_trunc (n : ℕ) : Function.Surjective (truncMap n) := by
      intro z
      obtain ⟨poly, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨a, ha⟩ := hτ_surj n poly
      refine ⟨a, ?_⟩
      change Ideal.Quotient.mk (Colength2D.Vars2 ^ n) (MvPowerSeries.truncTotal n (τ a)) =
        Ideal.Quotient.mk (Colength2D.Vars2 ^ n) poly
      rw [Ideal.Quotient.eq, Colength2D.mem_vars2_pow_iff]
      intro d hd
      have hd' : d.degree < n := by rwa [← Colength2D.deg2] at hd
      rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncTotal _ hd', ha d hd', sub_self]
    have hmul_m₀ : OMA.S_wp_nagata_biran_conjecture.HasLocalMultiplicity
        (C.embedding ≫ S.structureMap) q m₀ := by
      refine ⟨hm₀_pos, ?_⟩
      have hev : ∀ᶠ n : ℕ in atTop,
          (Module.finrank ℂ (C.scheme.presheaf.stalk q ⧸
            (IsLocalRing.maximalIdeal (C.scheme.presheaf.stalk q)) ^ n) : ℝ) / (n : ℝ) =
          ((m₀ * n - m₀ * (m₀ - 1) / 2 : ℕ) : ℝ) / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop (max m₀ 1)] with n hn
        have hmn : m₀ ≤ n := le_trans (le_max_left _ _) hn
        have hn1 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)
        have hker_ne_top : RingHom.ker (C.embedding.stalkMap q).hom ≠ ⊤ := RingHom.ker_ne_top _
        letI : Algebra ℂ (S.scheme.presheaf.stalk (C.embedding q) ⧸
            RingHom.ker (C.embedding.stalkMap q).hom) :=
          Ideal.Quotient.algebra ℂ
        have hcl_eq : (C.scheme.presheaf.stalk q) ≃ₐ[ℂ]
            (S.scheme.presheaf.stalk (C.embedding q) ⧸
              RingHom.ker (C.embedding.stalkMap q).hom) := by
          have hk := OAI.MaximalSeshadri.Geometry.closedImmersion_stalk_kernel C.embedding ⟨V, hV⟩ q hqW
          exact (OAI.MaximalSeshadri.Geometry.closedStalkQuotientEquiv
            S.structureMap C.embedding ⟨V, hV⟩ q hqW).symm.trans
            (Ideal.quotientEquivAlgOfEq ℂ hk.symm)
        have hloc1 : IsLocalRing (S.scheme.presheaf.stalk (C.embedding q) ⧸
            RingHom.ker (C.embedding.stalkMap q).hom) :=
          RingEquiv.isLocalRing hcl_eq.toRingEquiv
        letI : IsLocalRing (S.scheme.presheaf.stalk (C.embedding q) ⧸
            RingHom.ker (C.embedding.stalkMap q).hom) := hloc1
        have hsp_ne : Ideal.span {algebraMap A' (Localization.AtPrime M') c'} ≠ ⊤ := by
          rw [← hker_map]
          intro htop; apply hker_ne_top
          rw [eq_top_iff]; intro a _
          have h1 : eSt a ∈ (RingHom.ker (C.embedding.stalkMap q).hom).map eSt.toRingHom := by
            rw [htop]; trivial
          obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective _ eSt.surjective).mp h1
          rwa [eSt.injective hba] at hb
        let e1 := localMaxPowEquivOfAlgEquiv hcl_eq n
        let e2 := localQuotMaxPowEquiv (RingHom.ker (C.embedding.stalkMap q).hom) hker_ne_top n
        let e3 : (S.scheme.presheaf.stalk (C.embedding q) ⧸
            (RingHom.ker (C.embedding.stalkMap q).hom ⊔
              (IsLocalRing.maximalIdeal (S.scheme.presheaf.stalk (C.embedding q))) ^ n)) ≃ₐ[ℂ]
            (Localization.AtPrime M' ⧸
              (Ideal.span {algebraMap A' (Localization.AtPrime M') c'} ⊔
                (IsLocalRing.maximalIdeal (Localization.AtPrime M')) ^ n)) :=
          Ideal.quotientEquivAlg _ _ eSt (by
            rw [Ideal.map_sup, Ideal.map_pow]
            exact congrArg₂ (· ⊔ ·) hker_map.symm
              (congrArg (· ^ n) (IsLocalRing.map_ringEquiv_maximalIdeal eSt.toRingEquiv).symm))
        let e4 := quotSupSpanEquiv ((IsLocalRing.maximalIdeal (Localization.AtPrime M')) ^ n)
          (algebraMap A' (Localization.AtPrime M') c') n
        let eqLoc := quotientPowEquivLoc A' ρ' n
        let R5 : Type := Localization.AtPrime M' ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime M')) ^ n
        letI : CommRing R5 := Ideal.Quotient.commRing ((IsLocalRing.maximalIdeal (Localization.AtPrime M')) ^ n)
        let I5 : Ideal R5 :=
          Ideal.span {Ideal.Quotient.mk ((IsLocalRing.maximalIdeal (Localization.AtPrime M')) ^ n)
            (algebraMap A' (Localization.AtPrime M') c')}
        let I6 : Ideal (A' ⧸ M' ^ n) := Ideal.span {Ideal.Quotient.mk (M' ^ n) c'}
        have hmap_e5 : Ideal.map eqLoc.symm.toRingHom I5 = I6 := by
          dsimp only [I5, I6]
          rw [Ideal.map_span, Set.image_singleton]
          refine congrArg (fun x => Ideal.span {x}) ?_
          apply eqLoc.injective
          change eqLoc (eqLoc.symm _) = eqLoc _
          rw [eqLoc.apply_symm_apply]; rfl
        let e5 : (R5 ⧸ I5) ≃ₐ[ℂ] ((A' ⧸ M' ^ n) ⧸ I6) :=
          Ideal.quotientEquivAlg I5 I6 eqLoc.symm hmap_e5.symm
        let eTrunc : (A' ⧸ M' ^ n) ≃ₐ[ℂ] Colength2D.Trunc2 n :=
          (Ideal.quotientEquivAlgOfEq ℂ (hker_trunc n hn1).symm).trans
            (Ideal.quotientKerAlgEquivOfSurjective (hsurj_trunc n))
        let I7 : Ideal (Colength2D.Trunc2 n) :=
          Ideal.span {Ideal.Quotient.mk (Colength2D.Vars2 ^ n) (MvPowerSeries.truncTotal n (τ c'))}
        have hmap_e6 : Ideal.map eTrunc.toRingHom I6 = I7 := by
          dsimp only [I6, I7]; rw [Ideal.map_span, Set.image_singleton]; rfl
        let e6 : ((A' ⧸ M' ^ n) ⧸ I6) ≃ₐ[ℂ] (Colength2D.Trunc2 n ⧸ I7) :=
          Ideal.quotientEquivAlg I6 I7 eTrunc hmap_e6.symm
        rw [e1.toLinearEquiv.finrank_eq, e2.toLinearEquiv.finrank_eq,
          e3.toLinearEquiv.finrank_eq, e4.toLinearEquiv.finrank_eq,
          e5.toLinearEquiv.finrank_eq, e6.toLinearEquiv.finrank_eq,
          Colength2D.finrank_trunc2_quot_principal (τ c') m₀ n hord hmn]
      rw [tendsto_congr' hev]
      exact Colength2D.tendsto_multiplicity_of_trunc2_quot m₀
    rw [hord_eq]
    constructor
    · rintro ⟨x, hx, hm_loc⟩
      have hxeq : x = q := hq_only x hx
      subst hxeq
      have huniq : (m : ℝ) = (m₀ : ℝ) := tendsto_nhds_unique hm_loc.2 hmul_m₀.2
      exact_mod_cast huniq
    · rintro rfl
      exact ⟨q, hq.trans (pointOf_eq_image p).symm, hmul_m₀⟩
  · have hcm : curveMultiplicity S C p = 0 := by
      unfold curveMultiplicity; rw [dif_neg hex]
    rw [hcm]
    simp only [OMA.S_wp_nagata_biran_conjecture.HasImageMultiplicity]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨x, hx, _⟩)
      · rfl
      · exact absurd ⟨x, hx.trans (pointOf_eq_image p)⟩ hex
    · rintro rfl
      left
      exact ⟨rfl, fun ⟨x, hx⟩ => hex ⟨x, hx.trans (pointOf_eq_image p)⟩⟩
/-- Lift a closed proper subset of `Configuration S r` to a closed proper subset of
`(surfacePower S r).left`. -/
lemma exists_closed_ne_univ_of_config (S : Surface) (r : ℕ)
    (Z : Set (Configuration S r)) (hZc : IsClosed Z) (hZne : Z ≠ Set.univ) :
    ∃ F : Set (surfacePower S r).left,
      IsClosed F ∧ F ≠ Set.univ ∧
      ∀ p : Configuration S r, tupleImage S r p.val ∉ F → p ∉ Z := by
  letI := tupleZariskiTopology S r
  have hZc' : @IsClosed (Configuration S r) (TopologicalSpace.induced Subtype.val (tupleZariskiTopology S r)) Z := hZc
  rw [isClosed_induced_iff] at hZc'
  obtain ⟨W, hWc, hWpre⟩ := hZc'
  change @IsClosed (Fin r → ComplexPoint S) (TopologicalSpace.induced (tupleImage S r) _) W at hWc
  rw [isClosed_induced_iff] at hWc
  obtain ⟨F, hFc, hFpre⟩ := hWc
  refine ⟨F, hFc, ?_, ?_⟩
  · intro hFuniv
    apply hZne
    ext p
    simp only [Set.mem_univ, iff_true]
    change p ∈ Z
    rw [← hWpre, Set.mem_preimage, ← hFpre, Set.mem_preimage, hFuniv]
    trivial
  · intro p hpF hpZ
    apply hpF
    change tupleImage S r p.val ∈ F
    have h1 : p ∈ (fun x : Configuration S r => x.1) ⁻¹' W := by rwa [hWpre]
    have h2 : p.val ∈ tupleImage S r ⁻¹' F := by rwa [hFpre]
    exact h2
/-- **Bridge 5:** Assemble Bridges 1–4 with `maximalSeshadriConstants` to prove
`OMA.S_wp_nagata_biran_conjecture.main`. -/
theorem main_of_surface_bridges
    (hB1 : ∀ (X : Scheme) [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of ℂ)),
      Smooth f → topologicalKrullDim X = 2 → SmoothOfRelativeDimension 2 f)
    (hB2 : ∀ (S : Surface),
      ∃ L : LineBundle S.scheme, L.IsAmple ∧
        (∀ d : ℕ, OMA.S_wp_nagata_biran_conjecture.HasProjectiveDegree S.embedding 2 d →
          (d : ℤ) = selfIntersection S L) ∧
        (∀ (C : IntegralCurve S),
          0 < curveDegree S L C ∧
          ∀ dC : ℕ,
            OMA.S_wp_nagata_biran_conjecture.HasProjectiveDegree (C.embedding ≫ S.embedding) 1 dC ↔
              (dC : ℤ) = curveDegree S L C)) :
    ∀ (X : Scheme) [IsIntegral X] (f : X ⟶ OMA.S_wp_nagata_biran_conjecture.FieldSpec ℂ) (N : ℕ)
      (e : X ⟶ OMA.S_wp_nagata_biran_conjecture.ProjectiveSpace N),
      Smooth f → topologicalKrullDim X = 2 → IsClosedImmersion e →
      e ≫ OMA.S_wp_nagata_biran_conjecture.projectiveBase ℂ N = f →
      ∀ d : ℕ, OMA.S_wp_nagata_biran_conjecture.HasProjectiveDegree e 2 d →
      ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r ≥ r₀,
        ∃ bad : ℕ → Set (OMA.S_wp_nagata_biran_conjecture.tupleScheme f r).left,
          (∀ n, IsClosed (bad n) ∧ bad n ≠ Set.univ) ∧
          ∀ p : Fin r → OMA.S_wp_nagata_biran_conjecture.SurfacePoints f,
            Function.Injective (fun j => OMA.S_wp_nagata_biran_conjecture.pointOf (p j)) →
            OMA.S_wp_nagata_biran_conjecture.tuplePoint p ∉ ⋃ n, bad n →
            sInf (OMA.S_wp_nagata_biran_conjecture.seshadriRatios e p) = Real.sqrt ((d : ℝ) / r) := by
  intro X hX f N e hsm hdim hcl hover d hd
  haveI := hX
  haveI := hcl
  have hsm2 : SmoothOfRelativeDimension 2 f := hB1 X f hsm hdim
  let S : Surface :=
    { scheme := X
      structureMap := f
      integral := hX
      smooth := hsm2
      embeddingDimension := N
      embedding := e
      closedImmersion := hcl
      overComplex := hover }
  obtain ⟨L, hL, hdegS, hdegC⟩ := hB2 S
  have hd_eq : (d : ℤ) = selfIntersection S L := hdegS d hd
  obtain ⟨r₀, hr₀, hmax⟩ := (Fact.out (p := OMA.R_wp_nagata_biran_conjecture_R2.H4)).1 S L hL
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨Z, hZ, _, hval⟩ := hmax r hr
  choose F hFc hFne hFsub using fun n => exists_closed_ne_univ_of_config S r (Z n) (hZ n).1 (hZ n).2
  refine ⟨F, fun n => ⟨hFc n, hFne n⟩, fun p hpinj hpnot => ?_⟩
  let p' : Fin r → ComplexPoint S := p
  have hpinj' : Function.Injective (fun j => (p' j).image) := by
    intro i j hij
    apply hpinj
    exact (pointOf_eq_image (p' i)).trans (hij.trans (pointOf_eq_image (p' j)).symm)
  let cfg : Configuration S r := ⟨p', hpinj'⟩
  have hnotZ : ∀ n, cfg ∉ Z n := fun n =>
    hFsub n cfg (fun h => hpnot (Set.mem_iUnion.mpr ⟨n, (tuplePoint_eq_tupleImage S r p).symm ▸ h⟩))
  have hses := (hval cfg hnotZ).2
  have hset : OMA.S_wp_nagata_biran_conjecture.seshadriRatios e p =
      {a : ℝ | ∃ C : IntegralCurve S, 0 < totalMultiplicity S r C cfg ∧
        a = (curveDegree S L C : ℝ) / (totalMultiplicity S r C cfg : ℝ)} := by
    ext t; constructor
    · rintro ⟨C₀, i₀, dC, m, hCi, hCdim, hCcl, hCdeg, hm, hmpos, rfl⟩
      let C : IntegralCurve S := ⟨C₀, i₀, hCcl, hCi, hCdim⟩
      have hdC_eq : (dC : ℤ) = curveDegree S L C := ((hdegC C).2 dC).mp hCdeg
      have hm_eq (j : Fin r) : m j = curveMultiplicity S C (p j) :=
        (hasImageMultiplicity_iff_eq_curveMultiplicity S C (p j) (m j)).mp (hm j)
      have htot : totalMultiplicity S r C cfg = ∑ j, m j := by
        unfold totalMultiplicity; exact Finset.sum_congr rfl fun j _ => (hm_eq j).symm
      refine ⟨C, htot.symm ▸ hmpos, ?_⟩
      have hdR : (dC : ℝ) = (curveDegree S L C : ℝ) := by exact_mod_cast hdC_eq
      rw [hdR, htot]; push_cast; rfl
    · rintro ⟨C, hmpos, rfl⟩
      have hdpos : 0 < curveDegree S L C := (hdegC C).1
      let dC : ℕ := (curveDegree S L C).toNat
      have hdC_eq : (dC : ℤ) = curveDegree S L C := Int.toNat_of_nonneg hdpos.le
      have hCdeg : OMA.S_wp_nagata_biran_conjecture.HasProjectiveDegree (C.embedding ≫ e) 1 dC :=
        ((hdegC C).2 dC).mpr hdC_eq
      refine ⟨C.scheme, C.embedding, dC, fun j => curveMultiplicity S C (p j),
        C.integral, C.dimension, C.closedImmersion, hCdeg,
        fun j => (hasImageMultiplicity_iff_eq_curveMultiplicity S C (p j) _).mpr rfl,
        hmpos, ?_⟩
      have hdR : (dC : ℝ) = (curveDegree S L C : ℝ) := by exact_mod_cast hdC_eq
      rw [hdR]; unfold totalMultiplicity; push_cast; rfl
  rw [hset]
  have hr : (d : ℝ) = (selfIntersection S L : ℝ) := by exact_mod_cast hd_eq
  rw [hr]
  exact hses
end
end NagataBiranBridge
/-!
Final assembly for `wp-nagata-biran-conjecture`:
Combines Bridges 1–5 to prove `OMA.S_wp_nagata_biran_conjecture.main`.
-/
namespace NagataBiranAssembly
open AlgebraicGeometry CategoryTheory
open OAI.MaximalSeshadri.Geometry
open NagataTwist NagataDegree NagataBiranBridge
open scoped AlgebraicGeometry
noncomputable local instance {n : ℕ} : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) := MvPolynomial.gradedAlgebra
noncomputable section
variable [_hR2_1 : Fact OMA.R_wp_nagata_biran_conjecture_R2.H1] [_hR2_2 : Fact OMA.R_wp_nagata_biran_conjecture_R2.H2] [_hR2_3 : Fact OMA.R_wp_nagata_biran_conjecture_R2.H3] [_hR2_4 : Fact OMA.R_wp_nagata_biran_conjecture_R2.H4]
/-- If an integral closed subscheme `S` of `ℙ^N_ℂ` has topological Krull dimension `2`,
then `1 ≤ N`. -/
lemma one_le_embeddingDimension (S : Surface) : 1 ≤ S.embeddingDimension := by
  by_contra h0
  push Not at h0
  have hN : S.embeddingDimension = 0 := Nat.eq_zero_of_le_zero (by omega)
  haveI : Subsingleton (complexProjectiveSpace 0) := by
    refine ⟨fun x y => ?_⟩
    have hx : x ∈ ⨆ k : Fin 1, projChart 0 k := by rw [iSup_projChart]; trivial
    have hy : y ∈ ⨆ k : Fin 1, projChart 0 k := by rw [iSup_projChart]; trivial
    obtain ⟨kx, hkx⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨ky, hky⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    have hkx0 : kx = 0 := Subsingleton.elim _ _
    have hky0 : ky = 0 := Subsingleton.elim _ _
    subst hkx0 hky0
    let mkC : ℂ → HomogeneousLocalization.Away (PGrading 0) (MvPolynomial.X 0) := fun c =>
      HomogeneousLocalization.mk
        ⟨0, ⟨MvPolynomial.C c, (MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (MvPolynomial.isHomogeneous_C _ c)⟩,
          ⟨1, (MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (MvPolynomial.isHomogeneous_one _ _)⟩,
          one_mem (Submonoid.powers (MvPolynomial.X 0))⟩
    have hsurj : Function.Surjective mkC := by
      intro x
      obtain ⟨⟨d, num, den, m, hm⟩, rfl⟩ := HomogeneousLocalization.mk_surjective x
      have hden : den.1 = MvPolynomial.X 0 ^ m := hm.symm
      have hne0 : (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 1) ℂ) ≠ 0 := fun h0 => by
        have := congrArg (MvPolynomial.eval (fun _ => (1 : ℂ))) h0; simp at this
      have hdm : m = d := by
        have h1 := den.2; rw [hden] at h1
        exact (by simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 1)).pow m :
          (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 1) ℂ).IsHomogeneous m).inj_right h1 hne0
      subst hdm
      let c : ℂ := num.1.coeff (Finsupp.single 0 m)
      have hnum : num.1 = MvPolynomial.C c * MvPolynomial.X 0 ^ m := by
        ext α
        have hα : α = Finsupp.single 0 (α 0) := by ext i; fin_cases i; simp
        by_cases h : α 0 = m
        · have hαm : α = Finsupp.single 0 m := by rw [hα, h]
          subst hαm; simp [c, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        · have h1 : num.1.coeff α = 0 := by
            by_contra hnz
            have hdeg := num.2 hnz
            have hsum : α.sum (fun _ e => e) = α 0 := by
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one]
            exact h (by
              rw [← hsum]
              simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg)
          have h2 : (MvPolynomial.C c * (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) ^ m).coeff α = 0 := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
              MvPolynomial.coeff_monomial, if_neg (by intro he; exact h (by rw [← he]; simp))]
          rw [h1, h2]
      refine ⟨c, ?_⟩
      apply HomogeneousLocalization.val_injective
      change Localization.mk (MvPolynomial.C c) ⟨1, _⟩ =
        Localization.mk num.1 ⟨den.1, _⟩
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, hnum, hden]
      ring
    haveI : Subsingleton (Spec (CommRingCat.of (HomogeneousLocalization.Away (PGrading 0) (MvPolynomial.X 0)))) :=
      ⟨fun a b => by
        apply PrimeSpectrum.ext; ext r
        obtain ⟨c, rfl⟩ := hsurj r
        by_cases hc : c = 0
        · subst hc
          have hz : mkC 0 = 0 := by
            apply HomogeneousLocalization.val_injective
            rw [HomogeneousLocalization.val_zero]
            change Localization.mk (MvPolynomial.C (0 : ℂ)) ⟨1, _⟩ = 0
            simp [Localization.mk_zero]
          rw [hz]; exact ⟨fun _ => b.asIdeal.zero_mem, fun _ => a.asIdeal.zero_mem⟩
        · have hu : IsUnit (mkC c) := by
            refine IsUnit.of_mul_eq_one (mkC c⁻¹) ?_
            apply HomogeneousLocalization.val_injective
            rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
            change Localization.mk (MvPolynomial.C c) ⟨1, _⟩ *
                Localization.mk (MvPolynomial.C c⁻¹) ⟨1, _⟩ = 1
            rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            refine ⟨1, ?_⟩
            simp [← map_mul, mul_inv_cancel₀ hc]
          exact ⟨fun ha => absurd (Ideal.eq_top_of_isUnit_mem _ ha hu) a.isPrime.ne_top,
                 fun hb => absurd (Ideal.eq_top_of_isUnit_mem _ hb hu) b.isPrime.ne_top⟩⟩
    have hbij : Function.Bijective (Proj.basicOpenIsoSpec (PGrading 0) (MvPolynomial.X 0)
        (MvPolynomial.isHomogeneous_X ℂ 0) Nat.zero_lt_one).hom :=
      (TopCat.isIso_iff_isHomeomorph _).mp inferInstance |>.bijective
    have heq := hbij.1 (Subsingleton.elim
      ((Proj.basicOpenIsoSpec (PGrading 0) (MvPolynomial.X 0)
          (MvPolynomial.isHomogeneous_X ℂ 0) Nat.zero_lt_one).hom ⟨x, hkx⟩)
      ((Proj.basicOpenIsoSpec (PGrading 0) (MvPolynomial.X 0)
          (MvPolynomial.isHomogeneous_X ℂ 0) Nat.zero_lt_one).hom ⟨y, hky⟩))
    exact congrArg Subtype.val heq
  have : Subsingleton S.scheme := by
    have := S.closedImmersion
    have hsub : Subsingleton (complexProjectiveSpace S.embeddingDimension) := by
      rw [hN]; infer_instance
    exact S.closedImmersion.isClosedEmbedding.injective.subsingleton
  have hle0 : topologicalKrullDim S.scheme ≤ 0 := by
    change (⨆ l : LTSeries (TopologicalSpace.IrreducibleCloseds S.scheme), (l.length : WithBot ℕ∞)) ≤ 0
    refine iSup_le fun l => ?_
    have : l.length = 0 := by
      by_contra hpos
      have h01 : l ⟨0, by omega⟩ < l ⟨1, by omega⟩ := l.strictMono Nat.zero_lt_one
      apply h01.ne; apply TopologicalSpace.IrreducibleCloseds.ext; ext x
      obtain ⟨y, hy⟩ := (l ⟨0, by omega⟩).isIrreducible.nonempty
      exact ⟨fun hx => h01.le hx, fun _ => by rw [Subsingleton.elim x y]; exact hy⟩
    simp [this]
  have hdim2 : topologicalKrullDim S.scheme = 2 := by
    have := S.integral; have := S.smooth
    have hloc : ∀ x : S.scheme, ∃ V : S.scheme.Opens, x ∈ V ∧ topologicalKrullDim V = (2 : WithBot ℕ∞) := by
      intro x
      obtain ⟨U, _, V, hV, hxV, eUV, hg⟩ :=
        SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 2) (f := S.structureMap) x
      have hUtop : U = ⊤ := top_unique fun y _ => by
        rw [show y = S.structureMap x from Subsingleton.elim _ _]; exact eUV hxV
      subst U
      let gA : CommRingCat.of ℂ ⟶ Γ(S.scheme, V) :=
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ S.structureMap.appLE ⊤ V eUV
      have hng : RingHom.IsStandardSmoothOfRelativeDimension 2 gA.hom := by
        let e₀ : ℂ ≃+* Γ(Spec (CommRingCat.of ℂ), ⊤) :=
          RingEquiv.ofBijective (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
            (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv)
        convert hg.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv e₀) using 1; rfl
      letI : Algebra ℂ Γ(S.scheme, V) := gA.hom.toAlgebra
      letI : Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ Γ(S.scheme, V) := hng.toAlgebra
      have : Nonempty V := ⟨⟨x, hxV⟩⟩
      have : IsDomain Γ(S.scheme, V) :=
        Function.Injective.isDomain (S.scheme.germToFunctionField V).hom
          (S.scheme.germToFunctionField_injective V)
      refine ⟨V, hxV, ?_⟩
      rw [IsHomeomorph.topologicalKrullDim_eq _ hV.isoSpec.hom.homeomorph.isHomeomorph]
      change topologicalKrullDim (PrimeSpectrum ↑Γ(S.scheme, V)) = 2
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(S.scheme, V),
        NagataSurface.ringKrullDim_eq_of_isStandardSmooth 2]
      norm_cast
    exact NagataSurface.topologicalKrullDim_eq_of_open_cover
      (fun x => (hloc x).choose) (fun x => ⟨x, (hloc x).choose_spec.1⟩) 2
      (fun x => (hloc x).choose_spec.2)
  rw [hdim2] at hle0
  exact absurd hle0 (by decide)
theorem main :
    ∀ (X : Scheme) [IsIntegral X] (f : X ⟶ OMA.S_wp_nagata_biran_conjecture.FieldSpec ℂ) (N : ℕ)
      (e : X ⟶ OMA.S_wp_nagata_biran_conjecture.ProjectiveSpace N),
      Smooth f → topologicalKrullDim X = 2 → IsClosedImmersion e →
      e ≫ OMA.S_wp_nagata_biran_conjecture.projectiveBase ℂ N = f →
      ∀ d : ℕ, OMA.S_wp_nagata_biran_conjecture.HasProjectiveDegree e 2 d →
      ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r ≥ r₀,
        ∃ bad : ℕ → Set (OMA.S_wp_nagata_biran_conjecture.tupleScheme f r).left,
          (∀ n, IsClosed (bad n) ∧ bad n ≠ Set.univ) ∧
          ∀ p : Fin r → OMA.S_wp_nagata_biran_conjecture.SurfacePoints f,
            Function.Injective (fun j => OMA.S_wp_nagata_biran_conjecture.pointOf (p j)) →
            OMA.S_wp_nagata_biran_conjecture.tuplePoint p ∉ ⋃ n, bad n →
            sInf (OMA.S_wp_nagata_biran_conjecture.seshadriRatios e p) = Real.sqrt ((d : ℝ) / r) := by
  refine NagataBiranBridge.main_of_surface_bridges
    (fun X hX f hsm hdim => letI := hX; letI := hsm; NagataSurface.smoothOfRelDimTwo_of_smooth_dim2 X f hdim)
    (fun S => ?_)
  haveI := S.integral; haveI := S.closedImmersion; haveI := S.smooth
  haveI : CompactSpace S.scheme := by
    haveI : IsIso (CommRingCat.ofHom (constantsInDegreeZero S.embeddingDimension)) := by
      let e : ℂ ≃+* (MvPolynomial.homogeneousSubmodule (Fin (S.embeddingDimension + 1)) ℂ 0) :=
        RingEquiv.ofBijective (constantsInDegreeZero S.embeddingDimension) ⟨fun a b h => by
          have := congrArg (fun x => (x.1 : MvPolynomial (Fin (S.embeddingDimension + 1)) ℂ).coeff 0) h
          simpa [constantsInDegreeZero] using this,
        fun ⟨p, hp⟩ => ⟨p.coeff 0, Subtype.ext (by
          ext d; by_cases hd : d = 0
          · subst hd; simp [constantsInDegreeZero]
          · simp only [constantsInDegreeZero, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              MvPolynomial.coeff_C, if_neg (Ne.symm hd)]
            by_contra hnz
            have h0 := (MvPolynomial.mem_homogeneousSubmodule 0 p).mp hp (Ne.symm hnz)
            exact hd (Finsupp.ext fun i => by
              rw [Finsupp.weight_apply, Finsupp.sum] at h0
              have h0' : ∑ j ∈ d.support, d j = 0 := by simpa using h0
              by_cases hi : i ∈ d.support
              · exact (Finset.sum_eq_zero_iff.mp h0') i hi
              · exact Finsupp.notMem_support_iff.mp hi))⟩⟩
      exact e.toCommRingCatIso.isIso_hom
    haveI : IsProper (projectiveSpaceToSpec S.embeddingDimension) := by
      let A := MvPolynomial (Fin (S.embeddingDimension + 1)) ℂ
      let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (S.embeddingDimension + 1)) ℂ
      let : Algebra ℂ (𝒜 0) := SetLike.GradeZero.instAlgebra 𝒜
      let : IsScalarTower ℂ (𝒜 0) A := ⟨fun a b c => smul_mul_assoc a (b : A) c⟩
      let : Algebra.FiniteType (𝒜 0) A := Algebra.FiniteType.of_restrictScalars_finiteType ℂ (𝒜 0) A
      have hp : IsProper (Proj.toSpecZero 𝒜) := Proj.instIsProperToSpecZeroOfFiniteTypeSubtypeMemOfNatNat 𝒜
      have : IsIso (Spec.map (CommRingCat.ofHom (constantsInDegreeZero S.embeddingDimension))) := inferInstance
      unfold projectiveSpaceToSpec
      exact IsProper.stableUnderComposition.comp_mem _ _ hp inferInstance
    haveI : IsProper S.structureMap := by
      rw [← S.overComplex]; exact inferInstance
    exact QuasiCompact.compactSpace_of_compactSpace (f := S.structureMap)
  have hN : 1 ≤ S.embeddingDimension := one_le_embeddingDimension S
  obtain ⟨i₀, hi₀⟩ := NagataTwist.exists_generic_chart S.embedding
  let L : LineBundle S.scheme := NagataTwist.O1 S.embedding i₀ hi₀
  have hL : L.IsAmple := NagataTwist.O1_isAmple S.embedding i₀ hi₀
  refine ⟨L, hL, ?_, ?_⟩
  · intro d hd
    have hmatch := NagataDegree.projectiveHilbertFunction_eq_h0 S.structureMap hN
      S.embedding S.overComplex i₀ hi₀
    exact NagataDegree.surface_degree_eq_selfIntersection S L hL hmatch d hd
  · intro C
    haveI := C.integral; haveI := C.closedImmersion
    have hpos : 0 < curveDegree S L C := (Fact.out (p := OMA.R_wp_nagata_biran_conjecture_R2.H4)).2.2.2.1 S C L hL
    refine ⟨hpos, fun dC => ?_⟩
    obtain ⟨j₀, hj₀⟩ := NagataTwist.exists_generic_chart (C.embedding ≫ S.embedding)
    have hmatch_C := NagataDegree.projectiveHilbertFunction_eq_h0
      (C.embedding ≫ S.structureMap) hN (C.embedding ≫ S.embedding)
      (by rw [Category.assoc, S.overComplex]) j₀ hj₀
    have hmatch_L : ∃ n₀ : ℕ, ∀ n ≥ n₀,
        OMA.S_wp_nagata_biran_conjecture.projectiveHilbertFunction (C.embedding ≫ S.embedding) n =
          cohomologyDimension (C.embedding ≫ S.structureMap) ((L.pullback C.embedding).pow n).sheaf 0 := by
      obtain ⟨n₀, hn₀⟩ := hmatch_C
      refine ⟨n₀, fun n hn => (hn₀ n hn).trans ?_⟩
      exact (Fact.out (p := OMA.R_wp_nagata_biran_conjecture_R2.H1)).2.2.2.2.1 (C.embedding ≫ S.structureMap)
        (NagataPullback.O1PullbackPowIso C.embedding S.embedding i₀ hi₀ j₀ hj₀ n).symm 0
    exact NagataDegree.curve_degree_iff_curveDegree S L hL C hpos hmatch_L dC
end
end NagataBiranAssembly
namespace OMA.R_wp_nagata_biran_conjecture_R2
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wp_nagata_biran_conjecture.main :=
  fun h1 h2 h3 h4 =>
    letI : Fact H1 := ⟨h1⟩
    letI : Fact H2 := ⟨h2⟩
    letI : Fact H3 := ⟨h3⟩
    letI : Fact H4 := ⟨h4⟩
    NagataBiranAssembly.main
end OMA.R_wp_nagata_biran_conjecture_R2
