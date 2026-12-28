import FormalConjectures.Wikipedia.ResolutionOfSingularities
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.RelativeGluing
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Data.Countable.Small
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Logic.Small.Basic
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Local
/-!
Adapted under Apache License 2.0 from:
OpenAI, openai/math (https://github.com/openai/math,
commit 0364b3e0, license Apache-2.0),
paths lean/OAI/AlgebraicGeometry/{Blowup,IdealSheaf,Smooth,Resolution/Atlas,Resolution/Graded}/*.lean
and lean/OAI/RingTheory/{CommonField,LocalAlgebra}/*.lean.

Reduction `AlgebraicGeometry.resolution_of_singularities.R1` (`107 pts`):
descends the universe-polymorphic target `(k, K, ι : Type u)` to a countable
perfect subfield pair `(k₀, K₀)` in `Type 0`, splitting into:
  * `H1`: `Graded.affine_resolution` in `Type 0` (pure `Type 0`, 259 modules)
  * `H2`: `H1 → Atlas.exists_resolving_center` in `Type 0` (9 modules, proved in `R1.H2.lean`)

Modifications from upstream: Lean 4.33.1 and lint.py adaptations (comments/notations/attributes
normalized, `protected` / `scoped instance` prefixes inside reductions, `universe u` descent
and direct `Scheme.HasResolution` blowup glue bypassing `NormalCenter`/`NormalCrossings`/`Supported`).
-- Credit: @laurilehtinen
-/


-- === MODULE OAI.AlgebraicGeometry.Blowup.ReesAlgebra ===
section

section

namespace OAI.AlgebraicGeometry.Blowup

open _root_.Polynomial DirectSum _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R]

public def reesGrade (I : Ideal R) (n : ℕ) : Submodule R (reesAlgebra I) where
  carrier := {p | ∀ m, m ≠ n → (p : R[X]).coeff m = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq m hm
    change (p.val + q.val).coeff m = 0
    simp [hp m hm, hq m hm]
  smul_mem' := by
    intro r p hp m hm
    change (r • p.val).coeff m = 0
    simp [hp m hm]

theorem reesGrade_eq_monomial (I : Ideal R) (n : ℕ)
    (p : reesAlgebra I) (hp : p ∈ reesGrade I n) :
    (p : R[X]) = monomial n ((p : R[X]).coeff n) := by
  ext m
  by_cases hm : m = n
  · subst m
    simp
  · simp [coeff_monomial, Ne.symm hm, hp m hm]

theorem mem_reesGrade_iff {I : Ideal R} {n : ℕ} {x : reesAlgebra I} :
    x ∈ reesGrade I n ↔ ∃ a : R, monomial n a = x.val := by
  constructor
  · intro h
    exact ⟨_, (reesGrade_eq_monomial I n x h).symm⟩
  · rintro ⟨a, ha⟩ m hm
    rw [← ha, coeff_monomial, if_neg (Ne.symm hm)]

theorem monomial_mem_reesGrade (I : Ideal R) (n : ℕ)
    (r : R) (hr : r ∈ I ^ n) :
    (⟨monomial n r, reesAlgebra.monomial_mem.mpr hr⟩ : reesAlgebra I)
      ∈ reesGrade I n := by
  intro m hm
  simp [coeff_monomial, Ne.symm hm]

public instance reesGrade_gradedMonoid (I : Ideal R) : SetLike.GradedMonoid (reesGrade I) where
  one_mem := by
    intro m hm
    simp [coeff_one, hm]
  mul_mem := by
    intro i j p q hp hq m hm
    change (p.val * q.val).coeff m = 0
    rw [reesGrade_eq_monomial I i p hp, reesGrade_eq_monomial I j q hq]
    simp [monomial_mul_monomial, coeff_monomial, Ne.symm hm]

theorem rees_recompose_coeff (I : Ideal R)
    (p : ⨁ n, reesGrade I n) (n : ℕ) :
    (((DirectSum.coeAddMonoidHom (reesGrade I)) p : reesAlgebra I) : R[X]).coeff n =
      (((p n : reesGrade I n) : reesAlgebra I) : R[X]).coeff n := by
  induction p using DirectSum.induction_on with
  | zero => simp
  | of j p =>
    by_cases h : j = n
    · subst j
      simp
    · simp [DirectSum.of_eq_of_ne (β := fun n => reesGrade I n) j n p (Ne.symm h),
        p.property n (Ne.symm h)]
  | add p q hp hq => simp_all

theorem reesGrade_isInternal (I : Ideal R) : DirectSum.IsInternal (reesGrade I) := by
  classical
  constructor
  · intro p q hpq
    apply DFinsupp.ext
    intro n
    apply Subtype.ext
    apply Subtype.ext
    rw [reesGrade_eq_monomial I n (p n) (p n).property,
      reesGrade_eq_monomial I n (q n) (q n).property]
    congr 1
    rw [← rees_recompose_coeff I p n, ← rees_recompose_coeff I q n, hpq]
  · intro p
    let piece (n : ℕ) : reesGrade I n :=
      ⟨⟨monomial n (p.val.coeff n), reesAlgebra.monomial_mem.mpr (p.property n)⟩,
        monomial_mem_reesGrade I n _ (p.property n)⟩
    refine ⟨∑ n ∈ p.val.support, DirectSum.of (fun n => reesGrade I n) n (piece n), ?_⟩
    apply Subtype.ext
    simpa [piece] using p.val.as_sum_support.symm

public noncomputable instance reesGrade_gradedAlgebra (I : Ideal R) :
    GradedAlgebra (reesGrade I) :=
  (reesGrade_isInternal I).gradedAlgebra

theorem reesGrade_zero_algebraMap_surjective (I : Ideal R) :
    Function.Surjective (algebraMap R (reesGrade I 0)) := by
  intro p
  refine ⟨((p : reesAlgebra I) : R[X]).coeff 0, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  simpa using (reesGrade_eq_monomial I 0 p.val p.property).symm

public instance reesGrade_zero_scalarTower (I : Ideal R) :
    IsScalarTower R (reesGrade I 0) (reesAlgebra I) :=
  IsScalarTower.of_algebraMap_eq' (R := R) (S := reesGrade I 0) (A := reesAlgebra I) rfl

public instance reesGrade_zero_finiteType (I : Ideal R) [IsNoetherianRing R] :
    Algebra.FiniteType (reesGrade I 0) (reesAlgebra I) :=
  Algebra.FiniteType.of_restrictScalars_finiteType R (reesGrade I 0) (reesAlgebra I)

public noncomputable abbrev affineBlowup (I : Ideal R) : Scheme := Proj (reesGrade I)

public noncomputable def affineBlowupToSpec (I : Ideal R) : affineBlowup I ⟶ Spec (.of R) :=
  CategoryStruct.comp (Proj.toSpecZero (reesGrade I))
    (Spec.map (CommRingCat.ofHom (algebraMap R (reesGrade I 0))))

public instance affineBlowupToSpec_isProper (I : Ideal R) [IsNoetherianRing R] :
    IsProper (affineBlowupToSpec I) := by
  let φ : R →+* reesGrade I 0 := algebraMap R (reesGrade I 0)
  have hφ : Function.Surjective φ := reesGrade_zero_algebraMap_surjective I
  let φcat : CommRingCat.of R ⟶ CommRingCat.of (reesGrade I 0) := CommRingCat.ofHom φ
  have hφcat : Function.Surjective φcat := hφ
  let : IsClosedImmersion (Spec.map φcat) :=
    IsClosedImmersion.spec_of_surjective φcat hφcat
  change IsProper (CategoryStruct.comp (Proj.toSpecZero (reesGrade I)) (Spec.map (CommRingCat.ofHom φ)))
  infer_instance

end OAI.AlgebraicGeometry.Blowup
end


-- === MODULE OAI.AlgebraicGeometry.Blowup ===
section

section

universe u

open OAI.AlgebraicGeometry.Blowup

namespace OAI.AlgebraicGeometry
open _root_.AlgebraicGeometry CategoryTheory

public def IsBlowup {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X) : Prop :=
  ∀ (U : X.affineOpens), (U.val : Set X).Nonempty →
    ∃ g : affineBlowup (I.ideal U) ⟶ Y,
      IsPullback g (affineBlowupToSpec (I.ideal U)) f (IsAffineOpen.fromSpec U.property)

namespace Blowup

public structure UniqueLiftWhen {X Y T : Scheme.{u}} (f : Y ⟶ X) (g : T ⟶ X) (P : Prop) : Prop where
  exists_iff : (∃ l : T ⟶ Y, CategoryStruct.comp l f = g) ↔ P
  unique : ∀ {l l' : T ⟶ Y}, CategoryStruct.comp l f = g → CategoryStruct.comp l' f = g → l = l'

public def AffineLiftCriterion {A : Type u} [CommRing A] (I : Ideal A) {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of A)) : Prop :=
  ∀ {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    (g : A →+* R), Function.Injective g →
    UniqueLiftWhen f (Spec.map (CommRingCat.ofHom g)) (I.map g).IsPrincipal

public def LocalLiftCriterion {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X) : Prop :=
  ∀ (U : X.affineOpens), (U.val : Set X).Nonempty →
    ∀ {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
      (g : Γ(X, U) →+* R), Function.Injective g →
      UniqueLiftWhen f (CategoryStruct.comp (Spec.map (CommRingCat.ofHom g)) (IsAffineOpen.fromSpec U.property))
        ((I.ideal U).map g).IsPrincipal

public structure IsProperModel {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X) : Prop where
  isBlowup : IsBlowup I f
  localLiftCriterion : LocalLiftCriterion I f
  integral : IsIntegral Y
  dominant : IsDominant f
  proper : IsProper f
  dense : Dense (I.support.compl : Set X)
  dense_preimage : Dense ((f ⁻¹ᵁ I.support.compl) : Set Y)
  iso : IsIso (f ∣_ I.support.compl)

end Blowup

end OAI.AlgebraicGeometry
end


-- === MODULE OAI.AlgebraicGeometry.Blowup.Charts ===
section

section

namespace OAI.AlgebraicGeometry.Blowup

noncomputable section

open _root_.Polynomial _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] (I : Ideal R)

public def reesGenerator (a : I) : reesAlgebra I :=
  ⟨monomial 1 a.val, reesAlgebra.monomial_mem.mpr (by simp)⟩

theorem reesGenerator_mem (a : I) : reesGenerator I a ∈ reesGrade I 1 :=
  monomial_mem_reesGrade I 1 a.val (by simp)

public def reesEvalOne : reesAlgebra I →+* R :=
  (Polynomial.evalRingHom 1).comp (reesAlgebra I).val.toRingHom

@[simp]
theorem reesEvalOne_generator (a : I) : reesEvalOne I (reesGenerator I a) = a := by
  simp [reesEvalOne, reesGenerator]

theorem reesEvalOne_homogeneous (n : ℕ) (p : reesAlgebra I)
    (hp : p ∈ reesGrade I n) : reesEvalOne I p = p.val.coeff n := by
  change Polynomial.eval 1 p.val = _
  rw [reesGrade_eq_monomial I n p hp]
  simp

theorem reesEvalOne_powers_le (a : I) :
    Submonoid.powers (reesGenerator I a) ≤ (Submonoid.powers a.val).comap (reesEvalOne I) := by
  rintro _ ⟨n, rfl⟩
  change reesEvalOne I ((reesGenerator I a) ^ n) ∈ Submonoid.powers a.val
  simp only [map_pow, reesEvalOne_generator]
  exact ⟨n, rfl⟩

public abbrev blowupChart (a : I) :=
  HomogeneousLocalization.Away (reesGrade I) (reesGenerator I a)

public noncomputable def blowupChartToLocalization (a : I) :
    blowupChart I a →+* Localization.Away a.val :=
  (IsLocalization.map (Localization.Away a.val) (reesEvalOne I) (reesEvalOne_powers_le I a)).comp
    (algebraMap (blowupChart I a) (Localization.Away (reesGenerator I a)))

theorem blowupChartToLocalization_mk (a : I) (n : ℕ)
    (p : reesAlgebra I) (hp : p ∈ reesGrade I (n • 1)) :
    blowupChartToLocalization I a
      (HomogeneousLocalization.Away.mk (reesGrade I) (reesGenerator_mem I a) n p hp) =
      Localization.mk (p.val.coeff n) (⟨a.val ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers a.val) := by
  change IsLocalization.map (Localization.Away a.val) (reesEvalOne I)
    (reesEvalOne_powers_le I a)
    (Localization.mk p
      (⟨(reesGenerator I a) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (reesGenerator I a))) = _
  simp only [Localization.mk_eq_mk', IsLocalization.map_mk']
  congr 1
  · exact reesEvalOne_homogeneous I n p (by simpa using hp)
  · apply Subtype.ext
    simp

theorem blowupChartToLocalization_injective (a : I) :
    Function.Injective (blowupChartToLocalization I a) := by
  intro x y hxy
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (reesGrade I) (reesGenerator_mem I a) x
  obtain ⟨m, q, hq, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (reesGrade I) (reesGenerator_mem I a) y
  rw [blowupChartToLocalization_mk, blowupChartToLocalization_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hxy
  obtain ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩ := hxy
  change a.val ^ k * (a.val ^ m * p.val.coeff n) =
    a.val ^ k * (a.val ^ n * q.val.coeff m) at hk
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨⟨(reesGenerator I a) ^ k, ⟨k, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  change (monomial 1 a.val) ^ k * ((monomial 1 a.val) ^ m * p.val) =
    (monomial 1 a.val) ^ k * ((monomial 1 a.val) ^ n * q.val)
  rw [reesGrade_eq_monomial I n p (by simpa using hp),
    reesGrade_eq_monomial I m q (by simpa using hq)]
  simp only [monomial_pow, one_mul, monomial_mul_monomial]
  rw [Nat.add_comm m n, hk]

public def baseFraction (a : R) (n : ℕ) (b : R) : Localization.Away a :=
  Localization.mk b (⟨a ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers a)

@[simp]
theorem baseFraction_zero (a b : R) :
    baseFraction a 0 b = algebraMap R (Localization.Away a) b := by
  have hden : (⟨a ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers a) = 1 :=
    Subtype.ext (pow_zero a)
  unfold baseFraction
  rw [hden]
  rfl

theorem baseFraction_add (a : R) (n : ℕ) (b c : R) :
    baseFraction a n (b + c) = baseFraction a n b + baseFraction a n c :=
  (Localization.add_mk_self b _ c).symm

theorem baseFraction_mul (a : R) (n m : ℕ) (b c : R) :
    baseFraction a n b * baseFraction a m c = baseFraction a (n + m) (b * c) := by
  simp only [baseFraction, Localization.mk_mul]
  congr 1
  apply Subtype.ext
  exact (pow_add a n m).symm

theorem mem_range_blowupChartToLocalization_iff (a : I) (z : Localization.Away a.val) :
    z ∈ Set.range (blowupChartToLocalization I a) ↔
      ∃ (n : ℕ) (b : R), b ∈ I ^ n ∧ baseFraction a.val n b = z := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨n, p, hp, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective (reesGrade I) (reesGenerator_mem I a) x
    refine ⟨n, p.val.coeff n, p.property n, ?_⟩
    exact (blowupChartToLocalization_mk I a n p hp).symm
  · rintro ⟨n, b, hb, rfl⟩
    let p : reesAlgebra I := ⟨monomial n b, reesAlgebra.monomial_mem.mpr hb⟩
    have hp : p ∈ reesGrade I (n • 1) := by
      simpa using monomial_mem_reesGrade I n b hb
    refine ⟨HomogeneousLocalization.Away.mk (reesGrade I) (reesGenerator_mem I a) n p hp, ?_⟩
    rw [blowupChartToLocalization_mk]
    simp [p, baseFraction]

public def blowupChartImage (a : I) : Subalgebra R (Localization.Away a.val) where
  carrier := Set.range (blowupChartToLocalization I a)
  zero_mem' := ⟨0, map_zero _⟩
  one_mem' := ⟨1, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add _ x y⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x * y, map_mul _ x y⟩
  algebraMap_mem' r := by
    apply (mem_range_blowupChartToLocalization_iff I a _).mpr
    exact ⟨0, r, by simp, baseFraction_zero a.val r⟩

theorem blowupChartImage_eq_adjoin (a : I) :
    blowupChartImage I a =
      Algebra.adjoin R (Set.range (fun b : I => baseFraction a.val 1 b.val)) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨n, b, hb, rfl⟩ := (mem_range_blowupChartToLocalization_iff I a z).mp hz
    clear hz
    induction n generalizing b with
    | zero =>
      rw [baseFraction_zero]
      exact Subalgebra.algebraMap_mem _ b
    | succ n ih =>
      rw [pow_succ'] at hb
      refine Submodule.smul_induction_on hb ?_ ?_
      · intro r hr s hs
        change baseFraction a.val (n + 1) (r * s) ∈ _
        rw [Nat.add_comm n 1, ← baseFraction_mul]
        exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨⟨r, hr⟩, rfl⟩) (ih s hs)
      · intro r s hr hs
        rw [baseFraction_add]
        exact Subalgebra.add_mem _ hr hs
  · apply Algebra.adjoin_le
    rintro _ ⟨b, rfl⟩
    apply (mem_range_blowupChartToLocalization_iff I a _).mpr
    exact ⟨1, b.val, by simp, rfl⟩

theorem reesGenerators_adjoin :
    Algebra.adjoin R (Set.range (reesGenerator I)) = ⊤ := by
  apply Subalgebra.map_injective (f := (reesAlgebra I).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
  refine Eq.trans ?_ (adjoin_monomial_eq_reesAlgebra I)
  congr 1
  ext p
  constructor
  · rintro ⟨q, ⟨a, rfl⟩, rfl⟩
    exact ⟨a.val, a.property, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨reesGenerator I ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩

theorem reesGenerators_adjoin_zero :
    Algebra.adjoin (reesGrade I 0) (Set.range (reesGenerator I)) = ⊤ := by
  have hle : Algebra.adjoin R (Set.range (reesGenerator I)) ≤
      (Algebra.adjoin (reesGrade I 0) (Set.range (reesGenerator I))).restrictScalars R :=
    Algebra.adjoin_le (fun _ hx => Algebra.subset_adjoin (R := reesGrade I 0) hx)
  rw [reesGenerators_adjoin] at hle
  apply top_le_iff.mp
  intro p _
  exact hle (by trivial)

theorem affineBlowup_chart_cover :
    (⨆ a : I, Proj.basicOpen (reesGrade I) (reesGenerator I a)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (reesGrade I) (reesGenerator I)
    (fun a => ⟨1, reesGenerator_mem I a⟩) (reesGenerators_adjoin_zero I)

theorem exists_nonzero_chart (y : affineBlowup I) :
    ∃ a : I, a.val ≠ 0 ∧ y ∈ Proj.basicOpen (reesGrade I)
      (reesGenerator I a) := by
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((affineBlowup_chart_cover I).ge (Set.mem_univ y))
  refine ⟨a, ?_, ha⟩
  intro h
  have hz : reesGenerator I a = 0 := by
    apply Subtype.ext
    change monomial 1 a.val = 0
    rw [h, map_zero]
  rw [Proj.mem_basicOpen, hz] at ha
  exact ha (Ideal.zero_mem _)

public def blowupChartConstants (a : I) : R →+* blowupChart I a :=
  (HomogeneousLocalization.fromZeroRingHom (reesGrade I)
    (Submonoid.powers (reesGenerator I a))).comp (algebraMap R (reesGrade I 0))

@[simp]
theorem blowupChartToLocalization_constants (a : I) (r : R) :
    blowupChartToLocalization I a (blowupChartConstants I a r) =
      algebraMap R (Localization.Away a.val) r := by
  change IsLocalization.map (Localization.Away a.val) (reesEvalOne I)
    (reesEvalOne_powers_le I a)
    (Localization.mk (algebraMap R (reesAlgebra I) r)
      (1 : Submonoid.powers (reesGenerator I a))) = _
  rw [Localization.mk_one_eq_algebraMap, IsLocalization.map_eq]
  congr 1
  simp [reesEvalOne]

theorem blowupChartToLocalization_surjective_of_isUnit (a : I) (ha : IsUnit a.val) :
    Function.Surjective (blowupChartToLocalization I a) := by
  intro z
  let e : R ≃ₐ[R] Localization.Away a.val :=
    IsLocalization.atUnit R (Localization.Away a.val) a.val ha
  obtain ⟨r, hr⟩ := e.surjective z
  have he : e r = algebraMap R (Localization.Away a.val) r := by
    simpa using e.commutes r
  change z ∈ Set.range (blowupChartToLocalization I a)
  apply (mem_range_blowupChartToLocalization_iff I a z).mpr
  exact ⟨0, r, by simp, (baseFraction_zero a.val r).trans (he.symm.trans hr)⟩

theorem blowupChartConstants_bijective_of_isUnit (a : I) (ha : IsUnit a.val) :
    Function.Bijective (blowupChartConstants I a) := by
  let e : R ≃ₐ[R] Localization.Away a.val :=
    IsLocalization.atUnit R (Localization.Away a.val) a.val ha
  have he (r : R) : e r = algebraMap R (Localization.Away a.val) r := by
    simpa using e.commutes r
  constructor
  · intro r s hrs
    apply e.injective
    rw [he, he, ← blowupChartToLocalization_constants, ← blowupChartToLocalization_constants, hrs]
  · intro x
    obtain ⟨r, hr⟩ := e.surjective (blowupChartToLocalization I a x)
    refine ⟨r, blowupChartToLocalization_injective I a ?_⟩
    rw [blowupChartToLocalization_constants, ← he, hr]

theorem reesGenerator_dvd_of_isUnit (a : I) (ha : IsUnit a.val) (b : I) :
    reesGenerator I a ∣ reesGenerator I b := by
  obtain ⟨c, hc⟩ := (ha.dvd : a.val ∣ b.val)
  refine ⟨algebraMap R (reesAlgebra I) c, ?_⟩
  apply Subtype.ext
  change monomial 1 b.val = monomial 1 a.val * C c
  rw [monomial_mul_C, ← hc]

theorem affineBlowup_unit_chart_eq_top (a : I) (ha : IsUnit a.val) :
    Proj.basicOpen (reesGrade I) (reesGenerator I a) = ⊤ := by
  apply top_le_iff.mp
  rw [← affineBlowup_chart_cover I]
  exact iSup_le (fun b => Proj.basicOpen_mono (reesGrade I) (reesGenerator I a) (reesGenerator I b)
    (reesGenerator_dvd_of_isUnit I a ha b))

theorem affineBlowup_chart_structureMap (a : I) :
    CategoryStruct.comp (Proj.awayι (reesGrade I) (reesGenerator I a) (reesGenerator_mem I a) (by decide))
      (affineBlowupToSpec I) = Spec.map (CommRingCat.ofHom (blowupChartConstants I a)) := by
  unfold affineBlowupToSpec
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

theorem affineBlowupToSpec_isIso_of_isUnit (a : I) (ha : IsUnit a.val) :
    IsIso (affineBlowupToSpec I) := by
  let j : Spec (.of (blowupChart I a)) ⟶ affineBlowup I :=
    Proj.awayι (reesGrade I) (reesGenerator I a) (reesGenerator_mem I a) (by decide)
  let : IsOpenImmersion j := by
    dsimp [j]
    infer_instance
  let : IsIso j := isIso_of_isOpenImmersion_of_opensRange_eq_top j (by
    dsimp only [j]
    rw [Proj.opensRange_awayι]
    exact affineBlowup_unit_chart_eq_top I a ha)
  let φ : CommRingCat.of R ⟶ CommRingCat.of (blowupChart I a) :=
    CommRingCat.ofHom (blowupChartConstants I a)
  let : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr
    (blowupChartConstants_bijective_of_isUnit I a ha)
  have hj : CategoryStruct.comp j (affineBlowupToSpec I) = Spec.map φ := affineBlowup_chart_structureMap I a
  let : IsIso (CategoryStruct.comp j (affineBlowupToSpec I)) := by
    rw [hj]
    infer_instance
  exact IsIso.of_isIso_comp_left j (affineBlowupToSpec I)

end

end OAI.AlgebraicGeometry.Blowup
end


-- === MODULE OAI.AlgebraicGeometry.Blowup.AffineLift ===
section

noncomputable section

namespace OAI.AlgebraicGeometry.Blowup
universe u
open CategoryTheory _root_.AlgebraicGeometry

namespace Affine
variable {A : Type u} [CommRing A]

variable {I : Ideal A}

public abbrev Denominator (I : Ideal A) := {a : I // a.val ≠ 0}

lemma exists_denominator (hi : I ≠ ⊥) : Nonempty (Denominator I) := by
  obtain ⟨a, ha, ha'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  exact ⟨⟨⟨a, ha⟩, ha'⟩⟩

open IsLocalRing in
lemma exists_image_generator (hi : I ≠ ⊥) {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    (g : A →+* R) (hg : Function.Injective g) (hp : (I.map g).IsPrincipal) :
    ∃ a : Denominator I, I.map g ≤ Ideal.span {g a.val} := by
  obtain ⟨⟨d, hd⟩⟩ := hp
  change I.map g = Ideal.span {d} at hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hi <| (Ideal.map_eq_bot_iff_of_injective hg).mp (by simpa using hd)
  
  have h : ¬ I ≤ Ideal.comap g (Ideal.span {d} * maximalIdeal R) := by
    intro h
    replace h := Ideal.map_le_iff_le_comap.mpr h
    rw [hd, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton_mul] at h
    obtain ⟨z, hz, he⟩ := h
    have ez : z = 1 := mul_left_cancel₀ hd0 (he.trans (mul_one d).symm)
    simp [ez] at hz
  obtain ⟨a, ha, ha'⟩ := SetLike.not_le_iff_exists.mp h
  have ha0 : a ≠ 0 := fun e ↦ ha' (e ▸ Ideal.zero_mem _)
  refine ⟨⟨⟨a, ha⟩, ha0⟩, ?_⟩
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hd ▸ Ideal.mem_map_of_mem g ha)
  have hbu : IsUnit b := by
    by_contra hbu
    exact ha' <| Ideal.mem_span_singleton_mul.mpr ⟨b, hbu, hb.symm⟩
  rw [hd, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  change g a ∣ d
  simpa [hb] using (mul_dvd_mul_left d (hbu.dvd (a := (1 : R))))

variable (K : Type u) [Field K] [Algebra A K]

public def ratio (a : Denominator I) (b : I) : K :=
  algebraMap A K b.val / algebraMap A K a.val

public def chart (a : Denominator I) : Subalgebra A K :=
  Algebra.adjoin A (Set.range (ratio K a))

variable {K}

lemma map_denominator_ne_zero (hinj : Function.Injective (algebraMap A K)) (a : Denominator I) :
    algebraMap A K a.val ≠ 0 := by simpa using hinj.ne a.property

lemma ratio_mul (hinj : Function.Injective (algebraMap A K))
    (a : Denominator I) (b : I) :
    ∃ x : chart K a, x.val = ratio K a b ∧
      x * algebraMap A _ a.val = algebraMap A _ b.val :=
  ⟨⟨ratio K a b, Algebra.subset_adjoin ⟨b, rfl⟩⟩, rfl,
    Subtype.ext <| div_mul_cancel₀ _ (map_denominator_ne_zero hinj a)⟩

lemma chart_ext (hinj : Function.Injective (algebraMap A K)) (a : Denominator I)
    (φ : chart K a →ₐ[A] K) :
    φ = (chart K a).val := by
  apply AlgHom.ext_of_eq_adjoin (S := chart K a) (s := Set.range (ratio K a)) rfl
  rintro _ ⟨b, rfl⟩
  obtain ⟨x, hx, hx'⟩ := ratio_mul hinj a b
  have h (f : chart K a →ₐ[A] K) := congrArg f hx'
  simp only [map_mul, AlgHom.commutes] at h
  rw [← show x = ⟨ratio K a b, _⟩ from Subtype.ext hx]
  exact mul_right_cancel₀ (map_denominator_ne_zero hinj a)
    ((h φ).trans (h (chart K a).val).symm)

variable {R : Type u} [CommRing R] [Algebra A R]

lemma principal_of_lift (hinj : Function.Injective (algebraMap A K))
    (a : Denominator I) (φ : chart K a →ₐ[A] R) :
    (I.map (algebraMap A R)).IsPrincipal := by
  refine ⟨algebraMap A R a.val, le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr <| Ideal.mem_map_of_mem _ a.val.property)⟩
  intro b hb
  obtain ⟨x, -, hx⟩ := ratio_mul hinj a ⟨b, hb⟩
  exact Ideal.mem_span_singleton'.mpr ⟨φ x, by simpa using congrArg φ hx⟩

lemma exists_lift (hinj : Function.Injective (algebraMap A K))
    (ι : R →ₐ[A] K) (hι : Function.Injective ι) (a : Denominator I)
    (h : I.map (algebraMap A R) ≤ Ideal.span {algebraMap A R a.val}) :
    Nonempty (chart K a →ₐ[A] R) := by
  suffices hle : chart K a ≤ ι.range from
    ⟨(AlgEquiv.ofInjective _ hι).symm.toAlgHom.comp (Subalgebra.inclusion hle)⟩
  apply Algebra.adjoin_le
  rintro _ ⟨b, rfl⟩
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp (h <| Ideal.mem_map_of_mem _ b.property)
  exact ⟨x, (eq_div_iff (map_denominator_ne_zero hinj a)).mpr (by simpa using congrArg ι hx)⟩

public def specAlg (A R : Type u) [CommRing A] [CommRing R] [Algebra A R] :
    Spec (.of R) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A R))

lemma dominant_spec_map {B : Type u} [CommRing B] (g : A →+* B)
    (hg : Function.Injective g) :
    IsDominant (Spec.map (CommRingCat.ofHom g)) :=
  ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical g).mpr (by
    rw [(RingHom.injective_iff_ker_eq_bot g).mp hg]
    exact bot_le)⟩

variable {Y : Scheme.{u}} {f : Y ⟶ Spec (.of A)}

section
variable {B : Type u} [CommRing B] [Algebra A B]
  (j : Spec (.of B) ⟶ Y) (hj : CategoryStruct.comp j f = specAlg A B)
include hj

lemma spec_over (φ : B →ₐ[A] R) :
    CategoryStruct.comp (CategoryStruct.comp (Spec.map (CommRingCat.ofHom φ.toRingHom)) j) f = specAlg A R := by
  rw [Category.assoc, hj, specAlg, specAlg, ← Spec.map_comp]
  refine congrArg Spec.map (ConcreteCategory.hom_ext _ _ ?_)
  exact φ.commutes

lemma spec_factor [IsOpenImmersion j] [IsLocalRing R] (g : Spec (.of R) ⟶ Y)
    (hg : CategoryStruct.comp g f = specAlg A R)
    (h : g (IsLocalRing.closedPoint R) ∈ Set.range j) :
    ∃ φ : B →ₐ[A] R, CategoryStruct.comp (Spec.map (CommRingCat.ofHom φ.toRingHom)) j = g := by
  have hj' : Set.range g ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map g.continuous).mem_open
      j.opensRange.isOpen h
  let φ := Spec.preimage (IsOpenImmersion.lift j g hj')
  have hφ : CategoryStruct.comp (Spec.map φ) j = g := (congrArg (CategoryStruct.comp · j) (Spec.map_preimage _)).trans
    (IsOpenImmersion.lift_fac j g hj')
  have : CategoryStruct.comp (CommRingCat.ofHom (algebraMap A B)) φ = CommRingCat.ofHom (algebraMap A R) := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    change CategoryStruct.comp (Spec.map φ) (specAlg A B) = specAlg A R
    rw [← hj, ← Category.assoc, hφ, hg]
  exact ⟨{ φ.hom with commutes' := fun a ↦ ConcreteCategory.congr_hom this a }, hφ⟩

end

public def HasCharts (I : Ideal A) (f : Y ⟶ Spec (.of A)) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra A K], Function.Injective (algebraMap A K) →
    ∃ j : ∀ a : Denominator I, Spec (.of (chart K a)) ⟶ Y,
      (∀ a, CategoryStruct.comp (j a) f = specAlg A _) ∧
      (∀ a, IsOpenImmersion (j a)) ∧
      ∀ y : Y, ∃ a, y ∈ Set.range (j a)

section
variable (hc : HasCharts I f)
include hc

lemma field_unique [PreirreducibleSpace Y]
    (hinj : Function.Injective (algebraMap A K))
    (g g' : Spec (.of K) ⟶ Y) (hg : CategoryStruct.comp g f = specAlg A K) (hg' : CategoryStruct.comp g' f = specAlg A K) :
    g = g' := by
  obtain ⟨j, hj, hop, hcov⟩ := hc K hinj
  obtain ⟨a, ha⟩ := hcov (g (IsLocalRing.closedPoint K))
  
  
  have hgdom : IsDominant g := by
    obtain ⟨φ, rfl⟩ := spec_factor _ (hj a) g hg ha
    have : IsDominant (j a) := ⟨(j a).opensRange.isOpen.dense (Set.range_nonempty _)⟩
    have : IsDominant (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
      dominant_spec_map _ (by rw [chart_ext hinj a φ]; exact Subtype.val_injective)
    infer_instance
  
  obtain ⟨b, hb'⟩ := hcov (g' (IsLocalRing.closedPoint K))
  obtain ⟨x, hb⟩ := g.denseRange.exists_mem_open (j b).opensRange.isOpen (Set.range_nonempty _)
  obtain rfl : x = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  obtain ⟨φ, rfl⟩ := spec_factor _ (hj b) g hg hb
  obtain ⟨φ', rfl⟩ := spec_factor _ (hj b) g' hg' hb'
  rw [chart_ext hinj b φ, chart_ext hinj b φ']

variable [IsDomain R]

lemma unique [PreirreducibleSpace Y] [IsSeparated f]
    (hinj : Function.Injective (algebraMap A R)) (g g' : Spec (.of R) ⟶ Y)
    (hg : CategoryStruct.comp g f = specAlg A R) (hg' : CategoryStruct.comp g' f = specAlg A R) :
    g = g' := by
  have hR := IsFractionRing.injective R (FractionRing R)
  have : IsDominant (specAlg R (FractionRing R)) := dominant_spec_map _ hR
  
  apply ext_of_isDominant_of_isSeparated f (hg.trans hg'.symm) (specAlg R (FractionRing R))
  have hcomp : CategoryStruct.comp (specAlg R (FractionRing R)) (specAlg A R) = specAlg A (FractionRing R) := by
    unfold specAlg
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  exact field_unique hc
    (by rw [IsScalarTower.algebraMap_eq A R _]; exact hR.comp hinj) _ _
    (by rw [Category.assoc, hg, hcomp]) (by rw [Category.assoc, hg', hcomp])

lemma exists_iff [IsLocalRing R] (hi : I ≠ ⊥) (hinj : Function.Injective (algebraMap A R)) :
    (∃ g : Spec (.of R) ⟶ Y, CategoryStruct.comp g f = specAlg A R) ↔
      (I.map (algebraMap A R)).IsPrincipal := by
  have hR := IsFractionRing.injective R (FractionRing R)
  have hK : Function.Injective (algebraMap A (FractionRing R)) := by
    rw [IsScalarTower.algebraMap_eq A R _]
    exact hR.comp hinj
  
  obtain ⟨j, hj, hop, hcov⟩ := hc (FractionRing R) hK
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨a, ha⟩ := hcov (g (IsLocalRing.closedPoint R))
    obtain ⟨φ, -⟩ := spec_factor _ (hj a) g hg ha
    exact principal_of_lift hK a φ
  · rintro hp
    obtain ⟨a, ha⟩ := exists_image_generator hi _ hinj hp
    obtain ⟨φ⟩ := exists_lift hK (IsScalarTower.toAlgHom A R _) hR a ha
    exact ⟨_, spec_over _ (hj a) φ⟩

lemma dominant [IsDomain A] (hi : I ≠ ⊥) : IsDominant f := by
  obtain ⟨g, hg⟩ := (exists_iff hc hi (IsFractionRing.injective A (FractionRing A))).mpr
    (by infer_instance)
  have : IsDominant (CategoryStruct.comp g f) := hg ▸ dominant_spec_map _ (IsFractionRing.injective _ _)
  exact IsDominant.of_comp g f

lemma reduced [IsDomain A] : _root_.AlgebraicGeometry.IsReduced Y := by
  obtain ⟨j, -, hop, hcov⟩ := hc (FractionRing A) (IsFractionRing.injective _ _)
  have (y : Y) : _root_.IsReduced (Y.presheaf.stalk y) := by
    obtain ⟨a, x, rfl⟩ := hcov y
    exact isReduced_of_injective _
      (asIso <| (j a).stalkMap x).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk _

lemma nonempty [IsDomain A] (hi : I ≠ ⊥) : Nonempty Y := by
  obtain ⟨j, -⟩ := hc (FractionRing A) (IsFractionRing.injective _ _)
  obtain ⟨a⟩ := exists_denominator hi
  exact Nonempty.map (j a) inferInstance

end

lemma exists_chart_immersion (hinj : Function.Injective (algebraMap A K)) (a : Denominator I) :
    ∃ j : Spec (.of (chart K a)) ⟶ affineBlowup I,
      CategoryStruct.comp j (affineBlowupToSpec I) = specAlg A _ ∧ IsOpenImmersion j ∧
      ∀ y : affineBlowup I, y ∈ Proj.basicOpen (reesGrade I) (reesGenerator I a.val) →
        y ∈ Set.range j := by
  have ha := map_denominator_ne_zero hinj a
  have hu (d : Submonoid.powers a.val.val) : IsUnit (algebraMap A K d.val) := by
    obtain ⟨_, n, rfl⟩ := d
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr ha).pow n
  let f : Localization.Away a.val.val →ₐ[A] K :=
    IsLocalization.liftAlgHom (f := Algebra.ofId A K) hu
  have hf : Function.Injective f := by
    apply (IsLocalization.lift_injective_iff hu).mpr
    intro x y
    constructor
    · intro h
      exact (f.commutes x).symm.trans ((congrArg f h).trans (f.commutes y))
    · intro h
      rw [hinj h]
  have hr (b : I) : f (baseFraction a.val.val 1 b.val) = ratio K a b := by
    change (IsLocalization.lift hu) (baseFraction a.val.val 1 b.val) = _
    rw [baseFraction, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
    change algebraMap A K b.val = algebraMap A K (a.val.val ^ 1) * ratio K a b
    rw [pow_one, ratio, mul_comm, div_mul_cancel₀ _ ha]
  have him : (blowupChartImage I a.val).map f = chart K a := by
    rw [blowupChartImage_eq_adjoin, ← Algebra.adjoin_image, ← Set.range_comp, chart]
    exact congrArg (fun g : I → K ↦ Algebra.adjoin A (Set.range g)) (funext hr)
  let F : blowupChart I a.val →+* chart K a :=
    (f.toRingHom.comp (blowupChartToLocalization I a.val)).codRestrict
      (chart K a).toSubring (fun x ↦ by rw [← him]; exact ⟨_, ⟨x, rfl⟩, rfl⟩)
  have hb : Function.Bijective F := by
    constructor
    · intro x y h
      exact blowupChartToLocalization_injective I a.val (hf (congrArg Subtype.val h))
    · rintro ⟨z, hz⟩
      rw [← him] at hz
      obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hz
      exact ⟨x, rfl⟩
  have hc (r : A) : F (blowupChartConstants I a.val r) = algebraMap A _ r := by
    apply Subtype.ext
    change f (blowupChartToLocalization I a.val (blowupChartConstants I a.val r)) = algebraMap A K r
    rw [blowupChartToLocalization_constants, f.commutes]
  have : IsIso (CommRingCat.ofHom F) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  refine ⟨CategoryStruct.comp (Spec.map (CommRingCat.ofHom F))
    (Proj.awayι (reesGrade I) _ (reesGenerator_mem I a.val) one_pos), ?_, inferInstance, ?_⟩
  · unfold specAlg
    rw [Category.assoc, affineBlowup_chart_structureMap, ← Spec.map_comp]
    exact congrArg Spec.map (ConcreteCategory.hom_ext _ _ hc)
  · intro y hy
    rw [← Proj.opensRange_awayι _ _ (reesGenerator_mem I a.val) one_pos] at hy
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨x, rfl⟩ := (Spec.map (CommRingCat.ofHom F)).homeomorph.surjective x
    exact ⟨x, rfl⟩

lemma hasCharts (I : Ideal A) : HasCharts I (affineBlowupToSpec I) := by
  intro K _ _ hinj
  choose j hj hop hcov using exists_chart_immersion (I := I) hinj
  refine ⟨j, hj, hop, fun y ↦ ?_⟩
  obtain ⟨a, ha, hy⟩ := exists_nonzero_chart I y
  exact ⟨⟨a, ha⟩, hcov ⟨a, ha⟩ y hy⟩

variable {B : Type u} [CommRing B] [Algebra A B]
  (ℬ : ℕ → Submodule A B) [GradedRing ℬ]

lemma irreducible_proj [IsDomain B] (h : Nonempty (Proj ℬ)) :
    IrreducibleSpace (Proj ℬ) := by
  change IrreducibleSpace (ProjectiveSpectrum ℬ)
  obtain ⟨p⟩ : Nonempty (ProjectiveSpectrum ℬ) := h
  let η : ProjectiveSpectrum ℬ :=
    ⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance,
      fun h ↦ p.not_irrelevant_le (h.trans bot_le)⟩
  have hη : closure {η} = ⊤ := eq_top_iff.mpr fun q _ ↦
    (ProjectiveSpectrum.le_iff_mem_closure _ _ _).mp
      ((ProjectiveSpectrum.as_ideal_le_as_ideal _ _ _).mp bot_le)
  rw [irreducibleSpace_def, ← hη]
  exact isIrreducible_singleton.closure

end Affine

theorem affine_lifting_and_properness {A : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] (I : Ideal A) (hi : I ≠ ⊥) :
    AffineLiftCriterion I (affineBlowupToSpec I) ∧ IsIntegral (affineBlowup I) ∧
      IsDominant (affineBlowupToSpec I) ∧ IsProper (affineBlowupToSpec I) := by
  have hc := Affine.hasCharts I
  have hir : IrreducibleSpace (affineBlowup I) :=
    Affine.irreducible_proj _ (Affine.nonempty hc hi)
  refine ⟨?_, (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨hir, Affine.reduced hc⟩, Affine.dominant hc hi, inferInstance⟩
  intro R _ _ _ g hg
  let := g.toAlgebra
  exact ⟨Affine.exists_iff hc hi hg, fun {_ _} ↦ Affine.unique hc hg _ _⟩

end OAI.AlgebraicGeometry.Blowup
end


-- === MODULE OAI.AlgebraicGeometry.Blowup.Gluing ===
section

section

universe u

namespace OAI.AlgebraicGeometry.Blowup

open _root_.AlgebraicGeometry CategoryTheory Limits

variable {X Y T : Scheme.{u}}

public abbrev LiftCondition (X : Scheme.{u}) := ∀ R : CommRingCat, (Spec R ⟶ X) → Prop

public def LiftCondition.restrict (P : LiftCondition X) (i : T ⟶ X) : LiftCondition T :=
  fun R g => P R (CategoryStruct.comp g i)

public structure LiftingModel (P : LiftCondition X) (f : Y ⟶ X) : Prop where
  integral : IsIntegral Y
  dominant : IsDominant f
  proper : IsProper f
  lifts {R : CommRingCat} [IsDomain R] [IsLocalRing R]
    (g : Spec R ⟶ X) [IsDominant g] : UniqueLiftWhen f g (P R g)

lemma dominant_of_open (i : T ⟶ X) [IsOpenImmersion i]
    [PreirreducibleSpace X] [Nonempty T] : IsDominant i :=
  ⟨i.opensRange.isOpen.dense (Set.range_nonempty _)⟩

lemma dominant_fromSpecStalk [IrreducibleSpace T] (t : T) : IsDominant (T.fromSpecStalk t) := by
  rw [isDominant_iff, DenseRange, Scheme.range_fromSpecStalk]
  intro x
  exact (genericPoint_specializes x).mem_closed isClosed_closure
    (subset_closure (genericPoint_specializes t))

namespace LiftingModel

variable {P : LiftCondition X} {f : Y ⟶ X}

lemma lift_unique (h : LiftingModel P f) [IsIntegral T] (g : T ⟶ X) [IsDominant g]
    {a b : T ⟶ Y} (ha : CategoryStruct.comp a f = g) (hb : CategoryStruct.comp b f = g) : a = b := by
  let t := genericPoint T
  have := dominant_fromSpecStalk t
  have := h.proper
  refine ext_of_isDominant_of_isSeparated f (ha.trans hb.symm) (T.fromSpecStalk t) ?_
  exact (h.lifts (CategoryStruct.comp (T.fromSpecStalk t) g)).unique
    (by rw [Category.assoc, ha]) (by rw [Category.assoc, hb])

private lemma lift_unique_open (h : LiftingModel P f) [IsIntegral T] (g : T ⟶ X)
    [IsDominant g] {U : Scheme.{u}} (i : U ⟶ T) [IsOpenImmersion i]
    {a b : U ⟶ Y} (ha : CategoryStruct.comp a f = CategoryStruct.comp i g) (hb : CategoryStruct.comp b f = CategoryStruct.comp i g) : a = b := by
  cases isEmpty_or_nonempty U with
  | inl _ => exact isInitialOfIsEmpty.hom_ext _ _
  | inr _ =>
    have := isIntegral_of_isOpenImmersion i
    have := dominant_of_open i
    exact h.lift_unique (CategoryStruct.comp i g) ha hb

lemma exists_lift (h : LiftingModel P f) [IsIntegral T] (g : T ⟶ X) [IsDominant g]
    (hg : ∀ t : T, P _ (CategoryStruct.comp (T.fromSpecStalk t) g)) :
    ∃ a : T ⟶ Y, CategoryStruct.comp a f = g := by
  have localLift (t : T) :
      ∃ U : T.Opens, t ∈ U ∧ ∃ a : U.toScheme ⟶ Y, CategoryStruct.comp a f = CategoryStruct.comp U.ι g := by
    have := dominant_fromSpecStalk t
    have := h.proper
    obtain ⟨φ, hφ⟩ := (h.lifts _).exists_iff.mpr (hg t)
    obtain ⟨U, ht, a, -, ha⟩ := spread_out_of_isGermInjective' g f φ hφ
    exact ⟨U, ht, a, ha⟩
  choose U hU a ha using localLift
  let 𝒰 := T.openCoverOfIsOpenCover U (by
    refine top_unique fun t _ => ?_
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨t, hU t⟩)
  obtain ⟨a, ha⟩ : ∃ a : ∀ i, 𝒰.X i ⟶ Y, ∀ i, CategoryStruct.comp (a i) f = CategoryStruct.comp (𝒰.f i) g :=
    ⟨a, ha⟩
  have compatible (i j : 𝒰.I₀) :
      CategoryStruct.comp (pullback.fst (𝒰.f i) (𝒰.f j)) (a i) = CategoryStruct.comp (pullback.snd (𝒰.f i) (𝒰.f j)) (a j) := by
    apply h.lift_unique_open g (CategoryStruct.comp (pullback.fst _ _) (𝒰.f i))
    · rw [Category.assoc, ha, Category.assoc]
    · rw [Category.assoc, ha, pullback.condition, Category.assoc]
  refine ⟨𝒰.glueMorphisms a compatible, 𝒰.hom_ext _ _ fun i => ?_⟩
  rw [← Category.assoc, 𝒰.ι_glueMorphisms, ha]

private lemma exists_hom {g : T ⟶ X} (hg : LiftingModel P g) (hf : LiftingModel P f) :
    ∃ a : T ⟶ Y, CategoryStruct.comp a f = g := by
  have := hg.integral
  have := hg.dominant
  apply hf.exists_lift
  intro t
  have := dominant_fromSpecStalk t
  exact (hg.lifts _).exists_iff.mp ⟨T.fromSpecStalk t, rfl⟩

lemma exists_iso {g : T ⟶ X} (hg : LiftingModel P g) (hf : LiftingModel P f) :
    ∃ e : T ≅ Y, CategoryStruct.comp e.hom f = g := by
  obtain ⟨a, ha⟩ := hg.exists_hom hf
  obtain ⟨b, hb⟩ := hf.exists_hom hg
  have := hg.integral
  have := hg.dominant
  have := hf.integral
  have := hf.dominant
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · exact hg.lift_unique g (by rw [Category.assoc, hb, ha]) (Category.id_comp g)
  · exact hf.lift_unique f (by rw [Category.assoc, ha, hb]) (Category.id_comp f)

private lemma liftIff_pullback {V W : Scheme.{u}}
    {i : V ⟶ X} {j : W ⟶ Y} {f' : W ⟶ V} (sq : IsPullback j f' f i)
    (g : T ⟶ V) (p : Prop) :
    UniqueLiftWhen f' g p ↔ UniqueLiftWhen f (CategoryStruct.comp g i) p := by
  have push a (ha : CategoryStruct.comp a f' = g) : CategoryStruct.comp (CategoryStruct.comp a j) f = CategoryStruct.comp g i := by
    rw [Category.assoc, sq.w, ← Category.assoc, ha]
  have hex : (∃ a, CategoryStruct.comp a f' = g) ↔ ∃ b, CategoryStruct.comp b f = CategoryStruct.comp g i :=
    ⟨fun ⟨a, ha⟩ => ⟨_, push a ha⟩, fun ⟨b, hb⟩ => ⟨_, sq.lift_snd b g hb⟩⟩
  constructor
  · intro h
    refine ⟨hex.symm.trans h.exists_iff, ?_⟩
    intro a b ha hb
    obtain ⟨a', rfl, ha'⟩ := sq.exists_lift a g ha
    obtain ⟨b', rfl, hb'⟩ := sq.exists_lift b g hb
    rw [h.unique ha' hb']
  · intro h
    refine ⟨hex.trans h.exists_iff, ?_⟩
    intro a b ha hb
    exact sq.hom_ext (h.unique (push a ha) (push b hb)) (ha.trans hb.symm)

section Restrict

variable {V W : Scheme.{u}} {i : V ⟶ X} [IsOpenImmersion i] [IsDominant i]
  {j : W ⟶ Y} {f' : W ⟶ V}

lemma restrict (h : LiftingModel P f) (sq : IsPullback j f' f i) :
    LiftingModel (P.restrict i) f' := by
  have := h.integral
  have : IsOpenImmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
  have hd : IsDominant f' := IsZariskiLocalAtTarget.of_isPullback sq h.dominant
  have : Nonempty X := ⟨f (genericPoint Y)⟩
  have : Nonempty V := i.denseRange.nonempty
  have : Nonempty W := f'.denseRange.nonempty
  refine ⟨isIntegral_of_isOpenImmersion j, hd, ?_, ?_⟩
  · exact IsZariskiLocalAtTarget.of_isPullback sq h.proper
  · intro R _ _ g _
    exact (liftIff_pullback sq g _).mpr (h.lifts _)

lemma exists_isPullback (h : LiftingModel P f) (h' : LiftingModel (P.restrict i) f') :
    ∃ j : W ⟶ Y, IsPullback j f' f i := by
  obtain ⟨e, he⟩ := h'.exists_iso (h.restrict (IsPullback.of_hasPullback f i))
  refine ⟨CategoryStruct.comp e.hom (pullback.fst f i), IsPullback.of_iso_pullback ?_ e rfl he⟩
  exact ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, he]⟩

end Restrict

private lemma integral_cover (𝒰 : Y.OpenCover) (h : ∀ i, IsIntegral (𝒰.X i))
    (y : Y) (hy : ∀ i, y ∈ (𝒰.f i).opensRange) : IsIntegral Y := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨?_, IsReduced.of_openCover Y 𝒰⟩
  suffices PreirreducibleSpace Y from .mk ⟨y⟩
  refine PreirreducibleSpace.of_isOpenCover ?_ 𝒰.iSup_opensRange ?_
  · intro i j _ hd
    have hmem : y ∈ (𝒰.f i).opensRange ⊓ (𝒰.f j).opensRange := ⟨hy i, hy j⟩
    rw [hd.eq_bot] at hmem
    exact hmem
  · intro i
    have : Nonempty (𝒰.f i).opensRange.toScheme := ⟨⟨y, hy i⟩⟩
    have := isIntegral_of_isOpenImmersion (𝒰.f i).isoOpensRange.inv
    exact inferInstanceAs (PreirreducibleSpace (𝒰.f i).opensRange.toScheme)

lemma factor_local {R : CommRingCat} [IsLocalRing R] (g : Spec R ⟶ X)
    (i : T ⟶ X) [IsOpenImmersion i]
    (hi : g (IsLocalRing.closedPoint R) ∈ i.opensRange) :
    ∃ g' : Spec R ⟶ T, CategoryStruct.comp g' i = g := by
  refine ⟨_, IsOpenImmersion.lift_fac _ _ ?_⟩
  rintro _ ⟨x, rfl⟩
  have h : x ⤳ IsLocalRing.closedPoint R := IsLocalRing.specializes_closedPoint x
  exact (h.map g.continuous).mem_open i.opensRange.isOpen hi

lemma of_openCover [IsIntegral X] (𝒰 : X.OpenCover)
    (h : ∀ i, LiftingModel (P.restrict (𝒰.f i)) (pullback.snd f (𝒰.f i))) :
    LiftingModel P f := by
  have hd : IsDominant f := IsZariskiLocalAtTarget.of_openCover 𝒰 fun i => (h i).dominant
  have hp : IsProper f := IsZariskiLocalAtTarget.of_openCover 𝒰 fun i => (h i).proper
  refine ⟨?_, hd, hp, ?_⟩
  · have := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
    obtain ⟨y, hy⟩ := f.surjective (genericPoint X)
    refine integral_cover (𝒰.pullback₁ f) (fun i => (h i).integral) y fun i => ?_
    change y ∈ Set.range (pullback.fst f (𝒰.f i))
    rw [Scheme.Pullback.range_fst, Set.mem_preimage, hy]
    have := (h i).integral
    have : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
    let z := pullback.snd f (𝒰.f i) (genericPoint _)
    exact (genericPoint_specializes (𝒰.f i z)).mem_open (𝒰.f i).opensRange.isOpen ⟨z, rfl⟩
  · intro R _ _ g hg
    obtain ⟨i, hi⟩ := 𝒰.exists_eq (g (IsLocalRing.closedPoint R))
    obtain ⟨g', rfl⟩ := factor_local g (𝒰.f i) hi
    have := IsDominant.of_comp_of_isOpenImmersion g' (𝒰.f i)
    exact (liftIff_pullback (.of_hasPullback _ _) g' _).mp ((h i).lifts g')

private lemma transport (h : LiftingModel P f) {g : T ⟶ X} (a : T ⟶ Y) (haIso : IsIso a)
    (ha : CategoryStruct.comp a f = g) : LiftingModel P g := by
  have sq : IsPullback a g f (𝟙 X) :=
    .of_horiz_isIso ⟨by rw [ha, Category.comp_id]⟩
  have hP : P.restrict (𝟙 X) = P := by
    funext R g
    exact congrArg (P R) (Category.comp_id g)
  exact hP ▸ h.restrict sq

private lemma of_gluing [IsIntegral X] (𝒰 : X.OpenCover)
    [Category 𝒰.I₀] [𝒰.LocallyDirected] [Small.{u} 𝒰.I₀] [Quiver.IsThin 𝒰.I₀]
    (d : 𝒰.RelativeGluingData)
    (h : ∀ i, LiftingModel (P.restrict (𝒰.f i)) (d.natTrans.app i)) :
    LiftingModel P d.toBase := by
  refine of_openCover 𝒰 fun i => ?_
  have sq := (d.isPullback_natTrans_ι_toBase i).flip
  exact (h i).transport sq.isoPullback.inv sq.isoPullback.isIso_inv sq.isoPullback_inv_snd

lemma glue [IsIntegral X] (𝒰 : X.OpenCover)
    [Category 𝒰.I₀] [𝒰.LocallyDirected] [Small.{u} 𝒰.I₀] [Quiver.IsThin 𝒰.I₀]
    (h : ∀ i, ∃ (Y : Scheme.{u}) (f : Y ⟶ 𝒰.X i), LiftingModel (P.restrict (𝒰.f i)) f) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X), LiftingModel P f := by
  choose Y f hf using h
  have hint i := (hf i).integral
  have hdom i := (hf i).dominant
  have transDom (i j) (a : i ⟶ j) : IsDominant (𝒰.trans a) := by
    have : Nonempty (𝒰.X i) := ⟨f i (genericPoint _)⟩
    have : IsDominant (CategoryStruct.comp (𝒰.trans a) (𝒰.f j)) := by
      rw [𝒰.trans_map]
      exact dominant_of_open _
    exact IsDominant.of_comp_of_isOpenImmersion _ (𝒰.f j)
  
  have hex (i j) (a : i ⟶ j) :
      ∃ b, IsPullback b (f i) (f j) (𝒰.trans a) := by
    have eq : (P.restrict (𝒰.f j)).restrict (𝒰.trans a) = P.restrict (𝒰.f i) := by
      funext R g
      change P R (CategoryStruct.comp (CategoryStruct.comp g _) _) = P R _
      rw [Category.assoc, 𝒰.trans_map]
    exact (hf j).exists_isPullback (by rw [eq]; exact hf i)
  choose b hb using hex
  
  let F : 𝒰.I₀ ⥤ Scheme.{u} := {
    obj := Y
    map := fun {i j} a => b i j a
    map_id i := by
      apply (hf i).lift_unique _ (hb i i _).w
      rw [Category.id_comp, 𝒰.trans_id, Category.comp_id]
    map_comp {i j k} a a' := by
      apply (hf k).lift_unique _ (hb i k _).w
      rw [𝒰.trans_comp]
      exact ((hb i j a).paste_horiz (hb j k a')).w
  }
  let d : 𝒰.RelativeGluingData := {
    functor := F
    natTrans := {
      app := f
      naturality i j a := (hb i j a).w
    }
    equifibered := fun {i j} a => hb i j a
  }
  exact ⟨_, _, of_gluing 𝒰 d hf⟩

lemma glue_affine [IsIntegral X]
    (h : ∀ U : X.affineOpens, (U.val : Set X).Nonempty →
      ∃ (Y : Scheme.{u}) (f : Y ⟶ Spec Γ(X, U)),
        LiftingModel (P.restrict (IsAffineOpen.fromSpec U.property)) f) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X), LiftingModel P f := by
  have basis := X.isBasis_affineOpens
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd] at basis
  
  let 𝒰 : X.OpenCover := {
    I₀ := {U : X.affineOpens // (U.val : Set X).Nonempty}
    X i := Spec Γ(X, i.val)
    f i := IsAffineOpen.fromSpec i.val.property
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun x => ?_, fun i => IsAffineOpen.isOpenImmersion_fromSpec i.val.property⟩
      obtain ⟨U, hU, hx, -⟩ := basis (TopologicalSpace.Opens.mem_top x)
      refine ⟨⟨⟨U, hU⟩, x, hx⟩, ?_⟩
      exact (IsAffineOpen.range_fromSpec hU).ge hx
  }
  have (i : 𝒰.I₀) : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
  let : Preorder 𝒰.I₀ := Preorder.lift (fun i => (𝒰.f i).opensRange)
  let : 𝒰.LocallyDirected := .ofIsBasisOpensRange (fun {_ _} => Iff.rfl) (by
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro V x hx
    obtain ⟨U, hU, hxU, hUV⟩ := basis hx
    exact ⟨U, ⟨⟨⟨U, hU⟩, x, hxU⟩, IsAffineOpen.opensRange_fromSpec hU⟩, hxU, hUV⟩)
  exact glue 𝒰 fun i => h i.val i.property

end LiftingModel

end OAI.AlgebraicGeometry.Blowup
end


-- === MODULE OAI.AlgebraicGeometry.Blowup.Existence ===
section

universe u

namespace OAI.AlgebraicGeometry.Blowup

open _root_.AlgebraicGeometry CategoryTheory Limits

variable {X Y : Scheme.{u}} {I : X.IdealSheafData} {f : Y ⟶ X}

private noncomputable abbrev chartInclusion (U : X.affineOpens) : Spec Γ(X, U) ⟶ X :=
  IsAffineOpen.fromSpec U.property

local instance (U : X.affineOpens) : IsOpenImmersion (chartInclusion U) :=
  U.property.isOpenImmersion_fromSpec

private def principalPullback (I : X.IdealSheafData) : LiftCondition X := fun R g =>
  ∃ (U : X.affineOpens) (φ : Γ(X, U) ⟶ R),
    CategoryStruct.comp (Spec.map φ) (chartInclusion U) = g ∧ ((I.ideal U).map φ.hom).IsPrincipal

section Local

variable {R : CommRingCat}

private lemma agree {U V : X.affineOpens} (h : U ≤ V)
    (φ : Γ(X, U) ⟶ R) (ψ : Γ(X, V) ⟶ R)
    (eq : CategoryStruct.comp (Spec.map φ) (chartInclusion U) = CategoryStruct.comp (Spec.map ψ) (chartInclusion V)) :
    (I.ideal U).map φ.hom = (I.ideal V).map ψ.hom := by
  let r : Γ(X, V) ⟶ Γ(X, U) := X.presheaf.map (homOfLE h).op
  have : CategoryStruct.comp r φ = ψ := by
    apply Spec.map_injective
    have e : CategoryStruct.comp (Spec.map r) (chartInclusion V) = chartInclusion U := IsAffineOpen.map_fromSpec ..
    rw [← cancel_mono (chartInclusion V), Spec.map_comp, Category.assoc, e, eq]
  rw [← I.map_ideal h, Ideal.map_map, ← this]
  rfl

variable [IsLocalRing R]

private lemma factor (g : Spec R ⟶ X) (V : X.Opens)
    (hV : g (IsLocalRing.closedPoint R) ∈ V) :
    ∃ (U : X.affineOpens) (φ : Γ(X, U) ⟶ R),
      U.val ≤ V ∧ CategoryStruct.comp (Spec.map φ) (chartInclusion U) = g := by
  obtain ⟨U, hU, hx, hUV⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hV
  change IsAffineOpen U at hU
  obtain ⟨g', hg'⟩ := LiftingModel.factor_local g (IsAffineOpen.fromSpec hU)
    (by rw [IsAffineOpen.opensRange_fromSpec]; exact hx)
  exact ⟨⟨U, hU⟩, Spec.preimage g', hUV, by rw [Spec.map_preimage]; exact hg'⟩

private lemma lands (U : X.affineOpens) (φ : Γ(X, U) ⟶ R) :
    (CategoryStruct.comp (Spec.map φ) (chartInclusion U)) (IsLocalRing.closedPoint R) ∈ U.val := by
  have : (CategoryStruct.comp (Spec.map φ) (chartInclusion U)) (IsLocalRing.closedPoint R) ∈ (chartInclusion U).opensRange :=
    ⟨Spec.map φ (IsLocalRing.closedPoint R), rfl⟩
  have hr : (chartInclusion U).opensRange = U.val := IsAffineOpen.opensRange_fromSpec _
  rw [hr] at this
  exact this

private lemma principalPullback_iff (U : X.affineOpens) (φ : Γ(X, U) ⟶ R) :
    principalPullback I R (CategoryStruct.comp (Spec.map φ) (chartInclusion U)) ↔ ((I.ideal U).map φ.hom).IsPrincipal := by
  refine ⟨?_, fun h => ⟨U, φ, rfl, h⟩⟩
  rintro ⟨V, ψ, eq, hp⟩
  obtain ⟨W, χ, hW, e⟩ := factor (CategoryStruct.comp (Spec.map φ) (chartInclusion U)) (U.val ⊓ V.val)
    ⟨lands .., eq ▸ lands V ψ⟩
  rw [← agree (le_inf_iff.mp hW).1 χ φ e, agree (le_inf_iff.mp hW).2 χ ψ (e.trans eq.symm)]
  exact hp

private lemma principalPullback_of_mem (g : Spec R ⟶ X)
    (h : g (IsLocalRing.closedPoint R) ∈ I.support.compl) : principalPullback I R g := by
  obtain ⟨U, φ, hU, eq⟩ := factor g _ h
  have he : I.ideal U = ⊤ := by
    apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
    refine (Set.image_eq_empty (f := chartInclusion U)).mp ?_
    refine ((IsAffineOpen.fromSpec_image_zeroLocus U.property _).trans
      (I.coe_support_inter U).symm).trans ?_
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => hU hx.2 hx.1
  refine ⟨U, φ, eq, ?_⟩
  rw [he, Ideal.map_top]
  infer_instance

end Local

private lemma dominant_spec_iff {A B : CommRingCat} [IsDomain A] (φ : A ⟶ B) :
    IsDominant (Spec.map φ) ↔ Function.Injective φ.hom := by
  rw [isDominant_iff]
  change DenseRange (PrimeSpectrum.comap φ.hom) ↔ _
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, nilradical_eq_zero,
    nonpos_iff_eq_zero, RingHom.injective_iff_ker_eq_bot]
  rfl

variable [IsIntegral X]

private lemma dense_compl (hI : I ≠ ⊥) : Dense (I.support.compl : Set X) := by
  have hs : I.support ≠ ⊤ := mt Scheme.IdealSheafData.support_eq_top_iff.mp hI
  have hs' : (I.support : Set X) ≠ Set.univ := fun h => hs (SetLike.ext' h)
  exact I.support.compl.isOpen.dense (Set.nonempty_compl.mpr hs')

private lemma ideal_ne (hI : I ≠ ⊥) (U : X.affineOpens) (hU : (U.val : Set X).Nonempty) :
    I.ideal U ≠ ⊥ := by
  obtain ⟨x, hxU, hx⟩ := (dense_compl hI).inter_open_nonempty U.val U.val.isOpen hU
  intro he
  apply hx
  apply (Scheme.IdealSheafData.mem_support_iff_of_mem hxU).mpr
  simp [he]

private lemma dominant_chartInclusion (U : X.affineOpens) (hU : (U.val : Set X).Nonempty) :
    IsDominant (chartInclusion U) := by
  rw [isDominant_iff, DenseRange]
  have hr : Set.range (chartInclusion U) = (U.val : Set X) := IsAffineOpen.range_fromSpec _
  rw [hr]
  exact U.val.isOpen.dense hU

private lemma affine_model [IsLocallyNoetherian X]
    (hI : I ≠ ⊥) (U : X.affineOpens) (hU : (U.val : Set X).Nonempty) :
    LiftingModel ((principalPullback I).restrict (chartInclusion U)) (affineBlowupToSpec (I.ideal U)) := by
  have : Nonempty U.val := hU.to_subtype
  have : IsDomain Γ(X, U) := IsIntegral.component_integral U.val
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨up, hint, hd, hp⟩ := affine_lifting_and_properness _ (ideal_ne hI U hU)
  refine ⟨hint, hd, hp, ?_⟩
  intro R _ _ g hg
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = g := ⟨_, Spec.map_preimage g⟩
  change UniqueLiftWhen _ _ (principalPullback I R (CategoryStruct.comp (Spec.map φ) (chartInclusion U)))
  rw [principalPullback_iff]
  exact up φ.hom ((dominant_spec_iff φ).mp hg)

private lemma localLiftCriterion (h : LiftingModel (principalPullback I) f) : LocalLiftCriterion I f := by
  intro U hU R _ _ _ g hg
  have : Nonempty U.val := hU.to_subtype
  have : IsDomain Γ(X, U) := IsIntegral.component_integral U.val
  let φ := CommRingCat.ofHom g
  have : IsDominant (Spec.map φ) := (dominant_spec_iff φ).mpr hg
  have := dominant_chartInclusion U hU
  have hl := h.lifts (CategoryStruct.comp (Spec.map φ) (chartInclusion U))
  rw [principalPullback_iff] at hl
  exact hl

private lemma iso_away (hI : I ≠ ⊥) (h : LiftingModel (principalPullback I) f) :
    IsIso (f ∣_ I.support.compl) := by
  let V : X.Opens := I.support.compl
  have : Nonempty V.toScheme := (dense_compl hI).nonempty.to_subtype
  have := dominant_of_open V.ι
  have m : LiftingModel ((principalPullback I).restrict V.ι) (𝟙 V.toScheme) := by
    refine ⟨isIntegral_of_isOpenImmersion V.ι, inferInstance, inferInstance, ?_⟩
    intro R _ _ g _
    refine ⟨⟨fun _ => ?_, fun _ => ⟨g, Category.comp_id g⟩⟩,
      fun ha hb => (cancel_mono _).mp (ha.trans hb.symm)⟩
    apply principalPullback_of_mem
    exact (g _).property
  obtain ⟨e, he⟩ := (h.restrict (isPullback_morphismRestrict f V).flip).exists_iso m
  rw [Category.comp_id] at he
  change IsIso (f ∣_ V)
  rw [← he]
  infer_instance

theorem exists_blowup [IsLocallyNoetherian X] (I : X.IdealSheafData) (hI : I ≠ ⊥) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsProperModel I f := by
  obtain ⟨Y, f, h⟩ := LiftingModel.glue_affine fun U hU => ⟨_, _, affine_model hI U hU⟩
  have := h.integral
  have := h.dominant
  refine ⟨Y, f, ?_, localLiftCriterion h, h.integral, h.dominant, h.proper,
    dense_compl hI, ?_, iso_away hI h⟩
  · intro U hU
    have := dominant_chartInclusion U hU
    have : IsOpenImmersion U.property.fromSpec := U.property.isOpenImmersion_fromSpec
    exact h.exists_isPullback (affine_model hI U hU)
  · apply (f ⁻¹ᵁ I.support.compl).isOpen.dense
    exact f.denseRange.exists_mem_open I.support.compl.isOpen (dense_compl hI).nonempty

end OAI.AlgebraicGeometry.Blowup
end


-- === MODULE OAI.RingTheory.CommonField.Domination ===
section

section

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

public structure UnitIn (R : Subalgebra k K) (x : K) : Prop where
  mem : x ∈ R
  inv_mem : x⁻¹ ∈ R
  ne_zero : x ≠ 0

public structure DominatedBy (R S : Subalgebra k K) : Prop where
  le : R ≤ S
  reflects_units : ∀ x ∈ R, UnitIn S x → UnitIn R x

public structure LocalizationOf (A R : Subalgebra k K) : Prop where
  le : A ≤ R
  exists_denominator : ∀ x ∈ R, ∃ d ∈ A, UnitIn R d ∧ d * x ∈ A

public structure PreservesLocalizations (A B : Subalgebra k K) : Prop where
  le : A ≤ B
  localization : ∀ (R : Subalgebra k K) [IsLocalRing R], LocalizationOf B R → LocalizationOf A R

variable {A B R S T : Subalgebra k K} {x y : K}

namespace UnitIn

lemma one (R : Subalgebra k K) : UnitIn R 1 :=
  ⟨one_mem _, by rw [inv_one]; exact one_mem _, one_ne_zero⟩

lemma mul (hx : UnitIn R x) (hy : UnitIn R y) : UnitIn R (x * y) :=
  ⟨mul_mem hx.mem hy.mem, by rw [mul_inv_rev]; exact mul_mem hy.inv_mem hx.inv_mem,
    mul_ne_zero hx.ne_zero hy.ne_zero⟩

lemma inv (hx : UnitIn R x) : UnitIn R x⁻¹ :=
  ⟨hx.inv_mem, by rw [inv_inv]; exact hx.mem, inv_ne_zero hx.ne_zero⟩

lemma div (hx : UnitIn R x) (hy : UnitIn R y) : UnitIn R (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

lemma pow (hx : UnitIn R x) (n : ℕ) : UnitIn R (x ^ n) :=
  ⟨pow_mem hx.mem _, by rw [← inv_pow]; exact pow_mem hx.inv_mem _, pow_ne_zero _ hx.ne_zero⟩

lemma mono (hx : UnitIn R x) (h : R ≤ S) : UnitIn S x :=
  ⟨h hx.mem, h hx.inv_mem, hx.ne_zero⟩

lemma mul_mem_iff (hx : UnitIn R x) : x * y ∈ R ↔ y ∈ R :=
  ⟨fun h ↦ by rw [← inv_mul_cancel_left₀ hx.ne_zero y]; exact mul_mem hx.inv_mem h, mul_mem hx.mem⟩

lemma isUnit (hx : UnitIn R x) : IsUnit (⟨x, hx.mem⟩ : R) :=
  isUnit_iff_exists_inv.mpr ⟨⟨_, hx.inv_mem⟩, Subtype.ext (mul_inv_cancel₀ hx.ne_zero)⟩

lemma coe_iff {x : R} : UnitIn R (x : K) ↔ IsUnit x := by
  refine ⟨fun h ↦ h.isUnit, fun h ↦ ?_⟩
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
  refine ⟨x.prop, ?_, fun hx ↦ h.ne_zero (Subtype.ext hx)⟩
  rw [inv_eq_of_mul_eq_one_right (show (x : K) * y = 1 from congrArg Subtype.val hy)]
  exact y.prop

end UnitIn

namespace DominatedBy

lemma refl (R : Subalgebra k K) : DominatedBy R R :=
  ⟨le_rfl, fun _ _ ↦ id⟩

lemma trans (h : DominatedBy R S) (g : DominatedBy S T) : DominatedBy R T :=
  ⟨h.le.trans g.le, fun x hx hu ↦ h.reflects_units x hx (g.reflects_units x (h.le hx) hu)⟩

lemma isLocalHom (h : DominatedBy R S) : IsLocalHom (Subalgebra.inclusion h.le) := by
  constructor
  intro x hx
  exact UnitIn.coe_iff.mp (h.reflects_units x x.prop (UnitIn.coe_iff.mpr hx))

lemma of_isLocalHom (h : R ≤ S) (h' : IsLocalHom (Subalgebra.inclusion h)) :
    DominatedBy R S := by
  refine ⟨h, fun x hx hu ↦ UnitIn.coe_iff.mpr
    (IsUnit.of_map (Subalgebra.inclusion h) (⟨x, hx⟩ : R) ?_)⟩
  exact UnitIn.coe_iff.mp hu

end DominatedBy

lemma local_of_algHom {P Q : Type*} [CommRing P] [CommRing Q]
    [Algebra k P] [Algebra k Q] [Nontrivial P] [IsLocalRing Q]
    (f : P →ₐ[k] Q) (hf : IsLocalHom f) :
    IsLocalRing P := by
  constructor
  intro a b hab
  rw [← isUnit_map_iff f, ← isUnit_map_iff f b]
  exact IsLocalRing.isUnit_or_isUnit_of_add_one (by rw [← map_add, hab, map_one])

lemma DominatedBy.isLocalRing (h : DominatedBy R S) [IsLocalRing S] : IsLocalRing R :=
  local_of_algHom _ h.isLocalHom

namespace LocalizationOf

lemma refl (A : Subalgebra k K) : LocalizationOf A A :=
  ⟨le_rfl, fun _ hx ↦ ⟨1, one_mem _, UnitIn.one _, mul_mem (one_mem _) hx⟩⟩

lemma trans (h : LocalizationOf A B) (g : LocalizationOf B R) : LocalizationOf A R := by
  refine ⟨h.le.trans g.le, fun x hx ↦ ?_⟩
  obtain ⟨d, hd, hdu, hdx⟩ := g.exists_denominator x hx
  obtain ⟨a, ha, hau, had⟩ := h.exists_denominator _ hd
  obtain ⟨b, hb, hbu, hbdx⟩ := h.exists_denominator _ hdx
  refine ⟨b * (a * d), mul_mem hb had, (hbu.mono g.le).mul ((hau.mono g.le).mul hdu), ?_⟩
  rw [mul_left_comm b a d, mul_assoc, mul_assoc]
  exact mul_mem ha hbdx

lemma mono_left (h : LocalizationOf A R) (hAB : A ≤ B) (hBR : B ≤ R) : LocalizationOf B R := by
  refine ⟨hBR, fun x hx ↦ ?_⟩
  obtain ⟨d, hd, hdu, hdx⟩ := h.exists_denominator x hx
  exact ⟨d, hAB hd, hdu, hAB hdx⟩

lemma le_of_units (h : LocalizationOf A R) (hAS : A ≤ S)
    (hunit : ∀ d ∈ A, UnitIn R d → UnitIn S d) : R ≤ S := by
  intro x hx
  obtain ⟨d, hd, hdu, hdx⟩ := h.exists_denominator x hx
  exact (hunit d hd hdu).mul_mem_iff.mp (hAS hdx)

lemma minimal (h : LocalizationOf A R) (hAS : A ≤ S) (hSR : DominatedBy S R) : R ≤ S :=
  h.le_of_units hAS (fun x hx ↦ hSR.reflects_units x (hAS hx))

lemma preservesLocalizations (h : LocalizationOf A B) : PreservesLocalizations A B :=
  ⟨h.le, fun _ _ g ↦ h.trans g⟩

end LocalizationOf

lemma PreservesLocalizations.refl (A : Subalgebra k K) : PreservesLocalizations A A :=
  (LocalizationOf.refl A).preservesLocalizations

lemma PreservesLocalizations.trans (h : PreservesLocalizations A B)
    (g : PreservesLocalizations B R) : PreservesLocalizations A R :=
  ⟨h.le.trans g.le, fun S _ hS ↦ h.localization S (g.localization S hS)⟩

section Extension

variable {L : Type*} [Field L] [Algebra k L]
variable {C D : Subalgebra k L}

lemma unitIn_comap (f : K →ₐ[k] L) : UnitIn (C.comap f) x ↔ UnitIn C (f x) := by
  constructor
  · rintro ⟨h, hi, h0⟩
    exact ⟨h, (map_inv₀ f x) ▸ hi, (map_ne_zero f).mpr h0⟩
  · rintro ⟨h, hi, h0⟩
    exact ⟨h, show f x⁻¹ ∈ C from (map_inv₀ f x).symm ▸ hi,
      fun hx ↦ h0 (by rw [hx, map_zero])⟩

lemma DominatedBy.comap (h : DominatedBy C D) (f : K →ₐ[k] L) :
    DominatedBy (C.comap f) (D.comap f) :=
  ⟨fun _ hx ↦ h.le hx, fun x hx hu ↦
    (unitIn_comap f).mpr (h.reflects_units (f x) hx ((unitIn_comap f).mp hu))⟩

public def comapHom (f : K →ₐ[k] L) (C : Subalgebra k L) : C.comap f →ₐ[k] C :=
  (f.comp (C.comap f).val).codRestrict _ (fun x ↦ x.prop)

lemma coe_comapHom (f : K →ₐ[k] L) (x : C.comap f) :
    (comapHom f C x : L) = f x := rfl

lemma comapHom_isLocalHom (f : K →ₐ[k] L) (C : Subalgebra k L) :
    IsLocalHom (comapHom f C) :=
  ⟨fun _ hx ↦ UnitIn.coe_iff.mp ((unitIn_comap f).mpr (UnitIn.coe_iff.mpr hx))⟩

lemma isLocalRing_comap (f : K →ₐ[k] L) (C : Subalgebra k L) [IsLocalRing C] :
    IsLocalRing (C.comap f) :=
  local_of_algHom _ (comapHom_isLocalHom f C)

lemma UnitIn.map (hx : UnitIn A x) (f : K →ₐ[k] L) (h : A ≤ C.comap f) :
    UnitIn C (f x) :=
  (unitIn_comap f).mp (hx.mono h)

end Extension

end OAI.RingTheory.CommonField
end


-- === MODULE OAI.RingTheory.CommonField.Localization ===
section

section

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {A B R S : Subalgebra k K} {x : K}

public abbrev inclusionAlgebra (h : A ≤ R) : Algebra A R :=
  (Subalgebra.inclusion h).toRingHom.toAlgebra

lemma inclusionAlgebra_tower (h : A ≤ R) :
    letI := inclusionAlgebra h
    IsScalarTower k A R :=
  letI := inclusionAlgebra h
  IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)

lemma inclusionAlgebra_tower_right (h : A ≤ R) :
    letI := inclusionAlgebra h
    IsScalarTower A R K :=
  letI := inclusionAlgebra h
  IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)

public def localizationUnits (h : A ≤ R) : Submonoid A :=
  (IsUnit.submonoid R).comap (Subalgebra.inclusion h)

lemma mem_localizationUnits {x : A} (h : A ≤ R) :
    x ∈ localizationUnits h ↔ UnitIn R (x : K) :=
  (UnitIn.coe_iff (x := Subalgebra.inclusion h x)).symm

lemma isLocalization_inclusion (h : A ≤ R) (M : Submonoid A)
    (hunit : ∀ d ∈ M, UnitIn R (d : K))
    (hden : ∀ x ∈ R, ∃ d ∈ M, (d : K) * x ∈ A) :
    letI := inclusionAlgebra h
    IsLocalization M R := by
  let := inclusionAlgebra h
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · intro d
    exact UnitIn.coe_iff.mp (hunit _ d.prop)
  · intro x
    obtain ⟨d, hd, hdx⟩ := hden x x.prop
    exact ⟨(⟨_, hdx⟩, ⟨d, hd⟩), Subtype.ext (mul_comm (x : K) d)⟩
  · intro x y hxy
    have e : x = y := Subtype.ext (congrArg (fun z : R ↦ (z : K)) hxy)
    exact ⟨1, by rw [e]⟩

lemma LocalizationOf.isLocalization (h : LocalizationOf A R) :
    letI := inclusionAlgebra h.le
    IsLocalization (localizationUnits h.le) R := by
  refine isLocalization_inclusion h.le _ (fun d hd ↦ (mem_localizationUnits _).mp hd) ?_
  intro x hx
  obtain ⟨d, hd, hdu, hdx⟩ := h.exists_denominator x hx
  exact ⟨⟨d, hd⟩, (mem_localizationUnits _).mpr hdu, hdx⟩

lemma LocalizationOf.essFiniteType [Algebra.EssFiniteType k A] (h : LocalizationOf A R) :
    Algebra.EssFiniteType k R := by
  let := inclusionAlgebra h.le
  have := inclusionAlgebra_tower h.le
  have := h.isLocalization
  have := Algebra.EssFiniteType.of_isLocalization R (localizationUnits h.le)
  exact Algebra.EssFiniteType.comp k A R

lemma LocalizationOf.of_isLocalization (h : A ≤ R) (M : Submonoid A)
    (hM : letI := inclusionAlgebra h; IsLocalization M R) : LocalizationOf A R := by
  let := inclusionAlgebra h
  refine ⟨h, fun x hx ↦ ?_⟩
  obtain ⟨⟨a, d⟩, e⟩ := IsLocalization.surj M (⟨x, hx⟩ : R)
  have e' : x * (d.val : K) = a := congrArg (fun z : R ↦ (z : K)) e
  exact ⟨d.val, d.val.prop, UnitIn.coe_iff.mpr (IsLocalization.map_units R d),
    by rw [mul_comm, e']; exact a.prop⟩

public def localizedSubalgebra (A : Subalgebra k K) (M : Submonoid A) : Subalgebra k K where
  carrier := {x | ∃ d ∈ M, (d : K) * x ∈ A}
  mul_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, M.mul_mem ha hb, ?_⟩
    change (a : K) * b * (x * y) ∈ A
    rw [mul_mul_mul_comm]
    exact mul_mem hx hy
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, M.mul_mem ha hb, ?_⟩
    change (a : K) * b * (x + y) ∈ A
    rw [mul_add, mul_assoc, mul_assoc, mul_left_comm (a : K) b x]
    exact add_mem (mul_mem b.prop hx) (mul_mem a.prop hy)
  algebraMap_mem' c :=
    ⟨1, M.one_mem, mul_mem (one_mem _) (A.algebraMap_mem c)⟩

lemma mem_localizedSubalgebra (M : Submonoid A) :
    x ∈ localizedSubalgebra A M ↔ ∃ d ∈ M, (d : K) * x ∈ A := Iff.rfl

lemma le_localizedSubalgebra (M : Submonoid A) : A ≤ localizedSubalgebra A M :=
  fun _ hx ↦ ⟨1, M.one_mem, mul_mem (one_mem _) hx⟩

lemma isLocalization_localizedSubalgebra (M : Submonoid A) (hM : 0 ∉ M) :
    letI := inclusionAlgebra (le_localizedSubalgebra M)
    IsLocalization M (localizedSubalgebra A M) := by
  refine isLocalization_inclusion _ _ (fun d hd ↦ ?_) (fun _ hx ↦ hx)
  have hd0 : (d : K) ≠ 0 := fun e ↦ hM ((show d = 0 from Subtype.ext e) ▸ hd)
  exact ⟨le_localizedSubalgebra M d.prop, ⟨d, hd, by rw [mul_inv_cancel₀ hd0]; exact one_mem _⟩, hd0⟩

lemma localizationOf_localizedSubalgebra (M : Submonoid A) (hM : 0 ∉ M) :
    LocalizationOf A (localizedSubalgebra A M) :=
  LocalizationOf.of_isLocalization _ _ (isLocalization_localizedSubalgebra M hM)

section Prime

public def primeLocalization (A : Subalgebra k K) (p : Ideal A) [p.IsPrime] : Subalgebra k K :=
  localizedSubalgebra A p.primeCompl

variable (p : Ideal A) [p.IsPrime]

lemma mem_primeLocalization :
    x ∈ primeLocalization A p ↔ ∃ d : A, d ∉ p ∧ (d : K) * x ∈ A := Iff.rfl

lemma le_primeLocalization : A ≤ primeLocalization A p :=
  le_localizedSubalgebra p.primeCompl

lemma isLocalization_primeLocalization :
    letI := inclusionAlgebra (le_primeLocalization p)
    IsLocalization.AtPrime (primeLocalization A p) p :=
  isLocalization_localizedSubalgebra p.primeCompl (fun h ↦ h p.zero_mem)

lemma localizationOf_primeLocalization : LocalizationOf A (primeLocalization A p) :=
  LocalizationOf.of_isLocalization _ _ (isLocalization_primeLocalization p)

public instance : IsLocalRing (primeLocalization A p) :=
  letI := inclusionAlgebra (le_primeLocalization p)
  have := isLocalization_primeLocalization p
  IsLocalization.AtPrime.isLocalRing _ p

lemma unitIn_primeLocalization (x : A) :
    UnitIn (primeLocalization A p) (x : K) ↔ x ∉ p := by
  let := inclusionAlgebra (le_primeLocalization p)
  have := isLocalization_primeLocalization p
  exact UnitIn.coe_iff.trans (IsLocalization.AtPrime.isUnit_to_map_iff (primeLocalization A p) p x)

public noncomputable def primeLocalizationEquiv :
    Localization.AtPrime p ≃ₐ[k] primeLocalization A p :=
  letI := inclusionAlgebra (le_primeLocalization p)
  have := inclusionAlgebra_tower (le_primeLocalization p)
  have := isLocalization_primeLocalization p
  (IsLocalization.algEquiv p.primeCompl _ _).restrictScalars k

lemma primeLocalizationEquiv_algebraMap (x : A) :
    primeLocalizationEquiv p (algebraMap A _ x) = Subalgebra.inclusion (le_primeLocalization p) x :=
  letI := inclusionAlgebra (le_primeLocalization p)
  have := isLocalization_primeLocalization p
  (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (primeLocalization A p)).commutes x

end Prime

section Center

variable [IsLocalRing R]

public def centerPrime (h : A ≤ R) : Ideal A :=
  Ideal.comap (Subalgebra.inclusion h) (IsLocalRing.maximalIdeal R)

public instance (h : A ≤ R) : (centerPrime h).IsPrime :=
  Ideal.IsPrime.comap _

lemma notMem_centerPrime (h : A ≤ R) (x : A) :
    x ∉ centerPrime h ↔ UnitIn R (x : K) :=
  not_not.trans (UnitIn.coe_iff (x := Subalgebra.inclusion h x)).symm

lemma primeLocalization_center_le (h : A ≤ R) :
    primeLocalization A (centerPrime h) ≤ R :=
  (localizationOf_primeLocalization _).le_of_units h (fun x hx hu ↦
    (notMem_centerPrime h ⟨x, hx⟩).mp ((unitIn_primeLocalization _ _).mp hu))

end Center

lemma LocalizationOf.dominatedBy (h : LocalizationOf A R) (hRS : R ≤ S)
    (hunit : ∀ x ∈ A, UnitIn S x → UnitIn R x) :
    DominatedBy R S := by
  refine ⟨hRS, fun x hx hu ↦ ?_⟩
  obtain ⟨d, -, hdu, hdx⟩ := h.exists_denominator x hx
  have hdxu := hunit _ hdx ((hdu.mono hRS).mul hu)
  simpa only [inv_mul_cancel_left₀ hdu.ne_zero] using hdu.inv.mul hdxu

section Center

variable [IsLocalRing R]

lemma primeLocalization_center_dominatedBy (h : A ≤ R) :
    DominatedBy (primeLocalization A (centerPrime h)) R :=
  (localizationOf_primeLocalization _).dominatedBy (primeLocalization_center_le h) (fun x hx hu ↦
    (unitIn_primeLocalization _ ⟨x, hx⟩).mpr ((notMem_centerPrime h _).mpr hu))

lemma LocalizationOf.primeLocalization_center_eq (h : LocalizationOf A R) :
    primeLocalization A (centerPrime h.le) = R :=
  le_antisymm (primeLocalization_center_le h.le)
    (h.minimal (le_primeLocalization _) (primeLocalization_center_dominatedBy h.le))

lemma centerPrime_primeLocalization (p : Ideal A) [p.IsPrime] :
    centerPrime (le_primeLocalization p) = p := by
  ext x
  rw [← not_iff_not, notMem_centerPrime, unitIn_primeLocalization]

lemma LocalizationOf.isLocalization_center (h : LocalizationOf A R) :
    letI := inclusionAlgebra h.le
    IsLocalization.AtPrime R (centerPrime h.le) := by
  let := inclusionAlgebra h.le
  have e : (centerPrime h.le).primeCompl = localizationUnits h.le :=
    SetLike.ext fun x ↦ (notMem_centerPrime h.le x).trans (mem_localizationUnits _).symm
  change IsLocalization (centerPrime h.le).primeCompl R
  rw [e]
  exact h.isLocalization

lemma exists_localizationOf_dominatedBy (h : A ≤ R) :
    ∃ S : Subalgebra k K, IsLocalRing S ∧ LocalizationOf A S ∧ DominatedBy S R :=
  ⟨_, inferInstance, localizationOf_primeLocalization _, primeLocalization_center_dominatedBy h⟩

lemma LocalizationOf.of_minimal (h : A ≤ R)
    (min : ∀ S : Subalgebra k K, [IsLocalRing S] → A ≤ S → DominatedBy S R → R ≤ S) :
    LocalizationOf A R := by
  obtain ⟨S, _, hS, g⟩ := exists_localizationOf_dominatedBy h
  exact (le_antisymm g.le (min S hS.le g)) ▸ hS

end Center

section Map

variable {C : Type*} [CommRing C] [Algebra k C]

lemma LocalizationOf.exists_extension (h : LocalizationOf A R) (f : A →ₐ[k] C)
    (hf : ∀ x : A, UnitIn R x → IsUnit (f x)) :
    ∃ g : R →ₐ[k] C, ∀ x : A, g (Subalgebra.inclusion h.le x) = f x := by
  let := inclusionAlgebra h.le
  have := inclusionAlgebra_tower h.le
  have := h.isLocalization
  have hu : ∀ x : localizationUnits h.le, IsUnit (f x) :=
    fun x ↦ hf _ ((mem_localizationUnits _).mp x.prop)
  refine ⟨IsLocalization.liftAlgHom hu, fun x ↦ ?_⟩
  exact IsLocalization.lift_eq hu x

lemma LocalizationOf.isLocalHom (h : LocalizationOf A R) (g : R →ₐ[k] C)
    (hu : ∀ x : A, IsUnit (g (Subalgebra.inclusion h.le x)) → UnitIn R x) :
    IsLocalHom g := by
  constructor
  intro x hx
  obtain ⟨d, hd, hdu, hdx⟩ := h.exists_denominator x x.prop
  have hunit : IsUnit (g ((⟨d, h.le hd⟩ : R) * x)) := by
    rw [map_mul]
    exact (hdu.isUnit.map g).mul hx
  have hxu := hdu.inv.mul (hu ⟨_, hdx⟩ hunit)
  exact UnitIn.coe_iff.mp (by simpa only [inv_mul_cancel_left₀ hdu.ne_zero] using hxu)

lemma exists_localizationOf_extension [IsLocalRing C] (f : A →ₐ[k] C) :
    ∃ (R : Subalgebra k K) (_ : IsLocalRing R) (h : LocalizationOf A R) (g : R →ₐ[k] C),
      IsLocalHom g ∧ ∀ x : A, g (Subalgebra.inclusion h.le x) = f x := by
  let p := Ideal.comap f (IsLocalRing.maximalIdeal C)
  have : p.IsPrime := Ideal.IsPrime.comap _
  have hu (x : A) : UnitIn (primeLocalization A p) x ↔ IsUnit (f x) :=
    (unitIn_primeLocalization p x).trans not_not
  obtain ⟨g, hg⟩ := (localizationOf_primeLocalization p).exists_extension f (fun x ↦ (hu x).mp)
  refine ⟨_, inferInstance, localizationOf_primeLocalization p, g,
    (localizationOf_primeLocalization p).isLocalHom g ?_, hg⟩
  intro x
  rw [hg]
  exact (hu x).mpr

end Map

section Overlap

lemma PreservesLocalizations.exists_denominator [IsLocalRing R]
    (h : PreservesLocalizations A B) (hBR : B ≤ R) (hx : x ∈ B) :
    ∃ d ∈ A, UnitIn R d ∧ d * x ∈ A := by
  obtain ⟨_, _, hS, g⟩ := exists_localizationOf_dominatedBy hBR
  obtain ⟨d, hd, hu, hm⟩ := (h.localization _ hS).exists_denominator _ (hS.le hx)
  exact ⟨d, hd, hu.mono g.le, hm⟩

lemma PreservesLocalizations.le_of_dominatedBy [IsLocalRing R] (h : PreservesLocalizations A B)
    (hBR : B ≤ R) (hAS : A ≤ S) (hSR : DominatedBy S R) :
    B ≤ S := by
  intro x hx
  obtain ⟨d, hd, hu, hm⟩ := h.exists_denominator hBR hx
  exact (hSR.reflects_units d (hAS hd) hu).mul_mem_iff.mp (hAS hm)

lemma PreservesLocalizations.sup_left (h : PreservesLocalizations A B) (C : Subalgebra k K) :
    PreservesLocalizations (C ⊔ A) (C ⊔ B) := by
  have h' : C ⊔ A ≤ C ⊔ B := sup_le_sup le_rfl h.le
  refine ⟨h', fun R _ g ↦ LocalizationOf.of_minimal (h'.trans g.le) ?_⟩
  intro S _ hS hSR
  refine g.minimal (sup_le (le_sup_left.trans hS) ?_) hSR
  exact h.le_of_dominatedBy (le_sup_right.trans g.le) (le_sup_right.trans hS) hSR

end Overlap

end OAI.RingTheory.CommonField
end


-- === MODULE OAI.RingTheory.CommonField.Span ===
section

section
noncomputable section

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {A B : Subalgebra k K} {M N : Submodule k K} {s t : Set K} {x y : K}

section Definitions

variable (A M)

public def extendSpan : Submodule k K := A.toSubmodule * M

public def Stable : Prop := extendSpan A M = M

public def ringSpan (s : Set K) : Submodule k K := extendSpan A (Submodule.span k s)

public def principalSpan (x : K) : Submodule k K := ringSpan A {x}

public def FinitelyGenerated : Prop := ∃ s : Set K, s.Finite ∧ extendSpan A M = ringSpan A s

public def Principal : Prop := ∃ x : K, extendSpan A M = principalSpan A x

public def UnitSpan : Prop := extendSpan A M = A.toSubmodule

end Definitions

lemma mul_mem_extendSpan (hx : x ∈ A) (hy : y ∈ M) : x * y ∈ extendSpan A M :=
  Submodule.mul_mem_mul (show x ∈ A.toSubmodule from hx) hy

lemma le_extendSpan (A : Subalgebra k K) (M : Submodule k K) : M ≤ extendSpan A M := by
  intro x hx
  simpa only [one_mul] using mul_mem_extendSpan (one_mem A) hx

lemma mem_extendSpan (A : Subalgebra k K) (hx : x ∈ M) : x ∈ extendSpan A M :=
  le_extendSpan A M hx

lemma extendSpan_induction (hx : x ∈ extendSpan A M) {p : ∀ x, x ∈ extendSpan A M → Prop}
    (mul : ∀ x (hx : x ∈ A) y (hy : y ∈ M), p (x * y) (mul_mem_extendSpan hx hy))
    (add : ∀ x hx y hy, p x hx → p y hy → p (x + y) (add_mem hx hy)) :
    p x hx :=
  Submodule.mul_induction_on' (C := p) mul add hx

lemma extendSpan_mono₂ (h : A ≤ B) (h' : M ≤ N) : extendSpan A M ≤ extendSpan B N :=
  mul_le_mul' (show A.toSubmodule ≤ B.toSubmodule from h) h'

lemma extendSpan_mono (A : Subalgebra k K) (h : M ≤ N) : extendSpan A M ≤ extendSpan A N :=
  extendSpan_mono₂ le_rfl h

lemma extendSpan_sup_ring (A B : Subalgebra k K) (M : Submodule k K) :
    extendSpan (A ⊔ B) M = extendSpan A (extendSpan B M) := by
  rw [extendSpan, extendSpan, extendSpan, ← mul_assoc, Subalgebra.mul_toSubmodule]

lemma extendSpan_trans (h : A ≤ B) (M : Submodule k K) :
    extendSpan B (extendSpan A M) = extendSpan B M := by
  rw [← extendSpan_sup_ring, sup_eq_left.mpr h]

lemma extendSpan_idem (A : Subalgebra k K) (M : Submodule k K) :
    extendSpan A (extendSpan A M) = extendSpan A M :=
  extendSpan_trans le_rfl M

lemma extendSpan_toSubmodule (h : A ≤ B) :
    extendSpan B A.toSubmodule = B.toSubmodule := by
  rw [extendSpan, Subalgebra.mul_toSubmodule, sup_eq_left.mpr h]

lemma extendSpan_le_of_le (h : A ≤ B) (h' : extendSpan A M ≤ extendSpan A N) :
    extendSpan B M ≤ extendSpan B N := by
  simpa only [extendSpan_trans h] using extendSpan_mono B h'

lemma extendSpan_eq_of_le (h : A ≤ B) (h' : extendSpan A M = extendSpan A N) :
    extendSpan B M = extendSpan B N := by
  rw [← extendSpan_trans h, h', extendSpan_trans h]

lemma extendSpan_zero (A : Subalgebra k K) : extendSpan A 0 = 0 := mul_zero _

lemma extendSpan_one (A : Subalgebra k K) : extendSpan A 1 = A.toSubmodule := mul_one _

lemma extendSpan_eq_zero : extendSpan A M = 0 ↔ M = 0 :=
  ⟨fun h => (le_extendSpan A M).trans_eq h |>.antisymm bot_le, fun h => h ▸ extendSpan_zero A⟩

lemma extendSpan_ne_zero : extendSpan A M ≠ 0 ↔ M ≠ 0 := extendSpan_eq_zero.not

lemma toSubmodule_ne_zero (A : Subalgebra k K) : A.toSubmodule ≠ 0 :=
  (Submodule.ne_bot_iff _).mpr ⟨1, one_mem A, one_ne_zero⟩

lemma Stable.eq (h : Stable A M) : extendSpan A M = M := h

lemma Stable.mk (h : ∀ x ∈ A, ∀ y ∈ M, x * y ∈ M) : Stable A M :=
  le_antisymm (Submodule.mul_le.mpr h) (le_extendSpan A M)

lemma Stable.mul_mem (h : Stable A M) (hx : x ∈ A) (hy : y ∈ M) : x * y ∈ M := by
  rw [← h.eq]
  exact mul_mem_extendSpan hx hy

lemma Stable.mul_mem_right (h : Stable A M) (hx : x ∈ M) (hy : y ∈ A) : x * y ∈ M :=
  mul_comm y x ▸ h.mul_mem hy hx

lemma Stable.extendSpan_le (h : Stable A N) : extendSpan A M ≤ N ↔ M ≤ N :=
  ⟨fun e => (le_extendSpan _ _).trans e, fun e => (extendSpan_mono A e).trans_eq h.eq⟩

lemma Stable.of_le (h : Stable B M) (hAB : A ≤ B) : Stable A M :=
  .mk fun _ hx _ hy => h.mul_mem (hAB hx) hy

lemma stable_extendSpan (A : Subalgebra k K) (M : Submodule k K) : Stable A (extendSpan A M) :=
  extendSpan_idem A M

lemma stable_self (A : Subalgebra k K) : Stable A A.toSubmodule :=
  extendSpan_toSubmodule le_rfl

lemma extendSpan_le_self : extendSpan A M ≤ A.toSubmodule ↔ M ≤ A.toSubmodule :=
  (stable_self A).extendSpan_le

lemma extendSpan_le_extendSpan : extendSpan A M ≤ extendSpan A N ↔ M ≤ extendSpan A N :=
  (stable_extendSpan A N).extendSpan_le

lemma stable_ringSpan (A : Subalgebra k K) (s : Set K) : Stable A (ringSpan A s) :=
  stable_extendSpan _ _

lemma mem_ringSpan (A : Subalgebra k K) (hx : x ∈ s) : x ∈ ringSpan A s :=
  mem_extendSpan A (Submodule.subset_span hx)

lemma Stable.ringSpan_le (h : Stable A M) : ringSpan A s ≤ M ↔ s ⊆ M := by
  rw [ringSpan, h.extendSpan_le, Submodule.span_le]

lemma ringSpan_mono (A : Subalgebra k K) (h : s ⊆ t) : ringSpan A s ≤ ringSpan A t :=
  extendSpan_mono A (Submodule.span_mono h)

lemma extendSpan_ringSpan (h : A ≤ B) (s : Set K) : extendSpan B (ringSpan A s) = ringSpan B s :=
  extendSpan_trans h _

lemma ringSpan_coe (A : Subalgebra k K) (M : Submodule k K) :
    ringSpan A (M : Set K) = extendSpan A M := by
  rw [ringSpan, Submodule.span_eq]

lemma stable_principalSpan (A : Subalgebra k K) (x : K) : Stable A (principalSpan A x) :=
  stable_ringSpan _ _

lemma extendSpan_principalSpan (h : A ≤ B) (x : K) :
    extendSpan B (principalSpan A x) = principalSpan B x :=
  extendSpan_ringSpan h _

lemma Stable.principalSpan_le (h : Stable A M) : principalSpan A x ≤ M ↔ x ∈ M := by
  rw [principalSpan, h.ringSpan_le, Set.singleton_subset_iff, SetLike.mem_coe]

lemma mem_principalSpan : y ∈ principalSpan A x ↔ ∃ r ∈ A, r * x = y :=
  Submodule.mem_mul_span_singleton

lemma mem_principalSpan_self (A : Subalgebra k K) (x : K) : x ∈ principalSpan A x :=
  mem_principalSpan.mpr ⟨1, one_mem A, one_mul x⟩

lemma mem_principalSpan_iff_div_mem (hx : x ≠ 0) : y ∈ principalSpan A x ↔ y / x ∈ A := by
  simp [mem_principalSpan, ← eq_div_iff hx]

lemma extendSpan_eq_principalSpan_of_le (h : A ≤ B) (h' : extendSpan A M = principalSpan A x) :
    extendSpan B M = principalSpan B x := by
  rw [← extendSpan_trans h, h', extendSpan_principalSpan h]

lemma extendSpan_eq_principalSpan :
    extendSpan A M = principalSpan A x ↔ x ∈ extendSpan A M ∧ M ≤ principalSpan A x := by
  rw [← (stable_principalSpan _ _).extendSpan_le, ← (stable_extendSpan _ _).principalSpan_le,
    and_comm, le_antisymm_iff]

lemma principalSpan_one (A : Subalgebra k K) : principalSpan A 1 = A.toSubmodule := by
  rw [principalSpan, ringSpan, ← Submodule.one_eq_span, extendSpan_one]

lemma principalSpan_zero (A : Subalgebra k K) : principalSpan A 0 = 0 := by
  rw [principalSpan, ringSpan, extendSpan_eq_zero]
  simp

lemma principalSpan_eq_zero : principalSpan A x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, principalSpan_zero]⟩
  have := mem_principalSpan_self A x
  rw [h] at this
  exact this

lemma generator_ne_zero (h : extendSpan A M = principalSpan A x) (hne : M ≠ 0) : x ≠ 0 := by
  rwa [Ne, ← principalSpan_eq_zero (A := A), ← h, extendSpan_eq_zero]

lemma unitSpan_iff : UnitSpan A M ↔ 1 ∈ extendSpan A M ∧ M ≤ A.toSubmodule := by
  rw [UnitSpan, ← principalSpan_one, extendSpan_eq_principalSpan]

lemma UnitSpan.eq (h : UnitSpan A M) : extendSpan A M = A.toSubmodule := h

lemma UnitSpan.one_mem (h : UnitSpan A M) : 1 ∈ extendSpan A M := (unitSpan_iff.mp h).1

lemma UnitSpan.le (h : UnitSpan A M) : M ≤ A.toSubmodule := (unitSpan_iff.mp h).2

public def ideal (A : Subalgebra k K) (M : Submodule k K) : Ideal A where
  carrier := {x | (x : K) ∈ extendSpan A M}
  zero_mem' := (extendSpan A M).zero_mem
  add_mem' h h' := (extendSpan A M).add_mem h h'
  smul_mem' a _ h := (stable_extendSpan A M).mul_mem a.prop h

public def ofIdeal (I : Ideal A) : Submodule k K :=
  (I.restrictScalars k).map A.val.toLinearMap

lemma mem_ideal {x : A} : x ∈ ideal A M ↔ (x : K) ∈ extendSpan A M := Iff.rfl

lemma mem_ofIdeal {I : Ideal A} : x ∈ ofIdeal I ↔ ∃ y ∈ I, (y : K) = x :=
  Submodule.mem_map

lemma coe_mem_ofIdeal {I : Ideal A} {x : A} : (x : K) ∈ ofIdeal I ↔ x ∈ I := by
  simp [mem_ofIdeal]

lemma ofIdeal_le (I : Ideal A) : ofIdeal I ≤ A.toSubmodule := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := mem_ofIdeal.mp hx
  exact y.prop

lemma stable_ofIdeal (I : Ideal A) : Stable A (ofIdeal I) := by
  apply Stable.mk
  intro x hx y hy
  obtain ⟨y, hy', rfl⟩ := mem_ofIdeal.mp hy
  exact mem_ofIdeal.mpr ⟨_, I.mul_mem_left ⟨x, hx⟩ hy', rfl⟩

lemma ideal_ofIdeal (I : Ideal A) : ideal A (ofIdeal I) = I := by
  ext
  rw [mem_ideal, (stable_ofIdeal I).eq, coe_mem_ofIdeal]

lemma ofIdeal_ideal (h : M ≤ A.toSubmodule) : ofIdeal (ideal A M) = extendSpan A M := by
  ext x
  rw [mem_ofIdeal]
  constructor
  · rintro ⟨_, h', rfl⟩
    exact h'
  · exact fun hx => ⟨⟨x, extendSpan_le_self.mpr h hx⟩, hx, rfl⟩

end OAI.RingTheory.CommonField
end


-- === MODULE OAI.RingTheory.CommonField.Denominators ===
section

section

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {A B R S : Subalgebra k K} {M N : Submodule k K} {x y : K}

lemma Stable.unit_mul_mem_iff (h : Stable R M) (hx : UnitIn R x) :
    x * y ∈ M ↔ y ∈ M :=
  ⟨fun hy ↦ by
    rw [← inv_mul_cancel_left₀ hx.ne_zero y]
    exact h.mul_mem hx.inv_mem hy, h.mul_mem hx.mem⟩

namespace LocalizationOf

lemma mem_extendSpan_iff (h : LocalizationOf A R) :
    x ∈ extendSpan R M ↔ ∃ d ∈ A, UnitIn R d ∧ d * x ∈ extendSpan A M := by
  constructor
  · intro hx
    induction hx using extendSpan_induction with
    | mul x hx y hy =>
      obtain ⟨d, hd, hu, hm⟩ := h.exists_denominator x hx
      exact ⟨d, hd, hu, by rw [← mul_assoc]; exact mul_mem_extendSpan hm hy⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨a, ha, hau, ham⟩ := ih
      obtain ⟨b, hb, hbu, hbm⟩ := jh
      refine ⟨a * b, mul_mem ha hb, hau.mul hbu, ?_⟩
      rw [mul_add, mul_assoc, mul_assoc, mul_left_comm a b]
      exact add_mem ((stable_extendSpan ..).mul_mem hb ham) ((stable_extendSpan ..).mul_mem ha hbm)
  · rintro ⟨d, -, hu, hm⟩
    exact ((stable_extendSpan ..).unit_mul_mem_iff hu).mp (extendSpan_mono₂ h.le le_rfl hm)

lemma exists_common_denominator_extendSpan (h : LocalizationOf A R) {s : Set K} (hs : s.Finite)
    (hm : s ⊆ extendSpan R M) :
    ∃ d ∈ A, UnitIn R d ∧ ∀ x ∈ s, d * x ∈ extendSpan A M := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_mem _, UnitIn.one _, fun _ hx ↦ hx.elim⟩
  | @insert x s _ _ ih =>
    rw [Set.insert_subset_iff] at hm
    obtain ⟨a, ha, hau, ham⟩ := h.mem_extendSpan_iff.mp hm.1
    obtain ⟨b, hb, hbu, hbm⟩ := ih hm.2
    refine ⟨a * b, mul_mem ha hb, hau.mul hbu, ?_⟩
    rintro y (rfl | hy)
    · rw [mul_assoc, mul_left_comm a b]
      exact (stable_extendSpan ..).mul_mem hb ham
    · rw [mul_assoc]
      exact (stable_extendSpan ..).mul_mem ha (hbm y hy)

lemma exists_common_denominator (h : LocalizationOf A R) {s : Set K} (hs : s.Finite)
    (hm : s ⊆ R) :
    ∃ d ∈ A, UnitIn R d ∧ ∀ x ∈ s, d * x ∈ A := by
  simpa only [extendSpan_one, Subalgebra.mem_toSubmodule] using
    h.exists_common_denominator_extendSpan (M := 1) hs (by rw [extendSpan_one]; exact hm)

end LocalizationOf

public noncomputable def denominatorIdeal (A : Subalgebra k K) (M : Submodule k K) (x : K) : Ideal A where
  carrier := {d | (d : K) * x ∈ extendSpan A M}
  zero_mem' := by change (0 : K) * x ∈ extendSpan A M; rw [zero_mul]; exact zero_mem _
  add_mem' {d e} hd he := by
    change ((d : K) + e) * x ∈ extendSpan A M
    rw [add_mul]
    exact add_mem hd he
  smul_mem' c d hd := by
    change (c : K) * d * x ∈ extendSpan A M
    rw [mul_assoc]
    exact (stable_extendSpan ..).mul_mem c.prop hd

lemma mem_denominatorIdeal {d : A} :
    d ∈ denominatorIdeal A M x ↔ (d : K) * x ∈ extendSpan A M := Iff.rfl

lemma mem_extendSpan_primeLocalization (p : Ideal A) [p.IsPrime] :
    x ∈ extendSpan (primeLocalization A p) M ↔ ¬ denominatorIdeal A M x ≤ p := by
  rw [(localizationOf_primeLocalization p).mem_extendSpan_iff]
  constructor
  · rintro ⟨d, hd, hu, hm⟩ h
    exact (unitIn_primeLocalization p ⟨d, hd⟩).mp hu (h (mem_denominatorIdeal.mpr hm))
  · intro h
    obtain ⟨d, hd, hdp⟩ := SetLike.not_le_iff_exists.mp h
    exact ⟨d, d.prop, (unitIn_primeLocalization p d).mpr hdp, mem_denominatorIdeal.mp hd⟩

lemma mem_extendSpan_of_localizationOf
    (h : ∀ (R : Subalgebra k K) [IsLocalRing R], LocalizationOf A R → x ∈ extendSpan R M) :
    x ∈ extendSpan A M := by
  have e : denominatorIdeal A M x = ⊤ := by
    by_contra hn
    obtain ⟨p, _, hp⟩ := Ideal.exists_le_maximal _ hn
    exact (mem_extendSpan_primeLocalization p).mp (h _ (localizationOf_primeLocalization p)) hp
  have : (1 : K) * x ∈ extendSpan A M :=
    (mem_denominatorIdeal (d := 1)).mp (by rw [e]; exact trivial)
  rwa [one_mul] at this

lemma extendSpan_le_of_localizationOf
    (h : ∀ (R : Subalgebra k K) [IsLocalRing R], LocalizationOf A R → extendSpan R M ≤ extendSpan R N) :
    extendSpan A M ≤ extendSpan A N :=
  fun _ hx ↦ mem_extendSpan_of_localizationOf (fun R _ hr ↦ h R hr (extendSpan_mono₂ hr.le le_rfl hx))

lemma extendSpan_eq_of_localizationOf
    (h : ∀ (R : Subalgebra k K) [IsLocalRing R], LocalizationOf A R → extendSpan R M = extendSpan R N) :
    extendSpan A M = extendSpan A N :=
  le_antisymm (extendSpan_le_of_localizationOf (fun R _ hr ↦ (h R hr).le))
    (extendSpan_le_of_localizationOf (fun R _ hr ↦ (h R hr).ge))

lemma mem_of_mem_localizationOf
    (h : ∀ (R : Subalgebra k K) [IsLocalRing R], LocalizationOf A R → x ∈ R) :
    x ∈ A := by
  rw [← Subalgebra.mem_toSubmodule, ← extendSpan_one]
  exact mem_extendSpan_of_localizationOf (fun R _ hr ↦ by rw [extendSpan_one]; exact h R hr)

lemma unitSpan_of_unitIn (h : M ≤ R.toSubmodule) (hm : x ∈ extendSpan R M) (hu : UnitIn R x) :
    UnitSpan R M := by
  refine unitSpan_iff.mpr ⟨?_, h⟩
  rw [← inv_mul_cancel₀ hu.ne_zero]
  exact (stable_extendSpan ..).mul_mem hu.inv_mem hm

lemma unitSpan_of_mem_unitIn (h : M ≤ R.toSubmodule) (hm : x ∈ M) (hu : UnitIn R x) :
    UnitSpan R M :=
  unitSpan_of_unitIn h (mem_extendSpan R hm) hu

section Local

variable [IsLocalRing R]

lemma UnitSpan.exists_unitIn (h : UnitSpan R M) : ∃ x ∈ M, UnitIn R x := by
  by_contra hn
  have hM : M ≤ ofIdeal (IsLocalRing.maximalIdeal R) := by
    intro x hx
    refine mem_ofIdeal.mpr ⟨⟨x, h.le hx⟩, fun hu ↦ ?_, rfl⟩
    exact hn ⟨x, hx, UnitIn.coe_iff.mpr hu⟩
  have he := (stable_ofIdeal _).extendSpan_le.mpr hM
  have : (1 : R) ∈ IsLocalRing.maximalIdeal R :=
    coe_mem_ofIdeal.mp (he h.one_mem)
  exact this isUnit_one

lemma DominatedBy.of_unitSpan (h : DominatedBy S R) (hle : M ≤ S.toSubmodule) (hu : UnitSpan R M) :
    UnitSpan S M := by
  obtain ⟨x, hx, hu⟩ := hu.exists_unitIn
  exact unitSpan_of_mem_unitIn hle hx (h.reflects_units x (hle hx) hu)

lemma unitSpan_iff_center (h : A ≤ R) (hle : M ≤ A.toSubmodule) :
    UnitSpan R M ↔ ¬ ideal A M ≤ centerPrime h := by
  constructor
  · intro hu hc
    obtain ⟨x, hx, hu⟩ := hu.exists_unitIn
    exact (notMem_centerPrime h ⟨x, hle hx⟩).mpr hu (hc (mem_ideal.mpr (mem_extendSpan A hx)))
  · intro hc
    obtain ⟨x, hx, hu⟩ := SetLike.not_le_iff_exists.mp hc
    exact unitSpan_of_unitIn (fun _ hy ↦ h (hle hy))
      (extendSpan_mono₂ h le_rfl (mem_ideal.mp hx)) ((notMem_centerPrime h x).mp hu)

end Local

lemma unitSpan_primeLocalization_iff (p : Ideal A) [p.IsPrime] (hle : M ≤ A.toSubmodule) :
    UnitSpan (primeLocalization A p) M ↔ ¬ ideal A M ≤ p := by
  rw [unitSpan_iff_center (le_primeLocalization p) hle, centerPrime_primeLocalization]

lemma DominatedBy.generator_descends {g : K} (h : DominatedBy R S) (hp : Principal R M)
    (hg : g ∈ extendSpan R M)
    (he : extendSpan S M = principalSpan S g) (hg0 : g ≠ 0) :
    extendSpan R M = principalSpan R g := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨d, hd, hdg⟩ := mem_principalSpan.mp (hx ▸ hg)
  have hxs : x ∈ principalSpan S g := by
    rw [← he, extendSpan_eq_principalSpan_of_le h.le hx]
    exact mem_principalSpan_self _ _
  obtain ⟨b, hb, hbg⟩ := mem_principalSpan.mp hxs
  have hb' : d * b = 1 := mul_right_cancel₀ hg0 (by rw [mul_assoc, hbg, hdg, one_mul])
  have hdu : UnitIn S d :=
    ⟨h.le hd, by rw [inv_eq_of_mul_eq_one_right hb']; exact hb,
      fun hd0 ↦ zero_ne_one (by rw [← hb', hd0, zero_mul])⟩
  have hbR : b ∈ R :=
    inv_eq_of_mul_eq_one_right hb' ▸ (h.reflects_units d hd hdu).inv_mem
  refine le_antisymm ?_ ((stable_extendSpan ..).principalSpan_le.mpr hg)
  rw [hx, (stable_principalSpan R g).principalSpan_le]
  exact mem_principalSpan.mpr ⟨b, hbR, hbg⟩

end OAI.RingTheory.CommonField
end


-- === MODULE OAI.RingTheory.CommonField.Operations ===
section

section

open scoped Pointwise

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {A B : Subalgebra k K} {M N : Submodule k K} {s t : Set K} {x y : K}

variable {ι : Type*} {u : Finset ι} {F G : ι → Submodule k K} {n : ℕ}

lemma extendSpan_mul_left (A : Subalgebra k K) (M N : Submodule k K) :
    extendSpan A (M * N) = extendSpan A M * N :=
  (mul_assoc _ _ _).symm

lemma extendSpan_mul_right (A : Subalgebra k K) (M N : Submodule k K) :
    extendSpan A (M * N) = M * extendSpan A N :=
  mul_left_comm _ _ _

lemma extendSpan_mul (A : Subalgebra k K) (M N : Submodule k K) :
    extendSpan A (M * N) = extendSpan A M * extendSpan A N := by
  rw [← extendSpan_mul_left, ← extendSpan_mul_right, extendSpan_idem]

lemma extendSpan_pow (A : Subalgebra k K) (M : Submodule k K) (hn : n ≠ 0) :
    extendSpan A (M ^ n) = (extendSpan A M) ^ n := by
  rw [extendSpan, extendSpan, mul_pow, A.isIdempotentElem_toSubmodule.pow_eq hn]

lemma extendSpan_pow_extendSpan (A : Subalgebra k K) (M : Submodule k K) (n : ℕ) :
    extendSpan A ((extendSpan A M) ^ n) = extendSpan A (M ^ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← extendSpan_pow A M hn, extendSpan_idem]

lemma extendSpan_pow_mono (h : extendSpan A M ≤ extendSpan A N) (n : ℕ) :
    extendSpan A (M ^ n) ≤ extendSpan A (N ^ n) := by
  simpa only [extendSpan_pow_extendSpan] using extendSpan_mono A (pow_le_pow_left' h n)

lemma extendSpan_pow_congr (h : extendSpan A M = extendSpan A N) (n : ℕ) :
    extendSpan A (M ^ n) = extendSpan A (N ^ n) := by
  rw [← extendSpan_pow_extendSpan, h, extendSpan_pow_extendSpan]

lemma extendSpan_prod (A : Subalgebra k K) (F : ι → Submodule k K) (hu : u.Nonempty) :
    extendSpan A (∏ i ∈ u, F i) = ∏ i ∈ u, extendSpan A (F i) := by
  simp only [extendSpan, Finset.prod_mul_distrib, Finset.prod_const,
    A.isIdempotentElem_toSubmodule.pow_eq hu.card_pos.ne']

lemma extendSpan_prod_extendSpan (A : Subalgebra k K) (u : Finset ι) (F : ι → Submodule k K) :
    extendSpan A (∏ i ∈ u, extendSpan A (F i)) = extendSpan A (∏ i ∈ u, F i) := by
  rcases u.eq_empty_or_nonempty with rfl | hu
  · simp
  · rw [← extendSpan_prod A F hu, extendSpan_idem]

lemma extendSpan_prod_mono (h : ∀ i ∈ u, extendSpan A (F i) ≤ extendSpan A (G i)) :
    extendSpan A (∏ i ∈ u, F i) ≤ extendSpan A (∏ i ∈ u, G i) := by
  simpa only [extendSpan_prod_extendSpan] using extendSpan_mono A (Finset.prod_le_prod' h)

lemma extendSpan_prod_congr (h : ∀ i ∈ u, extendSpan A (F i) = extendSpan A (G i)) :
    extendSpan A (∏ i ∈ u, F i) = extendSpan A (∏ i ∈ u, G i) := by
  rw [← extendSpan_prod_extendSpan, Finset.prod_congr rfl h, extendSpan_prod_extendSpan]

lemma prod_mem_prodSubmodule {z : ι → K} (h : ∀ i ∈ u, z i ∈ F i) :
    (∏ i ∈ u, z i) ∈ ∏ i ∈ u, F i := by
  rw [← Submodule.span_singleton_le_iff_mem, ← Submodule.prod_span_singleton]
  exact Finset.prod_le_prod' fun i hi => (Submodule.span_singleton_le_iff_mem _ _).mpr (h i hi)

lemma prod_mem_extendSpan {z : ι → K} (h : ∀ i ∈ u, z i ∈ extendSpan A (F i)) :
    (∏ i ∈ u, z i) ∈ extendSpan A (∏ i ∈ u, F i) := by
  rw [← extendSpan_prod_extendSpan]
  exact mem_extendSpan _ (prod_mem_prodSubmodule h)

lemma pow_mem_extendSpan (h : x ∈ extendSpan A M) (n : ℕ) : x ^ n ∈ extendSpan A (M ^ n) := by
  rw [← extendSpan_pow_extendSpan]
  exact mem_extendSpan _ (Submodule.pow_mem_pow _ h n)

lemma Stable.mul_left (h : Stable A M) (N : Submodule k K) : Stable A (M * N) := by
  rw [Stable, extendSpan_mul_left, h.eq]

lemma Stable.mul_right (h : Stable A M) (N : Submodule k K) : Stable A (N * M) := by
  rw [Stable, extendSpan_mul_right, h.eq]

lemma Stable.of_factor (h : Stable A M) (hd : M ∣ N) : Stable A N := by
  obtain ⟨_, rfl⟩ := hd
  exact h.mul_left _

lemma Stable.pow (h : Stable A M) (hn : n ≠ 0) : Stable A (M ^ n) := by
  rw [Stable, extendSpan_pow _ _ hn, h.eq]

lemma Stable.prod (hu : u.Nonempty) (h : ∀ i ∈ u, Stable A (F i)) :
    Stable A (∏ i ∈ u, F i) := by
  rw [Stable, extendSpan_prod _ _ hu]
  exact Finset.prod_congr rfl h

lemma Stable.mul_le (h : Stable A M) (hle : N ≤ A.toSubmodule) : M * N ≤ M :=
  Submodule.mul_le.mpr fun _ hx _ hy => h.mul_mem_right hx (hle hy)

lemma mul_le_toSubmodule (h : M ≤ A.toSubmodule) (h' : N ≤ A.toSubmodule) :
    M * N ≤ A.toSubmodule :=
  (mul_le_mul' h le_rfl).trans ((stable_self _).mul_le h')

lemma one_le_toSubmodule (A : Subalgebra k K) : 1 ≤ A.toSubmodule :=
  Submodule.one_le.mpr (one_mem A)

lemma pow_le_toSubmodule (h : M ≤ A.toSubmodule) (n : ℕ) : M ^ n ≤ A.toSubmodule := by
  induction n with
  | zero => rw [pow_zero]; exact one_le_toSubmodule _
  | succ _ ih => rw [pow_succ]; exact mul_le_toSubmodule ih h

lemma prod_le_toSubmodule (h : ∀ i ∈ u, F i ≤ A.toSubmodule) :
    (∏ i ∈ u, F i) ≤ A.toSubmodule :=
  Finset.prod_induction F (· ≤ A.toSubmodule) (fun _ _ => mul_le_toSubmodule) (one_le_toSubmodule A) h

lemma pow_le_extendSpan (h : M ≤ A.toSubmodule) (hn : n ≠ 0) :
    M ^ n ≤ extendSpan A M := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ]
  exact mul_le_mul' (pow_le_toSubmodule h a) le_rfl

lemma Stable.pow_le (h : Stable A M) (hle : M ≤ A.toSubmodule) (hn : n ≠ 0) :
    M ^ n ≤ M :=
  (pow_le_extendSpan hle hn).trans_eq h.eq

lemma extendSpan_sup (A : Subalgebra k K) (M N : Submodule k K) :
    extendSpan A (M ⊔ N) = extendSpan A M ⊔ extendSpan A N :=
  Submodule.mul_sup _ _ _

lemma extendSpan_add (A : Subalgebra k K) (M N : Submodule k K) :
    extendSpan A (M + N) = extendSpan A M + extendSpan A N :=
  mul_add _ _ _

lemma extendSpan_iSup {α : Sort*} (A : Subalgebra k K) (F : α → Submodule k K) :
    extendSpan A (⨆ i, F i) = ⨆ i, extendSpan A (F i) :=
  Submodule.mul_iSup _ _

lemma extendSpan_sum (A : Subalgebra k K) (u : Finset ι) (F : ι → Submodule k K) :
    extendSpan A (∑ i ∈ u, F i) = ∑ i ∈ u, extendSpan A (F i) :=
  Finset.mul_sum _ _ _

lemma stable_zero (A : Subalgebra k K) : Stable A 0 := extendSpan_zero A

lemma Stable.sup (h : Stable A M) (h' : Stable A N) : Stable A (M ⊔ N) := by
  rw [Stable, extendSpan_sup, h.eq, h'.eq]

lemma Stable.add (h : Stable A M) (h' : Stable A N) : Stable A (M + N) := h.sup h'

lemma Stable.iSup {α : Sort*} {F : α → Submodule k K} (h : ∀ i, Stable A (F i)) :
    Stable A (⨆ i, F i) := by
  rw [Stable, extendSpan_iSup]
  exact iSup_congr h

lemma Stable.sum (h : ∀ i ∈ u, Stable A (F i)) : Stable A (∑ i ∈ u, F i) := by
  rw [Stable, extendSpan_sum]
  exact Finset.sum_congr rfl h

lemma Stable.div (h : Stable A M) (N : Submodule k K) : Stable A (M / N) := by
  apply Stable.mk
  simp only [Submodule.mem_div_iff_forall_mul_mem]
  intro r hr x hx y hy
  rw [mul_assoc]
  exact h.mul_mem hr (hx _ hy)

lemma Stable.div_extendSpan (h : Stable A M) (N : Submodule k K) : M / extendSpan A N = M / N := by
  apply eq_of_forall_le_iff
  intro P
  rw [Submodule.le_div_iff_mul_le, ← extendSpan_mul_right, h.extendSpan_le,
    Submodule.le_div_iff_mul_le]

lemma extendSpan_div_le (A : Subalgebra k K) (M N : Submodule k K) :
    extendSpan A (M / N) ≤ extendSpan A M / extendSpan A N := by
  rw [Submodule.le_div_iff_mul_le, ← extendSpan_mul]
  exact extendSpan_mono A (Submodule.le_div_iff_mul_le.mp le_rfl)

lemma ringSpan_empty (A : Subalgebra k K) : ringSpan A ∅ = 0 := by
  rw [ringSpan, Submodule.span_empty]
  exact extendSpan_zero A

lemma ringSpan_union (A : Subalgebra k K) (s t : Set K) :
    ringSpan A (s ∪ t) = ringSpan A s ⊔ ringSpan A t := by
  rw [ringSpan, ringSpan, ringSpan, Submodule.span_union, extendSpan_sup]

lemma ringSpan_iUnion {α : Sort*} (A : Subalgebra k K) (s : α → Set K) :
    ringSpan A (⋃ i, s i) = ⨆ i, ringSpan A (s i) := by
  unfold ringSpan
  rw [Submodule.span_iUnion, extendSpan_iSup]

lemma ringSpan_mul (A : Subalgebra k K) (s t : Set K) :
    ringSpan A (s * t) = ringSpan A s * ringSpan A t := by
  rw [ringSpan, ringSpan, ringSpan, ← Submodule.span_mul_span, extendSpan_mul]

lemma principalSpan_mul (A : Subalgebra k K) (x y : K) :
    principalSpan A (x * y) = principalSpan A x * principalSpan A y := by
  rw [principalSpan, principalSpan, principalSpan, ← ringSpan_mul, Set.singleton_mul_singleton]

lemma extendSpan_span_singleton (A : Subalgebra k K) (x : K) :
    extendSpan A (k ∙ x) = principalSpan A x := rfl

lemma mul_principalSpan (h : extendSpan A M = principalSpan A x)
    (h' : extendSpan A N = principalSpan A y) :
    extendSpan A (M * N) = principalSpan A (x * y) := by
  rw [extendSpan_mul, h, h', principalSpan_mul]

lemma prod_principalSpan {z : ι → K} (h : ∀ i ∈ u, extendSpan A (F i) = principalSpan A (z i)) :
    extendSpan A (∏ i ∈ u, F i) = principalSpan A (∏ i ∈ u, z i) := by
  rw [← extendSpan_span_singleton, ← Submodule.prod_span_singleton]
  exact extendSpan_prod_congr h

lemma pow_principalSpan (h : extendSpan A M = principalSpan A x) (n : ℕ) :
    extendSpan A (M ^ n) = principalSpan A (x ^ n) := by
  rw [← extendSpan_span_singleton, ← Set.singleton_pow, ← Submodule.span_pow]
  exact extendSpan_pow_congr h n

lemma mem_principalSpan_mul : y ∈ principalSpan A x * M ↔ ∃ z ∈ extendSpan A M, x * z = y := by
  rw [← extendSpan_span_singleton, ← extendSpan_mul_left, extendSpan_mul_right,
    Submodule.mem_span_singleton_mul]

lemma mem_mul_principalSpan : y ∈ M * principalSpan A x ↔ ∃ z ∈ extendSpan A M, z * x = y := by
  rw [← extendSpan_span_singleton, ← extendSpan_mul_right, extendSpan_mul_left,
    Submodule.mem_mul_span_singleton]

lemma mul_mem_principalSpan_mul_iff (hx : x ≠ 0) :
    x * y ∈ principalSpan A x * M ↔ y ∈ extendSpan A M := by
  simp [mem_principalSpan_mul, hx]

lemma ringSpan_eq (A : Subalgebra k K) (s : Set K) :
    ringSpan A s = (Submodule.span A s).restrictScalars k := by
  let N : Submodule A K :=
    { (ringSpan A s).toAddSubmonoid with
      smul_mem' := fun r _ h => (stable_ringSpan A s).mul_mem r.prop h }
  apply le_antisymm
  · have h : Stable A ((Submodule.span A s).restrictScalars k) :=
      .mk fun r hr _ hx => (Submodule.span A s).smul_mem ⟨r, hr⟩ hx
    exact h.ringSpan_le.mpr fun _ hx => Submodule.subset_span hx
  · have h : Submodule.span A s ≤ N :=
      Submodule.span_le.mpr fun _ hx => mem_ringSpan A hx
    exact fun _ hx => h hx

lemma mem_ringSpan_iff : x ∈ ringSpan A s ↔ x ∈ Submodule.span A s := by
  rw [ringSpan_eq]
  rfl

lemma extendSpan_eq (A : Subalgebra k K) (M : Submodule k K) :
    extendSpan A M = (Submodule.span A (M : Set K)).restrictScalars k := by
  rw [← ringSpan_eq, ringSpan_coe]

lemma ringSpan_induction (hx : x ∈ ringSpan A s) {p : ∀ x, x ∈ ringSpan A s → Prop}
    (mem : ∀ x (hx : x ∈ s), p x (mem_ringSpan A hx))
    (zero : p 0 (zero_mem _))
    (add : ∀ x hx y hy, p x hx → p y hy → p (x + y) (add_mem hx hy))
    (mul : ∀ x (hx : x ∈ A) y hy, p y hy → p (x * y) ((stable_ringSpan A s).mul_mem hx hy)) :
    p x hx :=
  Submodule.span_induction (p := fun x h => p x (mem_ringSpan_iff.mpr h)) mem zero
    (fun _ _ _ _ => add _ _ _ _) (fun a _ _ => mul _ a.prop _ _) (mem_ringSpan_iff.mp hx)

lemma unitSpan_one (A : Subalgebra k K) : UnitSpan A 1 :=
  extendSpan_one A

lemma unitSpan_self (A : Subalgebra k K) : UnitSpan A A.toSubmodule :=
  extendSpan_toSubmodule le_rfl

lemma unitSpan_extendSpan (h : A ≤ B) : UnitSpan B (extendSpan A M) ↔ UnitSpan B M := by
  rw [UnitSpan, UnitSpan, extendSpan_trans h]

lemma UnitSpan.ne_zero (h : UnitSpan A M) : M ≠ 0 := by
  rw [← extendSpan_ne_zero (A := A), h.eq]
  exact toSubmodule_ne_zero _

lemma UnitSpan.extend (h : UnitSpan A M) (hle : A ≤ B) : UnitSpan B M := by
  rw [UnitSpan, ← extendSpan_trans hle, h.eq, extendSpan_toSubmodule hle]

lemma UnitSpan.mono (h : UnitSpan A M) (hm : M ≤ N) (hn : N ≤ A.toSubmodule) : UnitSpan A N :=
  unitSpan_iff.mpr ⟨extendSpan_mono A hm h.one_mem, hn⟩

lemma UnitSpan.extendSpan_mul_cancel_left (h : UnitSpan A M) (N : Submodule k K) :
    extendSpan A (M * N) = extendSpan A N := by
  rw [extendSpan_mul_left, h.eq]
  rfl

lemma UnitSpan.extendSpan_mul_cancel_right (h : UnitSpan A M) (N : Submodule k K) :
    extendSpan A (N * M) = extendSpan A N := by
  rw [mul_comm, h.extendSpan_mul_cancel_left]

lemma UnitSpan.mul (h : UnitSpan A M) (h' : UnitSpan A N) : UnitSpan A (M * N) := by
  rw [UnitSpan, h.extendSpan_mul_cancel_left, h'.eq]

lemma UnitSpan.pow (h : UnitSpan A M) (n : ℕ) : UnitSpan A (M ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact unitSpan_one _
  | succ _ ih => rw [pow_succ]; exact ih.mul h

lemma UnitSpan.prod (h : ∀ i ∈ u, UnitSpan A (F i)) : UnitSpan A (∏ i ∈ u, F i) :=
  Finset.prod_induction F (UnitSpan A) (fun _ _ => UnitSpan.mul) (unitSpan_one _) h

lemma unitSpan_pow_iff (h : M ≤ A.toSubmodule) (hn : n ≠ 0) :
    UnitSpan A (M ^ n) ↔ UnitSpan A M := by
  refine ⟨fun H => (unitSpan_extendSpan le_rfl).mp ?_, fun H => H.pow n⟩
  exact H.mono (pow_le_extendSpan h hn) (extendSpan_le_self.mpr h)

lemma unitSpan_mul_iff (h : M ≤ A.toSubmodule) (h' : N ≤ A.toSubmodule) :
    UnitSpan A (M * N) ↔ UnitSpan A M ∧ UnitSpan A N := by
  constructor
  · intro H
    have h₁ : M * N ≤ extendSpan A M := by
      rw [mul_comm]
      exact mul_le_mul' h' le_rfl
    have h₂ : M * N ≤ extendSpan A N := mul_le_mul' h le_rfl
    exact ⟨(unitSpan_extendSpan le_rfl).mp (H.mono h₁ (extendSpan_le_self.mpr h)),
      (unitSpan_extendSpan le_rfl).mp (H.mono h₂ (extendSpan_le_self.mpr h'))⟩
  · exact fun H => H.1.mul H.2

lemma unitSpan_prod_iff (h : ∀ i ∈ u, F i ≤ A.toSubmodule) :
    UnitSpan A (∏ i ∈ u, F i) ↔ ∀ i ∈ u, UnitSpan A (F i) := by
  classical
  refine ⟨?_, UnitSpan.prod⟩
  intro H i hi
  rw [← Finset.mul_prod_erase u F hi] at H
  have h' : ∏ j ∈ u.erase i, F j ≤ A.toSubmodule :=
    prod_le_toSubmodule fun j hj => h j (Finset.mem_of_mem_erase hj)
  exact ((unitSpan_mul_iff (h i hi) h').mp H).1

end OAI.RingTheory.CommonField
end


-- === MODULE OAI.RingTheory.CommonField.Principal ===
section

section

open scoped Pointwise

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {A B : Subalgebra k K} {M N : Submodule k K} {s t : Set K} {x y : K}

variable {ι : Type*} {u : Finset ι} {F : ι → Submodule k K} {n : ℕ}

lemma principal_congr (h : extendSpan A M = extendSpan A N) : Principal A M ↔ Principal A N := by
  rw [Principal, Principal, h]

lemma Principal.extend (h : Principal A M) (hle : A ≤ B) : Principal B M := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, extendSpan_eq_principalSpan_of_le hle hx⟩

lemma principal_extendSpan (h : A ≤ B) : Principal B (extendSpan A M) ↔ Principal B M :=
  principal_congr (extendSpan_trans h _)

lemma UnitSpan.principal (h : UnitSpan A M) : Principal A M :=
  ⟨1, h.eq.trans (principalSpan_one A).symm⟩

lemma principal_zero (A : Subalgebra k K) : Principal A 0 :=
  ⟨0, (extendSpan_zero A).trans (principalSpan_zero A).symm⟩

lemma principal_one (A : Subalgebra k K) : Principal A 1 :=
  (unitSpan_one A).principal

lemma principal_span_singleton (A : Subalgebra k K) (x : K) : Principal A (k ∙ x) :=
  ⟨x, rfl⟩

lemma principal_principalSpan (A : Subalgebra k K) (x : K) : Principal A (principalSpan A x) :=
  ⟨x, (stable_principalSpan A x).eq⟩

lemma Principal.mul (h : Principal A M) (h' : Principal A N) : Principal A (M * N) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h'
  exact ⟨x * y, mul_principalSpan hx hy⟩

lemma Principal.pow (h : Principal A M) (n : ℕ) : Principal A (M ^ n) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x ^ n, pow_principalSpan hx n⟩

lemma Principal.prod (h : ∀ i ∈ u, Principal A (F i)) :
    Principal A (∏ i ∈ u, F i) :=
  Finset.prod_induction F (Principal A) (fun _ _ => Principal.mul) (principal_one _) h

lemma Principal.finitelyGenerated (h : Principal A M) : FinitelyGenerated A M := by
  obtain ⟨x, hx⟩ := h
  exact ⟨{x}, Set.finite_singleton x, hx⟩

lemma principalSpan_mul_inv (A : Subalgebra k K) (hx : x ≠ 0) :
    principalSpan A x * principalSpan A x⁻¹ = A.toSubmodule := by
  rw [← principalSpan_mul, mul_inv_cancel₀ hx, principalSpan_one]

lemma Principal.mul_iff (h : Principal A M) (hne : M ≠ 0) :
    Principal A (M * N) ↔ Principal A N := by
  refine ⟨?_, h.mul⟩
  intro h'
  obtain ⟨x, hx⟩ := h
  have hu : UnitSpan A (M * (k ∙ x⁻¹)) := by
    rw [UnitSpan, extendSpan_mul, hx, extendSpan_span_singleton,
      principalSpan_mul_inv _ (generator_ne_zero hx hne)]
  rw [← principal_congr (hu.extendSpan_mul_cancel_left N), mul_right_comm]
  exact h'.mul (principal_span_singleton _ _)

lemma div_eq_principalSpan (h : extendSpan A M = principalSpan A x) (hx : x ≠ 0) :
    A.toSubmodule / M = principalSpan A x⁻¹ := by
  rw [← (stable_self A).div_extendSpan M, h]
  apply le_antisymm
  · intro y hy
    rw [mem_principalSpan_iff_div_mem (inv_ne_zero hx), div_inv_eq_mul]
    exact Submodule.mem_div_iff_forall_mul_mem.mp hy _ (mem_principalSpan_self _ _)
  · rw [Submodule.le_div_iff_mul_le, mul_comm, principalSpan_mul_inv A hx]

lemma Principal.mul_div (h : Principal A M) (hne : M ≠ 0) :
    M * (A.toSubmodule / M) = A.toSubmodule := by
  rw [← (((stable_self A).div M).mul_right M).eq]
  obtain ⟨x, hx⟩ := h
  have h0 := generator_ne_zero hx hne
  rw [extendSpan_mul_left, hx, div_eq_principalSpan hx h0, principalSpan_mul_inv A h0]

lemma Principal.div (h : Principal A M) (hne : M ≠ 0) :
    Principal A (A.toSubmodule / M) := by
  obtain ⟨x, hx⟩ := h
  rw [div_eq_principalSpan hx (generator_ne_zero hx hne)]
  exact principal_principalSpan _ _

lemma Principal.extendSpan_mul_cancel (h : Principal A M) (hne : M ≠ 0)
    {P : Submodule k K} :
    extendSpan A (M * N) ≤ extendSpan A (M * P) ↔ extendSpan A N ≤ extendSpan A P := by
  obtain ⟨x, hx⟩ := h
  rw [extendSpan_mul_left, extendSpan_mul_left, hx]
  constructor
  · intro h' y hy
    rw [← mul_mem_principalSpan_mul_iff (generator_ne_zero hx hne)] at hy ⊢
    exact h' hy
  · intro h' y hy
    obtain ⟨z, hz, rfl⟩ := mem_principalSpan_mul.mp hy
    exact mem_principalSpan_mul.mpr ⟨z, h' hz, rfl⟩

lemma principalSpan_unit_mul (x : K) {r : A} (hr : IsUnit r) :
    principalSpan A ((r : K) * x) = principalSpan A x := by
  obtain ⟨r', hr'⟩ := hr.exists_left_inv
  have e : (r' : K) * r = 1 := congrArg (fun a : A => (a : K)) hr'
  apply le_antisymm
  · exact (stable_principalSpan ..).principalSpan_le.mpr (mem_principalSpan.mpr ⟨_, r.prop, rfl⟩)
  · exact (stable_principalSpan ..).principalSpan_le.mpr
      (mem_principalSpan.mpr ⟨_, r'.prop, by rw [← mul_assoc, e, one_mul]⟩)

section Local

variable [IsLocalRing A]

lemma Principal.exists_mem_of_ringSpan (h : Principal A M)
    (hs : extendSpan A M = ringSpan A s) (hne : M ≠ 0) :
    ∃ y ∈ s, extendSpan A M = principalSpan A y := by
  obtain ⟨x, hx⟩ := h
  let I := IsLocalRing.maximalIdeal A
  by_contra hn
  
  have hle : ringSpan A s ≤ ofIdeal I * (k ∙ x) := by
    rw [((stable_ofIdeal I).mul_left _).ringSpan_le]
    intro y hy
    have hy' : y ∈ principalSpan A x := by
      rw [← hx, hs]
      exact mem_ringSpan A hy
    obtain ⟨r, hr, rfl⟩ := mem_principalSpan.mp hy'
    have hi : (⟨r, hr⟩ : A) ∈ I := by
      intro hu
      exact hn ⟨_, hy, hx.trans (principalSpan_unit_mul x hu).symm⟩
    exact Submodule.mul_mem_mul (coe_mem_ofIdeal.mpr hi) (Submodule.mem_span_singleton_self _)
  rw [← hs, hx] at hle
  
  obtain ⟨r, hr, he⟩ := Submodule.mem_mul_span_singleton.mp (hle (mem_principalSpan_self A x))
  have : r = 1 := mul_right_cancel₀ (generator_ne_zero hx hne) (he.trans (one_mul x).symm)
  rw [this] at hr
  have hi : (1 : A) ∈ I := coe_mem_ofIdeal.mp hr
  exact hi isUnit_one

lemma Principal.exists_mem (h : Principal A M) :
    ∃ x ∈ M, extendSpan A M = principalSpan A x := by
  rcases eq_or_ne M 0 with rfl | hne
  · exact ⟨0, zero_mem _, (extendSpan_zero A).trans (principalSpan_zero A).symm⟩
  · exact h.exists_mem_of_ringSpan (ringSpan_coe A M).symm hne

lemma Principal.exists_mem_ne_zero (h : Principal A M) (hne : M ≠ 0) :
    ∃ x ∈ M, x ≠ 0 ∧ extendSpan A M = principalSpan A x := by
  obtain ⟨x, hx, hx'⟩ := h.exists_mem
  exact ⟨x, hx, generator_ne_zero hx' hne, hx'⟩

lemma Principal.of_mul_left (h : Principal A (M * N)) (hne : M ≠ 0) :
    Principal A N := by
  rcases eq_or_ne N 0 with rfl | hn
  · exact principal_zero A
  have hs : extendSpan A (M * N) = ringSpan A ((M : Set K) * (N : Set K)) := by
    rw [ringSpan, ← Submodule.mul_def]
  have h0 := mul_ne_zero hne hn
  
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, hxy⟩ := h.exists_mem_of_ringSpan hs h0
  have hx0 := left_ne_zero_of_mul (generator_ne_zero hxy h0)
  refine ⟨y, extendSpan_eq_principalSpan.mpr ⟨mem_extendSpan A hy, ?_⟩⟩
  intro z hz
  have hz' := mem_extendSpan A (Submodule.mul_mem_mul (show x ∈ M from hx) hz)
  rw [hxy] at hz'
  obtain ⟨r, hr, he⟩ := mem_principalSpan.mp hz'
  rw [mul_left_comm r x] at he
  exact mem_principalSpan.mpr ⟨r, hr, mul_left_cancel₀ hx0 he⟩

lemma Principal.of_mul_right (h : Principal A (M * N)) (hne : N ≠ 0) :
    Principal A M := by
  rw [mul_comm] at h
  exact h.of_mul_left hne

lemma Principal.of_dvd (h : Principal A M) (hd : N ∣ M) (hne : M ≠ 0) :
    Principal A N := by
  obtain ⟨_, rfl⟩ := hd
  exact h.of_mul_right (right_ne_zero_of_mul hne)

lemma principal_mul_iff (h : M ≠ 0) (h' : N ≠ 0) :
    Principal A (M * N) ↔ Principal A M ∧ Principal A N :=
  ⟨fun hp => ⟨hp.of_mul_right h', hp.of_mul_left h⟩, fun hp => hp.1.mul hp.2⟩

lemma principal_prod_iff (h : ∀ i ∈ u, F i ≠ 0) :
    Principal A (∏ i ∈ u, F i) ↔ ∀ i ∈ u, Principal A (F i) :=
  ⟨fun hp _ hi => hp.of_dvd (Finset.dvd_prod_of_mem F hi) (Finset.prod_ne_zero_iff.mpr h),
    Principal.prod⟩

lemma Principal.of_pow (h : Principal A (M ^ n)) (hn : n ≠ 0) :
    Principal A M := by
  rcases eq_or_ne M 0 with rfl | hne
  · exact principal_zero A
  · exact h.of_dvd (dvd_pow_self M hn) (pow_ne_zero n hne)

lemma principal_pow_iff (hn : n ≠ 0) :
    Principal A (M ^ n) ↔ Principal A M :=
  ⟨fun h => h.of_pow hn, fun h => h.pow n⟩

lemma Principal.exists_of_iSup {α : Sort*} {F : α → Submodule k K}
    (h : Principal A (⨆ i, F i)) (hne : (⨆ i, F i) ≠ 0) :
    ∃ i, extendSpan A (⨆ j, F j) = extendSpan A (F i) := by
  have hs : extendSpan A (⨆ i, F i) = ringSpan A (⋃ i, (F i : Set K)) := by
    simp only [extendSpan_iSup, ringSpan_iUnion, ringSpan_coe]
  obtain ⟨x, hx, hx'⟩ := h.exists_mem_of_ringSpan hs hne
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  refine ⟨i, le_antisymm ?_ (extendSpan_mono A (le_iSup F i))⟩
  rw [hx', (stable_extendSpan ..).principalSpan_le]
  exact mem_extendSpan A hi

end Local

end OAI.RingTheory.CommonField
end


-- === MODULE OAI.AlgebraicGeometry.Blowup.LocalRings ===
section

open OAI.RingTheory.CommonField

section

namespace OAI.AlgebraicGeometry.Blowup

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

public structure IsPoint (A : Subalgebra k K) (M : Submodule k K) (R : Subalgebra k K) : Prop where
  le : A ≤ R
  ne_zero : M ≠ 0
  principal : Principal R M
  minimal : ∀ (S : Subalgebra k K) [IsLocalRing S], A ≤ S → Principal S M → DominatedBy S R → R ≤ S

public def chart (A : Subalgebra k K) (M : Submodule k K) (g : K) : Subalgebra k K :=
  A ⊔ Algebra.adjoin k ((· / g) '' M)

variable {A B R S : Subalgebra k K} {M N : Submodule k K} {g x : K}

lemma le_chart (A : Subalgebra k K) (M : Submodule k K) (g : K) :
    A ≤ chart A M g :=
  le_sup_left

lemma chart_le_iff :
    chart A M g ≤ B ↔ A ≤ B ∧ ∀ x ∈ M, x / g ∈ B := by
  rw [chart, sup_le_iff, Algebra.adjoin_le_iff, Set.image_subset_iff]
  exact Iff.rfl

lemma div_mem_chart (A : Subalgebra k K) (g : K) (hx : x ∈ M) :
    x / g ∈ chart A M g :=
  (chart_le_iff.mp le_rfl).2 x hx

lemma chart_le_iff_generator (hg : g ∈ extendSpan A M) (hg0 : g ≠ 0) :
    chart A M g ≤ B ↔ A ≤ B ∧ extendSpan B M = principalSpan B g := by
  rw [chart_le_iff]
  refine and_congr_right fun h ↦ ?_
  rw [extendSpan_eq_principalSpan, and_iff_right (extendSpan_mono₂ h le_rfl hg)]
  exact ⟨fun H x hx ↦ (mem_principalSpan_iff_div_mem hg0).mpr (H x hx),
    fun H _ hx ↦ (mem_principalSpan_iff_div_mem hg0).mp (H hx)⟩

lemma chart_le_iff_span {s : Set K} (hM : extendSpan A M = ringSpan A s) (hg0 : g ≠ 0) :
    chart A M g ≤ B ↔ A ≤ B ∧ ∀ x ∈ s, x / g ∈ B := by
  rw [chart_le_iff]
  refine and_congr_right fun h ↦ ?_
  simp_rw [← mem_principalSpan_iff_div_mem hg0]
  change M ≤ principalSpan B g ↔ s ⊆ principalSpan B g
  have hstable := (stable_principalSpan B g).of_le h
  rw [← hstable.extendSpan_le, hM, hstable.ringSpan_le]

lemma finiteType_chart [Algebra.FiniteType k A] (hm : FinitelyGenerated A M) (hg0 : g ≠ 0) :
    Algebra.FiniteType k (chart A M g) := by
  obtain ⟨s, hs, hM⟩ := hm
  have e : chart A M g = A ⊔ Algebra.adjoin k ((· / g) '' s) := by
    apply eq_of_forall_ge_iff
    intro B
    rw [chart_le_iff_span hM hg0, sup_le_iff, Algebra.adjoin_le_iff,
      Set.image_subset_iff]
    exact Iff.rfl
  rw [← Subalgebra.fg_iff_finiteType, e]
  refine Subalgebra.FG.sup ((Subalgebra.fg_iff_finiteType A).mpr inferInstance) ?_
  exact ⟨(hs.image _).toFinset, by rw [Set.Finite.coe_toFinset]⟩

lemma mem_chart (hM : Stable A M) (hg : g ∈ M) (hg0 : g ≠ 0) :
    x ∈ chart A M g ↔ ∃ n : ℕ, 0 < n ∧ g ^ n * x ∈ M ^ n := by
  constructor
  · have base (x : K) (hx : x ∈ A) : ∃ n : ℕ, 0 < n ∧ g ^ n * x ∈ M ^ n :=
      ⟨1, Nat.zero_lt_one, by rw [pow_one, pow_one]; exact hM.mul_mem_right hg hx⟩
    rw [chart, ← Algebra.adjoin_eq A, ← Algebra.adjoin_union]
    intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨x, hx, rfl⟩
      · exact base _ hx
      · exact ⟨1, Nat.zero_lt_one, by rw [pow_one, pow_one, mul_div_cancel₀ _ hg0]; exact hx⟩
    | algebraMap r => exact base _ (A.algebraMap_mem _)
    | add x y _ _ ih jh =>
      obtain ⟨m, hm, hmx⟩ := ih
      obtain ⟨n, hn, hny⟩ := jh
      refine ⟨m+n, Nat.add_pos_left hm _, ?_⟩
      rw [mul_add]
      apply add_mem
      · rw [add_comm m, pow_add, pow_add, mul_assoc]
        exact Submodule.mul_mem_mul (M.pow_mem_pow hg _) hmx
      · rw [pow_add, pow_add, mul_assoc]
        exact Submodule.mul_mem_mul (M.pow_mem_pow hg _) hny
    | mul x y _ _ ih jh =>
      obtain ⟨m, hm, hmx⟩ := ih
      obtain ⟨n, hn, hny⟩ := jh
      refine ⟨m+n, Nat.add_pos_left hm _, ?_⟩
      rw [pow_add, pow_add, mul_mul_mul_comm]
      exact Submodule.mul_mem_mul hmx hny
  · rintro ⟨n, -, hx⟩
    let B := chart A M g
    have he : extendSpan B M = principalSpan B g :=
      ((chart_le_iff_generator (mem_extendSpan A hg) hg0).mp le_rfl).2
    have hw := mem_extendSpan B hx
    rw [pow_principalSpan he, mem_principalSpan_iff_div_mem (pow_ne_zero _ hg0),
      mul_div_cancel_left₀ _ (pow_ne_zero _ hg0)] at hw
    exact hw

lemma IsPoint.of_localization_of_mem_extendSpan (h : LocalizationOf (chart A M g) R)
    (hg : g ∈ extendSpan A M) (hg0 : g ≠ 0) : IsPoint A M R := by
  obtain ⟨hAR, he⟩ := (chart_le_iff_generator hg hg0).mp h.le
  refine ⟨hAR, ?_, ⟨g, he⟩, fun S _ hAS hp hd ↦ h.minimal ?_ hd⟩
  · rw [← extendSpan_ne_zero (A := R), he]
    exact principalSpan_eq_zero.not.mpr hg0
  · exact (chart_le_iff_generator hg hg0).mpr
      ⟨hAS, hd.generator_descends hp (extendSpan_mono₂ hAS le_rfl hg) he hg0⟩

lemma IsPoint.of_localization (h : LocalizationOf (chart A M g) R) (hg : g ∈ M) (hg0 : g ≠ 0) :
    IsPoint A M R :=
  IsPoint.of_localization_of_mem_extendSpan h (mem_extendSpan A hg) hg0

lemma IsPoint.localizationOf_chart [IsLocalRing R] (h : IsPoint A M R)
    (hg : g ∈ extendSpan A M) (he : extendSpan R M = principalSpan R g) :
    LocalizationOf (chart A M g) R := by
  have hg0 := generator_ne_zero he h.ne_zero
  refine LocalizationOf.of_minimal ((chart_le_iff_generator hg hg0).mpr ⟨h.le, he⟩) ?_
  intro S _ hS
  obtain ⟨hAS, heS⟩ := (chart_le_iff_generator hg hg0).mp hS
  exact h.minimal S hAS ⟨g, heS⟩

lemma IsPoint.of_equiv (h : IsPoint A M R) (hne : N ≠ 0)
    (he : ∀ (S : Subalgebra k K) [IsLocalRing S], A ≤ S → (Principal S M ↔ Principal S N))
    [IsLocalRing R] :
    IsPoint A N R :=
  ⟨h.le, hne, (he _ h.le).mp h.principal, fun S _ hS hp ↦
    h.minimal S hS ((he S hS).mpr hp)⟩

lemma IsPoint.congr [IsLocalRing R] (h : IsPoint A M R) (he : extendSpan A M = extendSpan A N) :
    IsPoint A N R := by
  refine h.of_equiv ?_ ?_
  · rw [← extendSpan_ne_zero (A := A), ← he, extendSpan_ne_zero]
    exact h.ne_zero
  · intro S _ hS
    rw [Principal, Principal, extendSpan_eq_of_le hS he]

lemma IsPoint.mono_left (h : IsPoint A M R) (hAB : A ≤ B) (hBR : B ≤ R) :
    IsPoint B M R :=
  ⟨hBR, h.ne_zero, h.principal, fun S _ hS ↦ h.minimal S (hAB.trans hS)⟩

lemma IsPoint.restrict [IsLocalRing R] (h : IsPoint B M R) (hAB : PreservesLocalizations A B) :
    IsPoint A M R :=
  ⟨hAB.le.trans h.le, h.ne_zero, h.principal, fun S _ hAS hp hd ↦
    h.minimal S (hAB.le_of_dominatedBy h.le hAS hd) hp hd⟩

lemma IsPoint.localizationOf_of_unit [IsLocalRing R] (h : IsPoint A M R) (hle : M ≤ A.toSubmodule)
    (hu : UnitSpan R M) :
    LocalizationOf A R := by
  refine LocalizationOf.of_minimal h.le ?_
  intro S _ hS hd
  have huS := hd.of_unitSpan (fun _ hx ↦ hS (hle hx)) hu
  exact h.minimal S hS ⟨1, by rw [principalSpan_one]; exact huS.eq⟩ hd

lemma IsPoint.of_localization_of_principal (h : LocalizationOf A R) (hne : M ≠ 0) (hp : Principal R M) :
    IsPoint A M R :=
  ⟨h.le, hne, hp, fun _ _ hS _ ↦ h.minimal hS⟩

variable [IsLocalRing R]

lemma IsPoint.exists_localizationOf_chart (h : IsPoint A M R) :
    ∃ g ∈ M, g ≠ 0 ∧ LocalizationOf (chart A M g) R := by
  obtain ⟨g, hg, hg0, he⟩ := h.principal.exists_mem_ne_zero h.ne_zero
  exact ⟨_, hg, hg0, h.localizationOf_chart (mem_extendSpan A hg) he⟩

lemma IsPoint.essFiniteType [Algebra.FiniteType k A] (h : IsPoint A M R) (hm : FinitelyGenerated A M) :
    Algebra.EssFiniteType k R := by
  obtain ⟨g, -, hg0, hloc⟩ := h.exists_localizationOf_chart
  have := finiteType_chart hm hg0
  exact hloc.essFiniteType

lemma IsPoint.pow (h : IsPoint A M R) {n : ℕ} (hn : n ≠ 0) : IsPoint A (M ^ n) R :=
  h.of_equiv (pow_ne_zero _ h.ne_zero) fun _ _ _ ↦ (principal_pow_iff hn).symm

lemma IsPoint.of_pow {n : ℕ} (h : IsPoint A (M ^ n) R) (hn : n ≠ 0) : IsPoint A M R := by
  refine h.of_equiv ?_ fun _ _ _ ↦ principal_pow_iff hn
  rintro rfl
  exact h.ne_zero (zero_pow hn)

lemma exists_point_dominatedBy (h : A ≤ R) (hne : M ≠ 0) (hp : Principal R M) :
    ∃ S : Subalgebra k K, IsLocalRing S ∧ IsPoint A M S ∧ DominatedBy S R := by
  obtain ⟨g, hg, hg0, he⟩ := hp.exists_mem_ne_zero hne
  obtain ⟨_, _, hloc, hd⟩ :=
    exists_localizationOf_dominatedBy ((chart_le_iff_generator (mem_extendSpan A hg) hg0).mpr ⟨h, he⟩)
  exact ⟨_, ‹_›, IsPoint.of_localization hloc hg hg0, hd⟩

end OAI.AlgebraicGeometry.Blowup
end


-- === MODULE OAI.AlgebraicGeometry.IdealSheaf.Stalk ===
section

section

universe u

open CategoryTheory TopologicalSpace

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.IdealSheafData

namespace OAI.AlgebraicGeometry.IdealSheaf

variable {X : Scheme.{u}}

lemma exists_mem_affineOpens (x : X) : ∃ U : X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hu, rfl⟩, hx, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hu⟩, hx⟩

variable (I J : X.IdealSheafData)

public noncomputable def stalk (x : X) : Ideal (X.presheaf.stalk x) :=
  have h : ∃ U : X.affineOpens, x ∈ U.1 := by
    obtain ⟨_, ⟨U, hu, rfl⟩, hx, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨U, hu⟩, hx⟩
  (I.ideal h.choose).map (X.presheaf.germ _ x h.choose_spec).hom

lemma stalk_eq {x : X} {U : X.affineOpens} (hx : x ∈ U.1) :
    stalk I x = (I.ideal U).map (X.presheaf.germ _ x hx).hom := by
  let V := (exists_mem_affineOpens x).choose
  have hxV : x ∈ V.1 := (exists_mem_affineOpens x).choose_spec
  obtain ⟨_, ⟨W₀, hw, rfl⟩, hxW, hW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ (U.1 ⊓ V.1 : X.Opens) from ⟨hx, hxV⟩)
      (U.1 ⊓ V.1).isOpen
  let W : X.affineOpens := ⟨W₀, hw⟩
  have eqn {Z : X.affineOpens} (hz : W ≤ Z) :
      (I.ideal W).map (X.presheaf.germ _ x hxW).hom =
        (I.ideal Z).map (X.presheaf.germ _ x (hz hxW)).hom := by
    rw [← I.map_ideal hz, Ideal.map_map, ← CommRingCat.hom_comp]
    erw [X.presheaf.germ_res]
  have hwu : W ≤ U := fun _ h ↦ (hW h).1
  have hwv : W ≤ V := fun _ h ↦ (hW h).2
  exact (eqn hwv).symm.trans (eqn hwu)

lemma stalk_mul (x : X) : stalk (I * J) x = stalk I x * stalk J x := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  rw [stalk_eq _ hx, stalk_eq _ hx, stalk_eq _ hx, ideal_mul, Pi.mul_apply, Ideal.map_mul]

lemma stalk_one (x : X) : stalk (1 : X.IdealSheafData) x = 1 := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  rw [stalk_eq _ hx]
  simp [Ideal.map_top]

lemma stalk_pow (n : ℕ) (x : X) : stalk (I ^ n) x = stalk I x ^ n := by
  induction n with
  | zero => rw [pow_zero, stalk_one, pow_zero]
  | succ n ih => rw [pow_succ, pow_succ, stalk_mul, ih]

lemma stalk_prod {ι : Type*} (t : Finset ι) (f : ι → X.IdealSheafData) (x : X) :
    stalk (∏ i ∈ t, f i) x = ∏ i ∈ t, stalk (f i) x := by
  classical
  induction t using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, stalk_one]
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, stalk_mul, ih]

lemma mem_support_iff_stalk (x : X) : x ∈ I.support ↔ stalk I x ≠ ⊤ := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  have h : stalk I x ≠ ⊤ ↔ stalk I x ≤ IsLocalRing.maximalIdeal _ :=
    ⟨IsLocalRing.le_maximalIdeal, fun h ↦ ne_top_of_le_ne_top
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top h⟩
  rw [h, stalk_eq I hx, Ideal.map_le_iff_le_comap, mem_support_iff_of_mem hx, X.mem_zeroLocus_iff]
  simp_rw [X.mem_basicOpen _ _ hx]
  exact ⟨fun h _ ha ↦ h _ ha, fun h _ ha ↦ h ha⟩

lemma stalk_eq_top_iff (x : X) : stalk I x = ⊤ ↔ x ∉ I.support := by
  rw [mem_support_iff_stalk I, not_ne_iff]

lemma mem_support_iff_map_stalk {Y : Scheme.{u}} (f : Y ⟶ X) (y : Y) :
    f y ∈ I.support ↔ (stalk I (f y)).map (f.stalkMap y).hom ≠ ⊤ := by
  rw [mem_support_iff_stalk I]
  refine ⟨fun h ↦ ?_, fun h e ↦ h (by rw [e, Ideal.map_top])⟩
  refine ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top ?_
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  exact fun hu ↦ (show ¬ IsUnit a from IsLocalRing.le_maximalIdeal h ha)
    (IsLocalHom.map_nonunit (f := (f.stalkMap y).hom) a hu)

variable {I} [IsIntegral X]

lemma genericPoint_notMem_support (hI : I ≠ ⊥) :
    genericPoint X ∉ I.support := by
  intro h
  apply hI
  apply support_eq_top_iff.mp
  exact top_unique (((genericPoint_spec X).mem_closed_set_iff I.support.isClosed).mp h)

lemma ideal_ne_bot (hI : I ≠ ⊥) (U : X.affineOpens) [Nonempty U.1] : I.ideal U ≠ ⊥ := by
  intro h
  have hx : genericPoint X ∈ U.1 := by
    obtain ⟨x, hx⟩ := Classical.choice (inferInstance : Nonempty U.1)
    exact ((genericPoint_spec X).mem_open_set_iff U.1.isOpen).mpr ⟨x, trivial, hx⟩
  apply genericPoint_notMem_support hI
  rw [mem_support_iff_stalk I, stalk_eq I hx, h, Ideal.map_bot]
  exact bot_ne_top

lemma stalk_ne_bot (hI : I ≠ ⊥) (x : X) : stalk I x ≠ ⊥ := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  rw [stalk_eq I hx, Ne, Ideal.map_eq_bot_iff_of_injective (germ_injective_of_isIntegral X x hx)]
  exact ideal_ne_bot hI U

end OAI.AlgebraicGeometry.IdealSheaf
end


-- === MODULE OAI.AlgebraicGeometry.IdealSheaf.Gluing ===
section

noncomputable section

universe u

namespace OAI.AlgebraicGeometry.IdealSheaf

open CategoryTheory _root_.AlgebraicGeometry
open scoped Topology

variable {X : Scheme.{u}}

private abbrev germ {U : X.Opens} {x : X} (hx : x ∈ U) : Γ(X, U) →+* X.presheaf.stalk x :=
  (X.presheaf.germ _ _ hx).hom

private abbrev res {V U : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

private lemma germ_res {V U : X.Opens} {x : X} (h : V ≤ U) (hx : x ∈ V) (s : Γ(X, U)) :
    germ hx (res h s) = germ (h hx) s :=
  X.presheaf.germ_res_apply (homOfLE h) x hx s

variable (J : ∀ x, Ideal (X.presheaf.stalk x))

private def sections (U : X.Opens) : Ideal Γ(X, U) :=
  ⨅ x, ⨅ hx : x ∈ U, (J x).comap (germ hx)

private lemma mem_sections {U : X.Opens} {s : Γ(X, U)} :
    s ∈ sections J U ↔ ∀ (x : X) (hx : x ∈ U), germ hx s ∈ J x := by
  simp only [sections, Ideal.mem_iInf, Ideal.mem_comap]

private def Realizes {U : X.Opens} (I : Ideal Γ(X, U)) : Prop :=
  ∀ (x : X) (hx : x ∈ U), I.map (germ hx) = J x

variable {J}

private lemma Realizes.map {U : X.Opens} {I : Ideal Γ(X, U)} (hI : Realizes J I)
    {V : X.Opens} (h : V ≤ U) : Realizes J (I.map (res h)) := by
  intro x hx
  have : (germ hx).comp (res h) = germ (h hx) := RingHom.ext (germ_res h hx)
  rw [Ideal.map_map, this, hI]

private lemma Realizes.sections_eq {U : X.Opens} {I : Ideal Γ(X, U)} (hI : Realizes J I)
    (hU : IsAffineOpen U) : sections J U = I := by
  ext s
  rw [mem_sections, hU.mem_ideal_iff]
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦ by rw [← hI x hx]

private lemma Realizes.clear {U : X.Opens} {I : Ideal Γ(X, U)} (hI : Realizes J I)
    (hU : IsAffineOpen U) (f s : Γ(X, U))
    (h : ∀ (x : X) (hx : x ∈ X.basicOpen f), germ (X.basicOpen_le f hx) s ∈ J x) :
    ∃ n : ℕ, ∀ (x : X) (hx : x ∈ U), germ hx (f ^ n * s) ∈ J x := by
  have hs : res (X.basicOpen_le f) s ∈ I.map (res (X.basicOpen_le f)) := by
    rw [← (hI.map (X.basicOpen_le f)).sections_eq (hU.basicOpen f), mem_sections]
    intro x hx
    rw [germ_res]
    exact h x hx
  have := hU.isLocalization_basicOpen f
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers f) Γ(X, X.basicOpen f) I s).mp hs
  exact ⟨n, fun x hx ↦ (hI x hx).le (Ideal.mem_map_of_mem _ hn)⟩

private def Local (J : ∀ x, Ideal (X.presheaf.stalk x)) : Prop :=
  ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧ ∃ I : Ideal Γ(X, U), Realizes J I

private lemma Local.clear (hJ : Local J)
    {U : X.Opens} (hU : IsAffineOpen U) (f s : Γ(X, U))
    (h : ∀ (x : X) (hx : x ∈ X.basicOpen f), germ (X.basicOpen_le f hx) s ∈ J x) :
    ∃ n : ℕ, f ^ n * s ∈ sections J U := by
  suffices ∃ n : ℕ, ∀ x ∈ (U : Set X), ∀ hx : x ∈ U, germ hx (f ^ n * s) ∈ J x by
    obtain ⟨n, hn⟩ := this
    exact ⟨n, (mem_sections J).mpr (fun x hx ↦ hn x hx hx)⟩
  refine hU.isCompact.induction_on ⟨0, fun _ hx ↦ hx.elim⟩ ?_ ?_ ?_
  · rintro _ _ hle ⟨n, hn⟩
    exact ⟨n, fun x hx ↦ hn x (hle hx)⟩
  · rintro _ _ ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rintro x (hx | hx) hx'
    · rw [add_comm, pow_add, mul_assoc, map_mul]
      exact Ideal.mul_mem_left _ _ (hn x hx hx')
    · rw [pow_add, mul_assoc, map_mul]
      exact Ideal.mul_mem_left _ _ (hm x hx hx')
  · intro x hx
    obtain ⟨W, hxW, I, hI⟩ := hJ x
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hle⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ (U ⊓ W : X.Opens) from ⟨hx, hxW⟩) (U ⊓ W).isOpen
    have h₁ : V ≤ U := fun _ h' ↦ (hle h').1
    have h₂ : V ≤ W := fun _ h' ↦ (hle h').2
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (V.isOpen.mem_nhds hxV), ?_⟩
    obtain ⟨n, hn⟩ := (hI.map h₂).clear hV (res h₁ f) (res h₁ s) fun y hy ↦ by
      rw [germ_res]
      exact h y (X.basicOpen_restrict (homOfLE h₁) f hy)
    refine ⟨n, fun y hy hy' ↦ ?_⟩
    rw [← germ_res h₁ hy, map_mul (res h₁), map_pow]
    exact hn y hy

private lemma Local.map_sections (hJ : Local J)
    {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U)) :
    (sections J U).map (res (X.basicOpen_le f)) = sections J (X.basicOpen f) := by
  apply le_antisymm
  · refine Ideal.map_le_iff_le_comap.mpr fun s hs ↦ ?_
    rw [Ideal.mem_comap, mem_sections]
    intro x hx
    rw [germ_res]
    exact (mem_sections J).mp hs x _
  · intro t ht
    have := hU.isLocalization_basicOpen f
    obtain ⟨s, d, rfl⟩ := IsLocalization.exists_mk'_eq (.powers f) t
    have hs : res (X.basicOpen_le f) s ∈ sections J (X.basicOpen f) := by
      change algebraMap _ _ s ∈ _
      rw [← IsLocalization.mk'_spec' _ s d]
      exact Ideal.mul_mem_left _ _ ht
    obtain ⟨n, hn⟩ := hJ.clear hU f s fun x hx ↦ by
      rw [← germ_res (X.basicOpen_le f) hx]
      exact (mem_sections J).mp hs x hx
    exact (IsLocalization.mk'_mem_map_algebraMap_iff _ _ _ _ _).mpr ⟨_, ⟨n, rfl⟩, hn⟩

theorem exists_of_stalks_agree {ι : Type*} (U : ι → X.affineOpens)
    (cov : ∀ x : X, ∃ i, x ∈ (U i).1)
    (I : ∀ i, Ideal Γ(X, U i))
    (compatible : ∀ i j (x : X) (hi : x ∈ (U i).1) (hj : x ∈ (U j).1),
      (I i).map (X.presheaf.germ _ _ hi).hom = (I j).map (X.presheaf.germ _ _ hj).hom) :
    ∃ J : X.IdealSheafData, ∀ i, J.ideal (U i) = I i := by
  choose idx hidx using cov
  let P (x : X) := (I (idx x)).map (germ (hidx x))
  have hI (i : ι) : Realizes P (I i) := fun x hx ↦ compatible i _ x hx _
  have hP : Local P := fun x ↦ ⟨_, hidx x, _, hI (idx x)⟩
  refine ⟨{
    ideal := fun V ↦ sections P V.1
    map_ideal_basicOpen := fun V ↦ hP.map_sections V.2
  }, fun i ↦ (hI i).sections_eq (U i).2⟩

end OAI.AlgebraicGeometry.IdealSheaf
end


-- === MODULE OAI.RingTheory.LocalAlgebra.Parameters ===
section

section

open IsLocalRing

namespace OAI.RingTheory.LocalAlgebra

variable {ι κ R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

public def PartialParameters (x : ι → R) : Prop :=
  ∃ h : ∀ i, x i ∈ maximalIdeal R, LinearIndependent (ResidueField R)
    (fun i => (maximalIdeal R).toCotangent ⟨x i, h i⟩)

namespace PartialParameters

variable {x : ι → R}

lemma mem (hx : PartialParameters x) : ∀ i, x i ∈ maximalIdeal R := hx.choose

lemma linearIndependent (hx : PartialParameters x) : LinearIndependent (ResidueField R)
    (fun i => (maximalIdeal R).toCotangent ⟨x i, hx.mem i⟩) :=
  hx.choose_spec

lemma comp (hx : PartialParameters x) (f : κ → ι) (hf : Function.Injective f) :
    PartialParameters (fun i => x (f i)) :=
  ⟨fun _ => hx.mem _, hx.linearIndependent.comp f hf⟩

lemma notMem_sq (hx : PartialParameters x) (i : ι) : x i ∉ maximalIdeal R ^ 2 :=
  fun h => hx.linearIndependent.ne_zero i (((maximalIdeal R).toCotangent_eq_zero _).mpr h)

lemma ne_zero (hx : PartialParameters x) (i : ι) : x i ≠ 0 := by
  intro h
  apply hx.notMem_sq i
  rw [h]
  exact zero_mem _

lemma finite [IsNoetherianRing R] (hx : PartialParameters x) : Finite ι :=
  hx.linearIndependent.finite

lemma empty [IsEmpty ι] (x : ι → R) : PartialParameters x :=
  ⟨isEmptyElim, linearIndependent_empty_type⟩

lemma singleton [Unique ι] {a : R} (ha : a ∈ maximalIdeal R) (ha' : a ∉ maximalIdeal R ^ 2) :
    PartialParameters (fun _ : ι => a) :=
  ⟨fun _ => ha, linearIndependent_unique_iff.mpr fun h =>
    ha' (((maximalIdeal R).toCotangent_eq_zero _).mp h)⟩

lemma span_le (hx : PartialParameters x) : Ideal.span (Set.range x) ≤ maximalIdeal R :=
  Ideal.span_le.mpr <| Set.range_subset_iff.mpr hx.mem

lemma span_ne_top (hx : PartialParameters x) : Ideal.span (Set.range x) ≠ ⊤ :=
  ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hx.span_le

private lemma sum_criterion (hx : ∀ i, x i ∈ maximalIdeal R) (s : Finset ι) (g : ι → R) :
    (∑ i ∈ s, residue R (g i) • (maximalIdeal R).toCotangent ⟨x i, hx i⟩) = 0 ↔
      (∑ i ∈ s, g i * x i) ∈ maximalIdeal R ^ 2 := by
  have hr (a : R) (v : CotangentSpace R) : residue R a • v = a • v :=
    IsScalarTower.algebraMap_smul (ResidueField R) _ _
  simp_rw [hr, ← map_smul, ← map_sum, Ideal.toCotangent_eq_zero, Submodule.coe_sum]
  rfl

lemma coeff_mem (hx : PartialParameters x) (s : Finset ι) (g : ι → R)
    (h : (∑ i ∈ s, g i * x i) ∈ maximalIdeal R ^ 2) : ∀ i ∈ s, g i ∈ maximalIdeal R :=
  fun i hi => (residue_eq_zero_iff _).mp ((linearIndependent_iff'.mp hx.linearIndependent)
    s (fun i => residue R (g i)) ((sum_criterion hx.mem s g).mpr h) i hi)

lemma of_coeff_mem (hx : ∀ i, x i ∈ maximalIdeal R)
    (h : ∀ (s : Finset ι) (g : ι → R),
      (∑ i ∈ s, g i * x i) ∈ maximalIdeal R ^ 2 → ∀ i ∈ s, g i ∈ maximalIdeal R) :
    PartialParameters x := by
  refine ⟨hx, linearIndependent_iff'.mpr ?_⟩
  intro s g
  choose g' eqn using fun i => residue_surjective (g i)
  simp_rw [← eqn, sum_criterion, residue_eq_zero_iff]
  exact h s g'

lemma coeff_mem_univ [Fintype ι] (hx : PartialParameters x) (g : ι → R)
    (h : (∑ i, g i * x i) ∈ maximalIdeal R ^ 2) : ∀ i, g i ∈ maximalIdeal R :=
  fun i => hx.coeff_mem _ g h i (Finset.mem_univ _)

lemma of_coeff_mem_univ [Fintype ι] (hx : ∀ i, x i ∈ maximalIdeal R)
    (h : ∀ g : ι → R, (∑ i, g i * x i) ∈ maximalIdeal R ^ 2 → ∀ i, g i ∈ maximalIdeal R) :
    PartialParameters x := by
  refine ⟨hx, Fintype.linearIndependent_iff.mpr ?_⟩
  intro g
  choose g' eqn using fun i => residue_surjective (g i)
  simp_rw [← eqn, sum_criterion, residue_eq_zero_iff]
  exact h g'

lemma of_map (f : R →+* S) [IsLocalHom f] (hx : PartialParameters (fun i => f (x i))) :
    PartialParameters x := by
  refine of_coeff_mem (fun i => ?_) ?_
  · rw [← maximalIdeal_comap f]
    exact hx.mem i
  intro s g h i hi
  have m := Ideal.mem_map_of_mem f h
  rw [Ideal.map_pow, map_sum] at m
  simp_rw [map_mul] at m
  rw [← maximalIdeal_comap f]
  exact hx.coeff_mem s (fun i => f (g i)) (Ideal.pow_right_mono (map_maximalIdeal_le f) 2 m) i hi

lemma map_equiv (hx : PartialParameters x) (e : R ≃+* S) : PartialParameters (fun i => e (x i)) := by
  apply of_map (e.symm : S →+* R)
  simpa using hx

lemma of_associated (hx : PartialParameters x) {y : ι → R} (h : ∀ i, Associated (x i) (y i)) :
    PartialParameters y := by
  refine of_coeff_mem (fun i => Ideal.mem_of_dvd _ (h i).dvd (hx.mem i)) ?_
  choose u hu using h
  intro s g h' i hi
  have hsum : ∀ j, g j * (u j : R) * x j = g j * y j := fun j => by
    rw [mul_assoc, mul_comm (u j : R), hu]
  have := hx.coeff_mem s (fun j => g j * (u j : R)) (by simpa only [hsum] using h') i hi
  simpa using (maximalIdeal R).mul_mem_right (↑(u i)⁻¹) this

lemma not_dvd (hx : PartialParameters x) {i j : ι} (hne : i ≠ j) : ¬ (x i ∣ x j) := by
  classical
  rintro ⟨a, ha⟩
  have := hx.coeff_mem {i, j} (fun k => if k = i then -a else 1)
    (by simp [hne, Ne.symm hne, ha, mul_comm (x i) a]) j (by simp)
  simp [Ne.symm hne] at this

lemma not_associated (hx : PartialParameters x) {i j : ι} (hne : i ≠ j) :
    ¬ Associated (x i) (x j) :=
  fun h => hx.not_dvd hne h.dvd

lemma injective (hx : PartialParameters x) : Function.Injective x :=
  fun _ _ h => by_contra fun h' => hx.not_dvd h' (dvd_of_eq h)

lemma of_sub_mem_sq (hx : PartialParameters x) {y : ι → R}
    (h : ∀ i, y i - x i ∈ maximalIdeal R ^ 2) : PartialParameters y := by
  have hy (i) : y i ∈ maximalIdeal R :=
    sub_add_cancel (y i) (x i) ▸ add_mem (Ideal.pow_le_self two_ne_zero (h i)) (hx.mem i)
  refine ⟨hy, ?_⟩
  have e : ∀ i, (maximalIdeal R).toCotangent ⟨y i, hy i⟩ =
      (maximalIdeal R).toCotangent ⟨x i, hx.mem i⟩ :=
    fun i => (maximalIdeal R).toCotangent_eq.mpr (h i)
  rw [funext e]
  exact hx.linearIndependent

end PartialParameters
end OAI.RingTheory.LocalAlgebra
end


-- === MODULE OAI.RingTheory.LocalAlgebra.Regular ===
section

section

open Function IsLocalRing

namespace OAI.RingTheory.LocalAlgebra

public noncomputable def embeddingDim (R : Type*) [CommRing R] [IsLocalRing R] : ℕ :=
  Module.finrank (ResidueField R) (CotangentSpace R)

section

variable {ι κ R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable {x : ι → R} {I : Ideal R}

namespace PartialParameters

lemma sum_lift [Finite ι] [Finite κ] (hx : PartialParameters x) (f : R →+* S) [IsLocalHom f]
    (hk : ∀ i, f (x i) = 0) {y : κ → R} (hy : PartialParameters (fun j => f (y j))) :
    PartialParameters (Sum.elim x y) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  have hy' := of_map f hy
  apply of_coeff_mem_univ
  · rintro (i | j)
    · exact hx.mem i
    · exact hy'.mem j
  intro c h
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have hc (j : κ) : c (.inr j) ∈ maximalIdeal R := by
    have := Ideal.mem_map_of_mem f h
    simp only [map_add, map_sum, map_mul, hk, mul_zero, Finset.sum_const_zero,
      zero_add, Ideal.map_pow] at this
    rw [← maximalIdeal_comap f]
    exact hy.coeff_mem_univ (fun j => f (c (.inr j)))
      (Ideal.pow_right_mono (map_maximalIdeal_le f) 2 this) j
  have t : (∑ j, c (.inr j) * y j) ∈ maximalIdeal R ^ 2 := by
    rw [pow_two]
    exact sum_mem fun j _ => Ideal.mul_mem_mul (hc j) (hy'.mem j)
  rintro (i | j)
  · exact hx.coeff_mem_univ (fun i => c (.inl i)) ((Ideal.add_mem_iff_left _ t).mp h) i
  · exact hc j

lemma local_quotient (hx : PartialParameters x) :
    IsLocalRing (R ⧸ Ideal.span (Set.range x)) := by
  have := Ideal.Quotient.nontrivial_iff.mpr hx.span_ne_top
  exact of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

lemma sum_singleton [Finite ι] (hx : PartialParameters x) {a : R} (ha : a ∈ maximalIdeal R)
    (ha' : a ∉ maximalIdeal R ^ 2 ⊔ Ideal.span (Set.range x)) :
    PartialParameters (Sum.elim x (fun _ : Unit => a)) := by
  have := hx.local_quotient
  let f := Ideal.Quotient.mk (Ideal.span (Set.range x))
  have hf : Surjective f := Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective f hf
  apply hx.sum_lift f
  · exact fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  apply singleton (map_nonunit f a ha)
  rw [← map_maximalIdeal_of_surjective f hf, ← Ideal.map_pow, ← Ideal.mem_comap,
    Ideal.comap_map_of_surjective' f hf, Ideal.mk_ker]
  exact ha'

variable [IsNoetherianRing R]

lemma card_le_embeddingDim (hx : PartialParameters x) : Nat.card ι ≤ embeddingDim R := by
  have := hx.finite
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  exact hx.linearIndependent.fintype_card_le_finrank

end PartialParameters

variable [IsNoetherianRing R]

lemma exists_partialParameters_in_ideal (hI : I ≠ ⊤) :
    ∃ (n : ℕ) (x : Fin n → R), PartialParameters x ∧ Ideal.span (Set.range x) ≤ I ∧
      I ≤ maximalIdeal R ^ 2 ⊔ Ideal.span (Set.range x) := by
  let t : Set ℕ := {n | ∃ x : Fin n → R, PartialParameters x ∧ ∀ i, x i ∈ I}
  have ht : t.Nonempty := ⟨0, Fin.elim0, .empty _, isEmptyElim⟩
  have hb : BddAbove t := by
    refine ⟨embeddingDim R, ?_⟩
    rintro n ⟨x, hx, -⟩
    simpa only [Nat.card_fin] using hx.card_le_embeddingDim
  obtain ⟨x, hx, hi⟩ := Nat.sSup_mem ht hb
  refine ⟨_, x, hx, Ideal.span_le.mpr (Set.range_subset_iff.mpr hi), ?_⟩
  by_contra h
  obtain ⟨a, ha, ha'⟩ := SetLike.not_le_iff_exists.mp h
  have hy := hx.sum_singleton (le_maximalIdeal hI ha) ha'
  let e : Fin (sSup t + 1) ≃ (Fin (sSup t) ⊕ Unit) := Fintype.equivOfCardEq (by simp)
  refine (Nat.lt_succ_self (sSup t)).not_ge (le_csSup hb ⟨_, hy.comp e e.injective, ?_⟩)
  intro i
  cases e i with
  | inl j => exact hi j
  | inr _ => exact ha

private lemma span_eq_of_sup_sq_eq (hI : I ⊓ maximalIdeal R ^ 2 ≤ maximalIdeal R * I)
    {J : Ideal R} (hJ : J ≤ I) (h : I ≤ maximalIdeal R ^ 2 ⊔ J) : J = I := by
  apply le_antisymm hJ
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (jacobson_eq_maximalIdeal _ bot_ne_top).ge ?_
  rw [sup_comm, smul_eq_mul]
  refine le_trans ?_ (sup_le_sup hI (le_refl J))
  rw [inf_sup_assoc_of_le _ hJ]
  exact le_inf le_rfl h

lemma PartialParameters.span_eq_of_sq (hx : PartialParameters x)
    (h : maximalIdeal R ≤ maximalIdeal R ^ 2 ⊔ Ideal.span (Set.range x)) :
    Ideal.span (Set.range x) = maximalIdeal R :=
  span_eq_of_sup_sq_eq (by rw [pow_two]; exact inf_le_right) hx.span_le h

lemma PartialParameters.card_eq_embeddingDim (hx : PartialParameters x)
    (h : Ideal.span (Set.range x) = maximalIdeal R) : Nat.card ι = embeddingDim R := by
  apply le_antisymm hx.card_le_embeddingDim
  have := hx.finite
  rw [embeddingDim, ← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, ← h,
    ← Set.ncard_range_of_injective hx.injective]
  exact Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range x)

variable (R) in
lemma exists_partialParameters_span_maximalIdeal :
    ∃ x : Fin (embeddingDim R) → R, PartialParameters x ∧ Ideal.span (Set.range x) = maximalIdeal R := by
  obtain ⟨n, x, hx, -, h⟩ := exists_partialParameters_in_ideal (maximalIdeal.isMaximal R).ne_top
  have he := hx.span_eq_of_sq h
  have : n = embeddingDim R := by simpa using hx.card_eq_embeddingDim he
  subst n
  exact ⟨x, hx, he⟩

namespace PartialParameters

lemma complete_of_surjective (hx : PartialParameters x) (f : R →+* S) (hf : Surjective f)
    (hk : Ideal.span (Set.range x) ≤ RingHom.ker f)
    (hk' : RingHom.ker f ≤ maximalIdeal R ^ 2 ⊔ Ideal.span (Set.range x)) :
    ∃ y : Fin (embeddingDim S) → R, PartialParameters (Sum.elim x y) ∧
      Ideal.span (Set.range (Sum.elim x y)) = maximalIdeal R := by
  have := hx.finite
  have := IsLocalHom.of_surjective f hf
  have := isNoetherianRing_of_surjective R S f hf
  obtain ⟨z, hz, hz'⟩ := exists_partialParameters_span_maximalIdeal S
  choose y hy using fun j => hf (z j)
  have hm : PartialParameters (fun j => f (y j)) := (funext hy).symm ▸ hz
  have hp := hx.sum_lift f (fun i => hk (Ideal.subset_span ⟨i, rfl⟩)) hm
  refine ⟨y, hp, hp.span_eq_of_sq ?_⟩
  let J := Ideal.span (Set.range (Sum.elim x y))
  have hJ : maximalIdeal R ≤ J ⊔ RingHom.ker f := by
    rw [← Ideal.comap_map_of_surjective' f hf, ← Ideal.map_le_iff_le_comap,
      map_maximalIdeal_of_surjective f hf, ← hz', Ideal.span_le]
    refine Set.range_subset_iff.mpr fun j => ?_
    rw [← hy]
    exact Ideal.mem_map_of_mem f (Ideal.subset_span ⟨.inr j, rfl⟩)
  have hX : Ideal.span (Set.range x) ≤ J :=
    Ideal.span_mono (Set.range_subset_iff.mpr fun i => ⟨.inl i, rfl⟩)
  exact hJ.trans (sup_le le_sup_right (hk'.trans (sup_le_sup le_rfl hX)))

lemma card_add_embeddingDim (hx : PartialParameters x) (f : R →+* S) (hf : Surjective f)
    (hk : Ideal.span (Set.range x) ≤ RingHom.ker f)
    (hk' : RingHom.ker f ≤ maximalIdeal R ^ 2 ⊔ Ideal.span (Set.range x)) :
    Nat.card ι + embeddingDim S = embeddingDim R := by
  obtain ⟨_, hp, he⟩ := hx.complete_of_surjective f hf hk hk'
  have := hx.finite
  simpa only [Nat.card_sum, Nat.card_fin] using hp.card_eq_embeddingDim he

lemma card_add_embeddingDim_quotient (hx : PartialParameters x)
    [IsLocalRing (R ⧸ Ideal.span (Set.range x))] :
    Nat.card ι + embeddingDim (R ⧸ Ideal.span (Set.range x)) = embeddingDim R :=
  hx.card_add_embeddingDim (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    Ideal.mk_ker.ge (Ideal.mk_ker.le.trans le_sup_right)

lemma extend (hx : PartialParameters x) :
    ∃ (n : ℕ) (y : Fin n → R), PartialParameters (Sum.elim x y) ∧
      Ideal.span (Set.range (Sum.elim x y)) = maximalIdeal R := by
  have := hx.local_quotient
  exact ⟨_, hx.complete_of_surjective (Ideal.Quotient.mk (Ideal.span (Set.range x)))
    Ideal.Quotient.mk_surjective Ideal.mk_ker.ge (Ideal.mk_ker.le.trans le_sup_right)⟩

lemma span_inf_sq_le (hx : PartialParameters x) :
    Ideal.span (Set.range x) ⊓ maximalIdeal R ^ 2 ≤ maximalIdeal R * Ideal.span (Set.range x) := by
  have := hx.finite
  let := Fintype.ofFinite ι
  intro a ha
  obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun _ |>.mp ha.1
  have hm := hx.coeff_mem_univ c ha.2
  exact sum_mem fun i _ => Ideal.mul_mem_mul (hm i) (Ideal.subset_span ⟨i, rfl⟩)

end PartialParameters
end

variable (R : Type*) [CommRing R] [IsRegularLocalRing R] in
lemma embeddingDim_eq_ringKrullDim : (embeddingDim R : WithBot ℕ∞) = ringKrullDim R :=
  (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance

variable {ι R : Type*} [CommRing R] [IsRegularLocalRing R] {x : ι → R}

variable (R) in
lemma maximalIdeal_height_eq_embeddingDim : (maximalIdeal R).height = embeddingDim R := by
  rw [← WithBot.coe_inj, maximalIdeal_height_eq_ringKrullDim,
    WithBot.coe_natCast, embeddingDim_eq_ringKrullDim]

lemma PartialParameters.regular_quotient (hx : PartialParameters x) :
    IsRegularLocalRing (R ⧸ Ideal.span (Set.range x)) := by
  have := hx.local_quotient
  have := hx.finite
  have h := Ideal.height_le_height_add_encard_of_subset _ (Ideal.span_le.mp hx.span_le)
  rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, maximalIdeal_height_eq_embeddingDim R,
    ← (Set.finite_range x).cast_ncard_eq, Set.ncard_range_of_injective hx.injective,
    ← hx.card_add_embeddingDim_quotient, Nat.cast_add, add_comm, ENat.add_le_add_iff_right
      (ENat.natCast_ne_top _)] at h
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
    ← maximalIdeal_height_eq_ringKrullDim, ← WithBot.coe_natCast, WithBot.coe_le_coe]
  exact h

private lemma exists_parameter_avoiding_minimalPrimes (hpos : 0 < embeddingDim R) :
    ∃ a ∈ maximalIdeal R, a ∉ maximalIdeal R ^ 2 ∧ ∀ p ∈ minimalPrimes R, a ∉ p := by
  let I := maximalIdeal R ^ 2
  have hn : ¬ (maximalIdeal R : Set R) ⊆ ⋃ p ∈ insert I (minimalPrimes R), (p : Set R) := by
    rw [Ideal.subset_union_prime_finite (f := fun p => p)
      ((minimalPrimes.finite_of_isNoetherianRing R).insert I) I I]
    · rintro ⟨p, hp, h⟩
      rcases hp with rfl | hp
      · obtain ⟨_, hx, -⟩ := exists_partialParameters_span_maximalIdeal R
        exact hx.notMem_sq ⟨0, hpos⟩ (h (hx.mem _))
      · have he := le_antisymm h (le_maximalIdeal hp.1.1.ne_top)
        subst p
        have := Ideal.height_eq_zero_iff.mpr hp
        rw [maximalIdeal_height_eq_embeddingDim, Nat.cast_eq_zero] at this
        exact hpos.ne' this
    · rintro p (rfl | hp) h -
      · exact (h rfl).elim
      · exact hp.1.1
  obtain ⟨a, ha, h⟩ := Set.not_subset.mp hn
  simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists] at h
  exact ⟨a, ha, h I (Set.mem_insert _ _), fun p hp => h p (Set.mem_insert_of_mem _ hp)⟩

lemma regular_quotient_singleton {a : R} (ha : a ∈ maximalIdeal R)
    (ha' : a ∉ maximalIdeal R ^ 2) :
    ∃ _ : IsRegularLocalRing (R ⧸ Ideal.span {a}),
      1 + embeddingDim (R ⧸ Ideal.span {a}) = embeddingDim R := by
  rw [← Set.range_const (ι := Unit)]
  have hx := PartialParameters.singleton (ι := Unit) ha ha'
  have := hx.regular_quotient
  exact ⟨this, by simpa using hx.card_add_embeddingDim_quotient⟩

variable (R) in

theorem regular_isDomain : IsDomain R := by
  induction he : embeddingDim R using Nat.strong_induction_on generalizing R with
  | h n ih =>
    rcases Nat.eq_zero_or_pos (embeddingDim R) with h | h
    · exact (finrank_cotangentSpace_eq_zero_iff.mp h).isDomain
    obtain ⟨a, ha, ha', ht⟩ := exists_parameter_avoiding_minimalPrimes h
    obtain ⟨_, he'⟩ := regular_quotient_singleton ha ha'
    have hprime : (Ideal.span {a}).IsPrime := by
      rw [← Ideal.Quotient.isDomain_iff_prime]
      apply ih _ _ _ rfl
      omega
    
    obtain ⟨p, hp, hpa⟩ := Ideal.exists_minimalPrimes_le (J := Ideal.span {a}) bot_le
    have hp' : p.IsPrime := hp.1.1
    
    have : p = ⊥ := by
      refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ p (IsNoetherian.noetherian _)
        ?_ (jacobson_eq_maximalIdeal _ bot_ne_top).ge
      intro b hb
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp (hpa hb)
      exact Ideal.mul_mem_mul ha ((hp'.mem_or_mem hb).resolve_left (ht p hp))
    subst p
    exact IsDomain.of_bot_isPrime R

lemma PartialParameters.isPrime_span (hx : PartialParameters x) : (Ideal.span (Set.range x)).IsPrime := by
  rw [← Ideal.Quotient.isDomain_iff_prime]
  have := hx.regular_quotient
  exact regular_isDomain _

lemma PartialParameters.prime (hx : PartialParameters x) (i : ι) : Prime (x i) := by
  rw [← Ideal.span_singleton_prime (hx.ne_zero i), ← Set.range_const (ι := Unit)]
  exact (hx.comp (fun _ : Unit => i) (injective_of_subsingleton _)).isPrime_span

variable {S : Type*} [CommRing S]

lemma PartialParameters.span_eq_ker [IsRegularLocalRing S] (hx : PartialParameters x)
    (f : R →+* S) (hf : Surjective f)
    (hk : Ideal.span (Set.range x) ≤ RingHom.ker f)
    (hk' : RingHom.ker f ≤ maximalIdeal R ^ 2 ⊔ Ideal.span (Set.range x)) :
    Ideal.span (Set.range x) = RingHom.ker f := by
  have := hx.regular_quotient
  have := regular_isDomain (R ⧸ Ideal.span (Set.range x))
  
  have he := Nat.add_left_cancel ((hx.card_add_embeddingDim f hf hk hk').trans
    hx.card_add_embeddingDim_quotient.symm)
  apply le_antisymm hk
  intro a ha
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  by_contra hne
  let g := Ideal.Quotient.lift _ f (fun _ hb => hk hb)
  have := ringKrullDim_succ_le_of_surjective g
    (Ideal.Quotient.lift_surjective_of_surjective _ _ hf)
    (mem_nonZeroDivisors_of_ne_zero hne) ha
  rw [← embeddingDim_eq_ringKrullDim, ← embeddingDim_eq_ringKrullDim, ← he] at this
  have : embeddingDim S + 1 ≤ embeddingDim S := by exact_mod_cast this
  exact Nat.not_succ_le_self _ this

lemma regular_quotient_iff_exists_partialParameters (f : R →+* S) (hf : Surjective f) :
    IsRegularLocalRing S ↔ ∃ (n : ℕ) (x : Fin n → R),
      PartialParameters x ∧ Ideal.span (Set.range x) = RingHom.ker f := by
  constructor
  · intro h
    obtain ⟨n, x, hx, hk, hk'⟩ := exists_partialParameters_in_ideal (RingHom.ker_ne_top f)
    exact ⟨n, x, hx, hx.span_eq_ker f hf hk hk'⟩
  · rintro ⟨_, x, hx, e⟩
    have : IsRegularLocalRing (R ⧸ RingHom.ker f) := e ▸ hx.regular_quotient
    exact IsRegularLocalRing.of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)

lemma regular_quotient_iff_ker_inf_sq_le [Nontrivial S] (f : R →+* S) (hf : Surjective f) :
    IsRegularLocalRing S ↔
      RingHom.ker f ⊓ maximalIdeal R ^ 2 ≤ maximalIdeal R * RingHom.ker f := by
  rw [regular_quotient_iff_exists_partialParameters f hf]
  constructor
  · rintro ⟨_, x, hx, e⟩
    rw [← e]
    exact hx.span_inf_sq_le
  · intro h
    obtain ⟨n, x, hx, hk, hk'⟩ := exists_partialParameters_in_ideal (RingHom.ker_ne_top f)
    exact ⟨n, x, hx, span_eq_of_sup_sq_eq h hk hk'⟩

end OAI.RingTheory.LocalAlgebra
end


-- === MODULE OAI.RingTheory.LocalAlgebra.MonomialIdeal ===
section

section

namespace OAI.RingTheory.LocalAlgebra

public def IsMonomial {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  ∃ (n : ℕ) (x : Fin n → R) (e : Fin n → ℕ), PartialParameters x ∧ (∀ i, 0 < e i) ∧
    I = Ideal.span {∏ i, x i ^ e i}

namespace IsMonomial

variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable {I : Ideal R}

theorem of_params {ι : Type*} [Fintype ι] {x : ι → R} (hx : PartialParameters x)
    (e : ι → ℕ) : IsMonomial (Ideal.span {∏ i, x i ^ e i}) := by
  let σ := (Fintype.equivFin {i // 0 < e i}).symm
  let τ := Subtype.val ∘ σ
  have hτ : Function.Injective τ := Subtype.val_injective.comp σ.injective
  refine ⟨_, x ∘ τ, e ∘ τ, hx.comp τ hτ, fun i ↦ (σ i).2, ?_⟩
  symm
  apply congrArg (fun a => Ideal.span {a})
  refine Fintype.prod_of_injective τ hτ _ _ ?_ (fun _ => rfl)
  intro i hi
  have he : ¬ 0 < e i := fun h => hi ⟨σ.symm ⟨i, h⟩, by simp [τ]⟩
  rw [Nat.eq_zero_of_not_pos he, pow_zero]

theorem top : IsMonomial (⊤ : Ideal R) :=
  ⟨0, 0, 0, PartialParameters.empty _, fun i => Fin.elim0 i, by simp⟩

theorem isPrincipal (h : IsMonomial I) : I.IsPrincipal := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h
  exact ⟨_, rfl⟩

theorem ne_bot [IsDomain R] (h : IsMonomial I) : I ≠ ⊥ := by
  obtain ⟨_, _, _, hx, _, rfl⟩ := h
  exact Ideal.span_singleton_eq_bot.not.mpr
    (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx.ne_zero i))

theorem map_equiv (h : IsMonomial I) (f : R ≃+* S) : IsMonomial (I.map f) := by
  obtain ⟨_, _, e, hx, _, rfl⟩ := h
  rw [Ideal.map_span, Set.image_singleton, map_prod]
  simp_rw [map_pow]
  exact of_params (hx.map_equiv f) e

theorem map_equiv_iff (f : R ≃+* S) : IsMonomial (I.map f) ↔ IsMonomial I := by
  refine ⟨fun h => ?_, fun h => h.map_equiv f⟩
  simpa only [← Ideal.comap_symm f, Ideal.map_comap_eq_self_of_equiv] using h.map_equiv f.symm

end IsMonomial

private theorem dvd_monomial {R ι : Type*} [CommRing R] [Fintype ι]
    (x : ι → R) {e : ι → ℕ} (he : ∀ i, 0 < e i) (i : ι) :
    x i ∣ ∏ j, x j ^ e j :=
  (dvd_pow_self _ (he i).ne').trans
    (Finset.dvd_prod_of_mem (fun j => x j ^ e j) (Finset.mem_univ i))

section Retract

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem associated_of_dvd_fixed [IsDomain S] [WfDvdMonoid S]
    (φ : S →+* S) [IsLocalHom φ] (hφ : ∀ x, φ (φ x) = φ x)
    {p : S} (hp : Prime p) {a : S} (ha₀ : a ≠ 0) (ha : φ a = a) (hd : p ∣ a) :
    Associated p (φ p) := by
  induction a using (wellFounded_dvdNotUnit (α := S)).induction with | h a ih =>
  obtain ⟨b, hb⟩ := hd
  have h : a = φ p * φ b := by rw [← map_mul, ← hb, ha]
  rw [h] at ha₀
  have hd : p ∣ φ p * φ b := h ▸ show p ∣ a from ⟨b, hb⟩
  rcases hp.dvd_or_dvd hd with ⟨c, hc⟩ | hd
  · have : φ c = 1 := by
      apply mul_left_cancel₀ (left_ne_zero_of_mul ha₀)
      rw [mul_one, ← map_mul, ← hc, hφ]
    obtain ⟨u, rfl⟩ := isUnit_of_map_unit φ c (this ▸ isUnit_one)
    exact ⟨u, hc.symm⟩
  · have hb₀ := right_ne_zero_of_mul ha₀
    have hn : ¬ IsUnit (φ p) := fun hu => hp.not_isUnit (isUnit_of_map_unit φ p hu)
    exact ih (φ b) ⟨hb₀, _, hn, h.trans (mul_comm (φ p) (φ b))⟩ hb₀ (hφ b) hd

theorem IsMonomial.of_retract [IsLocalRing R] [IsRegularLocalRing S]
    (f : R →+* S) (g : S →+* R) (hfg : Function.LeftInverse g f)
    {I : Ideal R} (h : IsMonomial (I.map f)) : IsMonomial I := by
  have := regular_isDomain S
  have : IsLocalHom f := ⟨fun x hx => hfg x ▸ hx.map g⟩
  have : IsLocalHom g := .of_surjective g hfg.surjective
  have hI : I ≠ ⊥ := by
    rintro rfl
    exact h.ne_bot Ideal.map_bot
  obtain ⟨a, ha, ha₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨n, x, e, hx, he, hi⟩ := h
  have ha' := Ideal.mem_map_of_mem f ha
  rw [hi, Ideal.mem_span_singleton] at ha'
  refine ⟨n, g ∘ x, e, PartialParameters.of_map f (hx.of_associated fun i => ?_), he, ?_⟩
  · refine associated_of_dvd_fixed (f.comp g) (fun z => congrArg f (hfg (g z)))
      (hx.prime i) ?_ (congrArg f (hfg a)) ((dvd_monomial x he i).trans ha')
    exact (map_ne_zero_iff _ hfg.injective).mpr ha₀
  · rw [← Ideal.map_id I, show RingHom.id R = g.comp f from RingHom.ext fun z => (hfg z).symm,
      ← Ideal.map_map, hi, Ideal.map_span, Set.image_singleton, map_prod]
    simp_rw [map_pow, Function.comp_apply]

end Retract

end OAI.RingTheory.LocalAlgebra

namespace OAI.RingTheory.LocalAlgebra.PartialParameters

variable {R ι : Type*} [CommRing R]

private theorem span_dvd {a : R} {J : Ideal R} (h : J ≤ Ideal.span {a}) :
    Ideal.span {a} ∣ J := by
  refine ⟨Submodule.colon J ↑(Ideal.span {a}), ?_⟩
  ext x
  simp only [Ideal.mem_span_singleton_mul, Ideal.mem_colon_span_singleton]
  constructor
  · intro hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (h hx)
    exact ⟨b, mul_comm a b ▸ hx, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact mul_comm b a ▸ hb

private theorem span_single_add [Fintype ι] [DecidableEq ι] (x : ι → R) (i : ι)
    (e : ι → ℕ) : Ideal.span {∏ j, x j ^ ((Pi.single i 1 : ι → ℕ) + e) j} =
    Ideal.span {x i} * Ideal.span {∏ j, x j ^ e j} := by
  rw [Ideal.span_singleton_mul_span_singleton]
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, pow_one]
  · intros
    simp [*]

variable [IsRegularLocalRing R] {x : ι → R}

private theorem span_prime_aux (hx : PartialParameters x) (i : ι) :
    (Ideal.span {x i}).IsPrime :=
  (Ideal.span_singleton_prime (hx.ne_zero i)).mpr (hx.prime i)

theorem dvd_monomial_span [Fintype ι] (hx : PartialParameters x) {J : Ideal R} {e : ι → ℕ}
    (h : J ∣ Ideal.span {∏ i, x i ^ e i}) :
    ∃ d : ι → ℕ, J = Ideal.span {∏ i, x i ^ d i} := by
  classical
  have := regular_isDomain R
  induction e using (measure fun e : ι → ℕ => ∑ i, e i).wf.induction generalizing J with
  | h e ih =>
    obtain ⟨K, h⟩ := h
    by_cases he : ∀ i, e i = 0
    · refine ⟨e, le_antisymm ?_ ?_⟩
      · simp [he]
      · rw [h]
        exact Ideal.mul_le_left
    obtain ⟨i, hi⟩ := not_forall.mp he
    have hs : Pi.single i 1 ≤ e := by
      intro j
      rw [Pi.single_apply]
      split
      · subst j
        exact Nat.pos_of_ne_zero hi
      · exact Nat.zero_le _
    obtain ⟨d, rfl⟩ := exists_add_of_le hs
    have hlt : ∑ j, d j < ∑ j, ((Pi.single i 1 : ι → ℕ) + d) j := by
      simp [Finset.sum_add_distrib, Pi.single_apply]
    rw [span_single_add] at h
    have hle : J * K ≤ Ideal.span {x i} := h ▸ Ideal.mul_le_left
    rcases (span_prime_aux hx i).mul_le.mp hle with hj | hk
    · obtain ⟨L, rfl⟩ := span_dvd hj
      rw [mul_assoc, Ideal.span_singleton_mul_right_inj (hx.ne_zero i)] at h
      obtain ⟨d', rfl⟩ := ih d hlt ⟨K, h⟩
      exact ⟨_, (span_single_add x i d').symm⟩
    · obtain ⟨L, rfl⟩ := span_dvd hk
      rw [mul_left_comm J, Ideal.span_singleton_mul_right_inj (hx.ne_zero i)] at h
      exact ih d hlt ⟨L, h⟩

private theorem span_le_imp (hx : PartialParameters x) {i j : ι}
    (h : Ideal.span {x i} ≤ Ideal.span {x j}) : i = j :=
  by_contra fun hij => hx.not_dvd (Ne.symm hij) (Ideal.span_singleton_le_span_singleton.mp h)

theorem span_singleton_injective (hx : PartialParameters x) :
    Function.Injective (fun i => Ideal.span {x i}) :=
  fun _ _ h => span_le_imp hx h.le

variable [Fintype ι] {e : ι → ℕ}

theorem minimalPrimes_monomial (hx : PartialParameters x) (he : ∀ i, 0 < e i) :
    (Ideal.span {∏ i, x i ^ e i}).minimalPrimes = Set.range fun i => Ideal.span {x i} := by
  let I := Ideal.span {∏ i, x i ^ e i}
  have h_cover (P : Ideal R) (hP : P.IsPrime) (hle : I ≤ P) :
      ∃ i, Ideal.span {x i} ≤ P := by
    obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp ((Ideal.span_singleton_le_iff_mem _).mp hle)
    exact ⟨i, (Ideal.span_singleton_le_iff_mem _).mpr ((hP.pow_mem_iff_mem _ (he i)).mp hi)⟩
  have h_over (i : ι) : (Ideal.span {x i}).IsPrime ∧ I ≤ Ideal.span {x i} :=
    ⟨span_prime_aux hx i, Ideal.span_singleton_le_span_singleton.mpr (dvd_monomial x he i)⟩
  ext P
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h_cover P h.1.1 h.1.2
    exact ⟨i, hi.antisymm (h.2 (h_over i) hi)⟩
  · rintro ⟨i, rfl⟩
    refine ⟨h_over i, fun P hp hle => ?_⟩
    obtain ⟨j, hj⟩ := h_cover P hp.1 hp.2
    rwa [← span_le_imp hx (hj.trans hle)]

theorem radical_monomial (hx : PartialParameters x) (he : ∀ i, 0 < e i) :
    (Ideal.span {∏ i, x i ^ e i}).radical = Ideal.span {∏ i, x i} := by
  classical
  rw [← Ideal.sInf_minimalPrimes, hx.minimalPrimes_monomial he]
  refine le_antisymm (fun a ha => Ideal.mem_span_singleton.mpr ?_) ?_
  · suffices ∀ s : Finset ι, (∏ i ∈ s, x i) ∣ a from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hd : x i ∣ a := Ideal.mem_span_singleton.mp
        ((sInf_le (Set.mem_range_self (f := fun j => Ideal.span {x j}) i)) ha)
      obtain ⟨b, rfl⟩ := ih
      rcases (hx.prime i).dvd_or_dvd hd with h | h
      · obtain ⟨j, hj, hj'⟩ := ((hx.prime i).dvd_finsetProd_iff x).mp h
        exact (hx.not_dvd (show i ≠ j from fun heq => hi (heq.symm ▸ hj)) hj').elim
      rw [Finset.prod_insert hi, mul_comm (x i)]
      exact mul_dvd_mul_left _ h
  · apply le_sInf
    rintro _ ⟨i, rfl⟩
    exact Ideal.span_singleton_le_span_singleton.mpr
      (Finset.dvd_prod_of_mem x (Finset.mem_univ i))

end OAI.RingTheory.LocalAlgebra.PartialParameters
end


-- === MODULE OAI.AlgebraicGeometry.Resolution.Graded.Basic ===
section

open OAI.RingTheory.CommonField OAI.RingTheory.LocalAlgebra

section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

public def SmoothOff (B : Subalgebra k K) (a : Submodule k K) : Prop :=
  ∀ (R : Subalgebra k K) [IsLocalRing R], LocalizationOf B R →
    UnitSpan R a → Algebra.FormallySmooth k R

public structure Resolves (B : Subalgebra k K) (a I : Submodule k K) : Prop where
  support (R : Subalgebra k K) [IsLocalRing R] (le : B ≤ R) :
    UnitSpan R a ↔ UnitSpan R I
  smooth_monomial (R : Subalgebra k K) [IsLocalRing R] (pt : Blowup.IsPoint B I R) :
    Algebra.FormallySmooth k R ∧ IsMonomial (ideal R a)

variable {J : Type u}

public structure IsGrading (B : Subalgebra k K) (P : (J → ℕ) → Submodule k K) : Prop where
  one : 1 ∈ P 0
  mul (d e) : P d * P e ≤ P (d + e)
  iSup : (⨆ d, P d) = B.toSubmodule
  indep : iSupIndep P

public def FiniteHomogeneousSpan (B : Subalgebra k K) (P : (J → ℕ) → Submodule k K)
    (a : Submodule k K) : Prop :=
  ∃ s : Finset K, (∀ x ∈ s, ∃ d, x ∈ P d) ∧
    a = ringSpan B (s : Set K)

variable {B : Subalgebra k K} {P : (J → ℕ) → Submodule k K} {a : Submodule k K}

lemma IsGrading.le (hP : IsGrading B P) (d) : P d ≤ B.toSubmodule :=
  (le_iSup P d).trans_eq hP.iSup

lemma FiniteHomogeneousSpan.le (ha : FiniteHomogeneousSpan B P a) (hP : IsGrading B P) :
    a ≤ B.toSubmodule := by
  obtain ⟨s, hs, rfl⟩ := ha
  refine (stable_self _).ringSpan_le.mpr fun _ hx ↦ ?_
  obtain ⟨d, hd⟩ := hs _ hx
  exact hP.le d hd

lemma FiniteHomogeneousSpan.stable (ha : FiniteHomogeneousSpan B P a) : Stable B a := by
  obtain ⟨s, _, rfl⟩ := ha
  exact stable_ringSpan _ _

end OAI.AlgebraicGeometry.Resolution.Graded
end


-- === MODULE OAI.AlgebraicGeometry.Resolution.Atlas.Basic ===
section

open OAI.RingTheory.CommonField

section

universe u
namespace OAI.AlgebraicGeometry.Resolution.Atlas

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {ι : Type u}

public structure IsBirational (A : ι → Subalgebra k K) : Prop where
  finiteType (i) : Algebra.FiniteType k (A i)
  fractionRing (i) : IsFractionRing (A i) K
  overlap (i j) : PreservesLocalizations (A i) (A i ⊔ A j)

public structure Compatible (A : ι → Subalgebra k K) (M : ι → Submodule k K) : Prop where
  agree (i j) :
    extendSpan (A i ⊔ A j) (M i) = extendSpan (A i ⊔ A j) (M j)

public structure IsMarking (A : ι → Subalgebra k K) (a : ι → Submodule k K) : Prop
    extends Compatible A a where
  ne_zero (i) : a i ≠ 0
  stable (i) : Stable (A i) (a i)
  le (i) : a i ≤ (A i).toSubmodule

namespace Compatible

variable {A : ι → Subalgebra k K} {M N : ι → Submodule k K}

theorem const (A : ι → Subalgebra k K) (C : Submodule k K) : Compatible A (fun _ ↦ C) :=
  ⟨fun _ _ ↦ rfl⟩

theorem ring (A : ι → Subalgebra k K) : Compatible A fun i ↦ (A i).toSubmodule :=
  ⟨fun _ _ ↦ (extendSpan_toSubmodule le_sup_left).trans (extendSpan_toSubmodule le_sup_right).symm⟩

theorem mul (hM : Compatible A M) (hN : Compatible A N) :
    Compatible A fun i ↦ M i * N i :=
  ⟨fun i j ↦ by rw [extendSpan_mul, extendSpan_mul, hM.agree i j, hN.agree i j]⟩

theorem pow (hM : Compatible A M) (n : ℕ) :
    Compatible A fun i ↦ M i ^ n :=
  ⟨fun i j ↦ extendSpan_pow_congr (hM.agree i j) _⟩

theorem prod {α : Type*} {F : ι → α → Submodule k K} {s : Finset α}
    (h : ∀ x ∈ s, Compatible A fun i ↦ F i x) :
    Compatible A fun i ↦ ∏ x ∈ s, F i x :=
  ⟨fun i j ↦ extendSpan_prod_congr fun x hx ↦ (h x hx).agree i j⟩

theorem iSup {α : Sort*} {F : ι → α → Submodule k K}
    (h : ∀ x, Compatible A fun i ↦ F i x) :
    Compatible A fun i ↦ ⨆ x, F i x :=
  ⟨fun i j ↦ by
    rw [extendSpan_iSup, extendSpan_iSup]
    exact iSup_congr fun x ↦ (h x).agree i j⟩

end Compatible

end

end OAI.AlgebraicGeometry.Resolution.Atlas
end


-- === MODULE OAI.AlgebraicGeometry.Resolution.Atlas.FunctionField ===
section

open OAI.RingTheory.CommonField

universe u

open _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.Resolution.Atlas

section

public structure Realization (X : Scheme.{u}) (k K ι : Type u) [Field k] [Field K] [Algebra k K] where
  chart : ι → X.affineOpens
  nonempty : ∀ i, Nonempty (chart i).1
  cover : ∀ x : X, ∃ i, x ∈ (chart i).1
  coordRing : ι → Subalgebra k K
  finiteType : ∀ i, Algebra.FiniteType k (coordRing i)
  fractionRing : ∀ i, IsFractionRing (coordRing i) K
  overlap : ∀ i j, PreservesLocalizations (coordRing i) (coordRing i ⊔ coordRing j)
  coordEquiv : ∀ i, Γ(X, (chart i).1) ≃+* coordRing i
  localRing : X → Subalgebra k K
  stalkEquiv : ∀ x : X, X.presheaf.stalk x ≃+* localRing x
  map_germ : ∀ {x : X} {i} (h : x ∈ (chart i).1) (f : Γ(X, (chart i).1)),
    (stalkEquiv x (X.presheaf.germ _ _ h f) : K) = coordEquiv i f
  localization : ∀ {x : X} {i}, x ∈ (chart i).1 → LocalizationOf (coordRing i) (localRing x)
  exists_point : ∀ {i} {T : Subalgebra k K} [IsLocalRing T], LocalizationOf (coordRing i) T →
    ∃ x : X, x ∈ (chart i).1 ∧ localRing x = T
  mem_of_le : ∀ {x : X} {i}, coordRing i ≤ localRing x → x ∈ (chart i).1

variable {X : Scheme.{u}} {k K ι : Type u} [Field k] [Field K] [Algebra k K]
  (D : Realization X k K ι)

public instance Realization.instIsLocalRing (x : X) : IsLocalRing (D.localRing x) :=
  IsLocalRing.of_surjective' (D.stalkEquiv x).toRingHom (D.stalkEquiv x).surjective

lemma Realization.iSup_eq_top : ⨆ i, (D.chart i).1 = ⊤ := by
  apply top_unique
  intro x _
  exact TopologicalSpace.Opens.mem_iSup.mpr (D.cover x)

lemma Realization.map_germ_eq_inclusion {x : X} {i} (h : x ∈ (D.chart i).1) (f : Γ(X, (D.chart i).1)) :
    D.stalkEquiv x (X.presheaf.germ _ _ h f) = Subalgebra.inclusion (D.localization h).le (D.coordEquiv i f) :=
  Subtype.ext (D.map_germ h f)

end

open CategoryTheory TopologicalSpace

variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k]

namespace InFunctionField

variable (π : X ⟶ Spec (.of k))

public noncomputable def const (U : X.Opens) : k →+* Γ(X, U) :=
  (CategoryStruct.comp (Scheme.ΓSpecIso _).inv (π.appLE ⊤ U (by exact le_top))).hom

omit [IsIntegral X] in
lemma const_finiteType [LocallyOfFiniteType π] (U : X.Opens) (hU : IsAffineOpen U) :
    (const π U).FiniteType :=
  (π.finiteType_appLE (isAffineOpen_top _) hU (by exact le_top)).comp
    (.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).2)

omit [IsIntegral X] in
lemma const_eq (U : X.Opens) (b : k) :
    const π U b = X.presheaf.map (homOfLE le_top).op (const π ⊤ b) := by
  have H := π.appLE_map (U := ⊤) (V := ⊤) (by exact le_top) (V' := U) (homOfLE le_top).op
  exact ConcreteCategory.congr_hom H.symm ((Scheme.ΓSpecIso _).inv b)

local instance : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩

variable [Algebra k X.functionField]

public class CompatibleScalars (π : X ⟶ Spec (.of k)) : Prop where
  germ_const_top (b : k) :
    X.germToFunctionField ⊤ (const π ⊤ b) = algebraMap k X.functionField b

variable [CompatibleScalars π]

lemma germ_const (U : X.Opens) [Nonempty U] (b : k) :
    X.germToFunctionField U (const π U b) = algebraMap k X.functionField b := by
  rw [const_eq, ← CompatibleScalars.germ_const_top (π := π)]
  exact X.presheaf.germ_res_apply _ _ _ _

public noncomputable def coordRing (U : X.Opens) [Nonempty U] : Subalgebra k X.functionField where
  __ := (X.germToFunctionField U).hom.range
  algebraMap_mem' b := ⟨_, germ_const π U b⟩

public noncomputable def rangeEquiv {S T : Type u} [CommRing S] [CommRing T]
    (f : S →+* T) (hf : Function.Injective f) : S ≃+* f.range :=
  RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

public noncomputable def coordEquiv (U : X.Opens) [Nonempty U] : Γ(X, U) ≃+* coordRing π U :=
  rangeEquiv _ (X.germToFunctionField_injective U)

lemma coordRing_finiteType [LocallyOfFiniteType π] {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    Algebra.FiniteType k (coordRing π U) := by
  have c : algebraMap k (coordRing π U) = (coordEquiv π U).toRingHom.comp (const π U) :=
    RingHom.ext fun b ↦ Subtype.ext (germ_const π U b).symm
  rw [← RingHom.finiteType_algebraMap, c]
  exact .comp (.of_surjective _ (coordEquiv π U).surjective) (const_finiteType π U hU)

lemma fractionRing {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    IsFractionRing (coordRing π U) X.functionField := by
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  refine IsFractionRing.of_ringEquiv_left (coordEquiv π U).symm (fun x ↦ ?_)
  obtain ⟨f, rfl⟩ := (coordEquiv π U).surjective x
  rw [RingEquiv.symm_apply_apply]
  rfl

public noncomputable def localRing (x : X) : Subalgebra k X.functionField where
  __ := (algebraMap (X.presheaf.stalk x) X.functionField).range
  algebraMap_mem' b := ⟨_, (X.algebraMap_germ_eq_germToFunctionField (x := x)
    (U := ⊤) trivial _).trans (germ_const π ⊤ b)⟩

public noncomputable def stalkEquiv (x : X) : X.presheaf.stalk x ≃+* localRing π x :=
  rangeEquiv _ (IsFractionRing.injective _ _)

local instance (x : X) : IsLocalRing (localRing π x) :=
  IsLocalRing.of_surjective' (stalkEquiv π x).toRingHom (stalkEquiv π x).surjective

lemma map_germ {U : X.Opens} [Nonempty U] {x : X} (hx : x ∈ U) (f : Γ(X, U)) :
    (stalkEquiv π x (X.presheaf.germ _ _ hx f) : X.functionField) = coordEquiv π U f :=
  X.algebraMap_germ_eq_germToFunctionField hx f

lemma coordRing_le_localRing {U : X.Opens} [Nonempty U] {x : X} (hx : x ∈ U) : coordRing π U ≤ localRing π x := by
  rintro _ ⟨f, rfl⟩
  exact ⟨_, map_germ π hx f⟩

lemma localization {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    LocalizationOf (coordRing π U) (localRing π x) := by
  refine ⟨coordRing_le_localRing π hx, ?_⟩
  rintro _ ⟨z, rfl⟩
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
  have := hU.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨f, d⟩, hz⟩ := IsLocalization.surj (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl z
  refine ⟨coordEquiv π U d, (coordEquiv π U d).property, ?_, ?_⟩
  · rw [← map_germ π hx, UnitIn.coe_iff]
    exact (IsLocalization.map_units _ d).map _
  change (coordEquiv π U d : X.functionField) * (stalkEquiv π x z : X.functionField) ∈ _
  change z * X.presheaf.germ U x hx d = X.presheaf.germ U x hx f at hz
  rw [← map_germ π hx, mul_comm, ← Subalgebra.coe_mul, ← map_mul, hz, map_germ]
  exact (coordEquiv π U f).property

open IsLocalRing

public noncomputable def inc (T : Subalgebra k X.functionField) :
    CommRingCat.of T ⟶ X.functionField :=
  CommRingCat.ofHom T.val.toRingHom

public def Center (T : Subalgebra k X.functionField) [IsLocalRing T] (x : X) : Prop :=
  ∃ f : Spec (.of T) ⟶ X,
    CategoryStruct.comp (Spec.map (inc T)) f = X.fromSpecStalk (genericPoint X) ∧ f (closedPoint T) = x

omit [CompatibleScalars π] in
lemma Center.unique [X.IsSeparated] {T : Subalgebra k X.functionField} [IsLocalRing T]
    {x y : X} (hx : Center T x) (hy : Center T y) : x = y := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  have : IsDominant (Spec.map (inc T)) := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (inc T).hom).mpr ?_⟩
    intro x hx
    have : x = 0 := Subtype.ext hx
    exact this.symm ▸ Ideal.zero_mem _
  rw [ext_of_isDominant _ (hf.trans hg.symm)]

lemma center_localRing (x : X) : Center (localRing π x) x := by
  let g : X.presheaf.stalk x ⟶ CommRingCat.of (localRing π x) :=
    CommRingCat.ofHom (stalkEquiv π x).toRingHom
  have : IsLocalHom g.hom := ⟨fun _ hu ↦ (isUnit_map_iff (stalkEquiv π x) _).mp hu⟩
  refine ⟨CategoryStruct.comp (Spec.map g) (X.fromSpecStalk x), ?_, ?_⟩
  · rw [← Spec.map_comp_assoc]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk
      ((genericPoint_spec X).specializes trivial)
  · erw [Scheme.Hom.comp_apply, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]

lemma exists_center {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    {T : Subalgebra k X.functionField} [IsLocalRing T] (h : coordRing π U ≤ T) :
    ∃ x : X, x ∈ U ∧ Center T x := by
  let g : Γ(X, U) ⟶ CommRingCat.of T :=
    CommRingCat.ofHom ((Subalgebra.inclusion h).toRingHom.comp (coordEquiv π U).toRingHom)
  let f := CategoryStruct.comp (Spec.map g) hU.fromSpec
  refine ⟨f (closedPoint T), ?_, f, ?_, rfl⟩
  · exact hU.range_fromSpec.le (Set.mem_range_self _)
  · dsimp only [f]
    rw [← Spec.map_comp_assoc]
    exact hU.fromSpecStalk_eq_fromSpecStalk
      (((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›))

lemma Center.dominatedBy {T : Subalgebra k X.functionField} [IsLocalRing T]
    {x : X} (hx : Center T x) : DominatedBy (localRing π x) T := by
  obtain ⟨f, hf, rfl⟩ := hx
  have hs : genericPoint X ⤳ f (closedPoint T) := (genericPoint_spec X).specializes trivial
  have hh : CategoryStruct.comp (Scheme.stalkClosedPointTo f) (inc T) = X.presheaf.stalkSpecializes hs := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk _)).mp
    rw [Spec.map_comp_assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, hf]
  have a (z : X.presheaf.stalk (f (closedPoint T))) :
      (Scheme.stalkClosedPointTo f z : X.functionField) = stalkEquiv π _ z :=
    ConcreteCategory.congr_hom hh z
  constructor
  · rintro _ ⟨z, rfl⟩
    change (stalkEquiv π _ z : X.functionField) ∈ T
    exact (a z) ▸ (Scheme.stalkClosedPointTo f z).property
  · rintro _ ⟨z, rfl⟩ u
    apply (UnitIn.coe_iff (x := stalkEquiv π _ z)).mpr
    apply IsUnit.map
    apply (isUnit_map_iff (Scheme.stalkClosedPointTo f).hom z).mp
    apply UnitIn.coe_iff.mp
    rwa [a]

lemma exists_point {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    {T : Subalgebra k X.functionField} [IsLocalRing T] (h : LocalizationOf (coordRing π U) T) :
    ∃ x : X, x ∈ U ∧ localRing π x = T := by
  obtain ⟨x, hx, c⟩ := exists_center π hU h.le
  exact ⟨x, hx, (c.dominatedBy π).le.antisymm (h.minimal (coordRing_le_localRing π hx) (c.dominatedBy π))⟩

variable [X.IsSeparated]

lemma mem_of_le {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    {x : X} (h : coordRing π U ≤ localRing π x) : x ∈ U := by
  obtain ⟨y, hy, c⟩ := exists_center π hU h
  exact c.unique (center_localRing π x) ▸ hy

lemma overlap {U V : X.Opens} [Nonempty U] [Nonempty V]
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    PreservesLocalizations (coordRing π U) (coordRing π U ⊔ coordRing π V) := by
  refine ⟨le_sup_left, ?_⟩
  intro T _ h
  obtain ⟨x, hx, c⟩ := exists_center π hU (sup_le_iff.mp h.le).1
  obtain ⟨y, hy, d⟩ := exists_center π hV (sup_le_iff.mp h.le).2
  obtain rfl := c.unique d
  rw [← (c.dominatedBy π).le.antisymm
    (h.minimal (sup_le (coordRing_le_localRing π hx) (coordRing_le_localRing π hy)) (c.dominatedBy π))]
  exact localization π hU hx

lemma of_cover [LocallyOfFiniteType π] {ι : Type u} (U : ι → X.affineOpens)
    (hne : ∀ i, Nonempty (U i).1) (cover : ∀ x : X, ∃ i, x ∈ (U i).1) :
    Nonempty (Realization X k X.functionField ι) :=
  ⟨{ chart := U
     nonempty := hne
     cover := cover
     coordRing := fun i ↦ coordRing π (U i).1
     finiteType := fun i ↦ coordRing_finiteType π (U i).2
     fractionRing := fun i ↦ fractionRing π (U i).2
     overlap := fun i j ↦ overlap π (U i).2 (U j).2
     coordEquiv := fun i ↦ coordEquiv π (U i).1
     localRing := localRing π
     stalkEquiv := stalkEquiv π
     map_germ := map_germ π
     localization := fun {_ i} ↦ localization π (U i).2
     exists_point := fun {i} ↦ exists_point π (U i).2
     mem_of_le := fun {_ i} ↦ mem_of_le π (U i).2 }⟩

end InFunctionField

open InFunctionField in

theorem Realization.exists_of_separated (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π] [QuasiCompact π]
    [IsSeparated π] :
    ∃ (K ι : Type u) (_ : Field K) (_ : Algebra k K) (_ : Finite ι) (_ : Nonempty ι),
      Nonempty (Realization X k K ι) := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have : X.IsSeparated := by
    constructor
    rw [← Limits.terminal.comp_from π]
    infer_instance
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let := ((X.germToFunctionField ⊤).hom.comp (const π ⊤)).toAlgebra
  have : CompatibleScalars π := ⟨fun _ ↦ rfl⟩
  have haff (x : X) : ∃ U : X.affineOpens, x ∈ U.1 :=
    Opens.mem_iSup.mp (by rw [iSup_affineOpens_eq_top]; trivial)
  choose U hU using haff
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ (U x).1)
    (fun x ↦ (U x).1.isOpen.mem_nhds (hU x))
  have hc (x : X) : ∃ i : t, x ∈ (U i).1 := by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht.ge (show x ∈ ⊤ from trivial))
    exact ⟨⟨y, hy⟩, hxy⟩
  exact ⟨_, t, _, _, inferInstance, ⟨(hc (genericPoint X)).choose⟩,
    of_cover π _ (fun i ↦ ⟨⟨_, hU i⟩⟩) hc⟩

end OAI.AlgebraicGeometry.Resolution.Atlas
end


-- === MODULE OAI.RingTheory.CommonField.Ideal ===
section

section

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {A B : Subalgebra k K} {M N : Submodule k K} {s t : Set K} {x y : K}

variable {I J : Ideal A} {n : ℕ}

lemma Stable.ofIdeal_ideal_eq (h : Stable A M) (hle : M ≤ A.toSubmodule) :
    ofIdeal (ideal A M) = M :=
  (ofIdeal_ideal hle).trans h.eq

lemma ofIdeal_injective : Function.Injective (ofIdeal (A := A)) :=
  Function.LeftInverse.injective ideal_ofIdeal

lemma ofIdeal_inj : ofIdeal I = ofIdeal J ↔ I = J :=
  ofIdeal_injective.eq_iff

lemma ofIdeal_mono (h : I ≤ J) : ofIdeal I ≤ ofIdeal J :=
  Submodule.map_mono h

lemma ofIdeal_le_ofIdeal : ofIdeal I ≤ ofIdeal J ↔ I ≤ J :=
  ⟨fun h _ hx => coe_mem_ofIdeal.mp (h (coe_mem_ofIdeal.mpr hx)), ofIdeal_mono⟩

lemma ideal_mono (A : Subalgebra k K) (h : M ≤ N) : ideal A M ≤ ideal A N :=
  fun _ hx => mem_ideal.mpr (extendSpan_mono A h (mem_ideal.mp hx))

lemma ideal_congr (h : extendSpan A M = extendSpan A N) : ideal A M = ideal A N := by
  ext
  rw [mem_ideal, mem_ideal, h]

lemma ideal_extendSpan (h : A ≤ B) (M : Submodule k K) : ideal B (extendSpan A M) = ideal B M :=
  ideal_congr (extendSpan_trans h _)

lemma ideal_eq_iff (h : M ≤ A.toSubmodule) (h' : N ≤ A.toSubmodule) :
    ideal A M = ideal A N ↔ extendSpan A M = extendSpan A N := by
  rw [← ofIdeal_inj, ofIdeal_ideal h, ofIdeal_ideal h']

lemma ideal_eq (h : M ≤ A.toSubmodule) :
    ideal A M = I ↔ extendSpan A M = ofIdeal I := by
  rw [← ofIdeal_inj, ofIdeal_ideal h]

lemma le_ideal : I ≤ ideal A M ↔ ofIdeal I ≤ extendSpan A M := by
  constructor
  · intro h x hx
    obtain ⟨_, hy, rfl⟩ := mem_ofIdeal.mp hx
    exact mem_ideal.mp (h hy)
  · exact fun h _ hx => mem_ideal.mpr (h (coe_mem_ofIdeal.mpr hx))

lemma ideal_le (h : M ≤ A.toSubmodule) : ideal A M ≤ I ↔ M ≤ ofIdeal I := by
  rw [← ofIdeal_le_ofIdeal, ofIdeal_ideal h, (stable_ofIdeal I).extendSpan_le]

lemma ideal_le_ideal (h : M ≤ A.toSubmodule) :
    ideal A M ≤ ideal A N ↔ extendSpan A M ≤ extendSpan A N := by
  rw [le_ideal, ofIdeal_ideal h]

lemma ofIdeal_bot (A : Subalgebra k K) : ofIdeal (⊥ : Ideal A) = 0 := by
  ext
  simp [mem_ofIdeal, eq_comm]

lemma ofIdeal_eq_zero : ofIdeal I = 0 ↔ I = ⊥ := by
  rw [← ofIdeal_bot A, ofIdeal_inj]

lemma ofIdeal_ne_zero : ofIdeal I ≠ 0 ↔ I ≠ ⊥ := ofIdeal_eq_zero.not

lemma ideal_eq_bot (h : M ≤ A.toSubmodule) : ideal A M = ⊥ ↔ M = 0 := by
  rw [ideal_eq h, ofIdeal_bot, extendSpan_eq_zero]

lemma ideal_ne_bot (h : M ≤ A.toSubmodule) : ideal A M ≠ ⊥ ↔ M ≠ 0 :=
  (ideal_eq_bot h).not

lemma ofIdeal_top (A : Subalgebra k K) : ofIdeal (⊤ : Ideal A) = A.toSubmodule := by
  apply le_antisymm (ofIdeal_le _)
  exact fun x hx => mem_ofIdeal.mpr ⟨⟨x, hx⟩, trivial, rfl⟩

lemma ideal_eq_top (h : M ≤ A.toSubmodule) : ideal A M = ⊤ ↔ UnitSpan A M := by
  rw [ideal_eq h, ofIdeal_top, UnitSpan]

lemma unitSpan_ofIdeal : UnitSpan A (ofIdeal I) ↔ I = ⊤ := by
  rw [← ideal_eq_top (ofIdeal_le I), ideal_ofIdeal]

lemma ofIdeal_sup (I J : Ideal A) : ofIdeal (I ⊔ J) = ofIdeal I ⊔ ofIdeal J := by
  unfold ofIdeal
  rw [Submodule.restrictScalars_sup, Submodule.map_sup]

lemma ofIdeal_iSup {ι : Sort*} (I : ι → Ideal A) :
    ofIdeal (⨆ i, I i) = ⨆ i, ofIdeal (I i) := by
  unfold ofIdeal
  rw [Submodule.restrictScalars_iSup, Submodule.map_iSup]

lemma ideal_sup (h : M ≤ A.toSubmodule) (h' : N ≤ A.toSubmodule) :
    ideal A (M ⊔ N) = ideal A M ⊔ ideal A N := by
  rw [ideal_eq (sup_le h h'), extendSpan_sup, ofIdeal_sup, ofIdeal_ideal h, ofIdeal_ideal h']

lemma ideal_iSup {ι : Sort*} {F : ι → Submodule k K} (h : ∀ i, F i ≤ A.toSubmodule) :
    ideal A (⨆ i, F i) = ⨆ i, ideal A (F i) := by
  rw [ideal_eq (iSup_le h), extendSpan_iSup, ofIdeal_iSup]
  exact iSup_congr fun i => (ofIdeal_ideal (h i)).symm

lemma ofIdeal_mul (I J : Ideal A) : ofIdeal (I * J) = ofIdeal I * ofIdeal J := by
  unfold ofIdeal
  rw [Submodule.restrictScalars_mul, Submodule.map_mul]

lemma ideal_mul (h : M ≤ A.toSubmodule) (h' : N ≤ A.toSubmodule) :
    ideal A (M * N) = ideal A M * ideal A N := by
  rw [ideal_eq (mul_le_toSubmodule h h'), extendSpan_mul, ofIdeal_mul,
    ofIdeal_ideal h, ofIdeal_ideal h']

lemma ideal_one (A : Subalgebra k K) : ideal A 1 = 1 :=
  ((ideal_eq_top (one_le_toSubmodule A)).mpr (unitSpan_one A)).trans Ideal.one_eq_top.symm

lemma ideal_pow (h : M ≤ A.toSubmodule) (n : ℕ) :
    ideal A (M ^ n) = ideal A M ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ideal_one]
  | succ _ ih => rw [pow_succ, ideal_mul (pow_le_toSubmodule h _) h, ih, pow_succ]

lemma ofIdeal_pow_eq_extendSpan (I : Ideal A) (n : ℕ) :
    ofIdeal (I ^ n) = extendSpan A (ofIdeal I ^ n) := by
  rw [← ideal_ofIdeal I, ← ideal_pow (ofIdeal_le I),
    ofIdeal_ideal (pow_le_toSubmodule (ofIdeal_le I) n), ideal_ofIdeal]

lemma ofIdeal_pow (I : Ideal A) (hn : n ≠ 0) : ofIdeal (I ^ n) = ofIdeal I ^ n := by
  rw [ofIdeal_pow_eq_extendSpan, ((stable_ofIdeal I).pow hn).eq]

lemma Stable.mem_ideal_pow (h : Stable A M) (hle : M ≤ A.toSubmodule)
    (hn : n ≠ 0) {x : A} :
    x ∈ ideal A M ^ n ↔ (x : K) ∈ M ^ n := by
  rw [← ideal_pow hle, mem_ideal, (h.pow hn).eq]

lemma ideal_prod {ι : Type*} {u : Finset ι} {F : ι → Submodule k K}
    (h : ∀ i ∈ u, F i ≤ A.toSubmodule) :
    ideal A (∏ i ∈ u, F i) = ∏ i ∈ u, ideal A (F i) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ideal_one]
  | insert _ _ hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      ideal_mul h.1 (prod_le_toSubmodule h.2), ih h.2]

lemma ofIdeal_span (s : Set A) :
    ofIdeal (Ideal.span s) = ringSpan A ((↑) '' s : Set K) := by
  apply le_antisymm
  · rw [← (stable_ringSpan ..).eq, ← le_ideal, Ideal.span_le]
    exact fun x hx => mem_ideal.mpr (mem_extendSpan _ (mem_ringSpan _ ⟨x, hx, rfl⟩))
  · rw [(stable_ofIdeal _).ringSpan_le]
    rintro _ ⟨x, hx, rfl⟩
    exact mem_ofIdeal.mpr ⟨x, Ideal.subset_span hx, rfl⟩

lemma ofIdeal_span_singleton (x : A) :
    ofIdeal (Ideal.span {x}) = principalSpan A x := by
  rw [ofIdeal_span, Set.image_singleton, principalSpan]

lemma ideal_eq_span_iff (h : M ≤ A.toSubmodule) (s : Set A) :
    ideal A M = Ideal.span s ↔ extendSpan A M = ringSpan A ((↑) '' s : Set K) := by
  rw [ideal_eq h, ofIdeal_span]

lemma ideal_eq_span_singleton_iff (h : M ≤ A.toSubmodule) (x : A) :
    ideal A M = Ideal.span {x} ↔ extendSpan A M = principalSpan A x := by
  rw [ideal_eq h, ofIdeal_span_singleton]

lemma ideal_ringSpan (h : s ⊆ A) :
    ideal A (ringSpan A s) = Ideal.span ((↑) ⁻¹' s) := by
  have le : ringSpan A s ≤ A.toSubmodule := (stable_self A).ringSpan_le.mpr h
  have e : ((↑) '' ((↑) ⁻¹' s : Set A) : Set K) = s := by
    apply Set.Subset.antisymm (Set.image_preimage_subset ..)
    exact fun x hx => ⟨⟨x, h hx⟩, hx, rfl⟩
  rw [ideal_eq_span_iff le, e, (stable_ringSpan ..).eq]

lemma ideal_eq_span (h : M ≤ A.toSubmodule) :
    ideal A M = Ideal.span {x : A | (x : K) ∈ M} := by
  change ideal A M = Ideal.span ((↑) ⁻¹' (M : Set K))
  simpa only [ringSpan_coe, ideal_extendSpan le_rfl] using ideal_ringSpan (A := A) (s := M) h

lemma ideal_principalSpan (x : A) : ideal A (principalSpan A x) = Ideal.span {x} := by
  rw [← ofIdeal_span_singleton, ideal_ofIdeal]

lemma ideal_isPrincipal_iff (h : M ≤ A.toSubmodule) :
    (ideal A M).IsPrincipal ↔ Principal A M := by
  rw [Submodule.isPrincipal_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (ideal_eq_span_singleton_iff h x).mp hx⟩
  · rintro ⟨x, hx⟩
    have hx' : x ∈ A := extendSpan_le_self.mpr h (extendSpan_eq_principalSpan.mp hx).1
    exact ⟨⟨x, hx'⟩, (ideal_eq_span_singleton_iff h ⟨x, hx'⟩).mpr hx⟩

lemma principal_ofIdeal : Principal A (ofIdeal I) ↔ I.IsPrincipal := by
  rw [← ideal_isPrincipal_iff (ofIdeal_le I), ideal_ofIdeal]

lemma coe_ofIdeal (I : Ideal A) : (ofIdeal I : Set K) = (↑) '' (I : Set A) :=
  Set.ext fun _ => mem_ofIdeal

lemma ofIdeal_map_eq {R : Type*} [CommRing R] {F : Type*} [FunLike F R B]
    [RingHomClass F R B] (f : F) (I : Ideal R) :
    ofIdeal (I.map f) = ringSpan B ((fun r => (f r : K)) '' (I : Set R)) := by
  rw [← Set.image_image (g := ((↑) : B → K)), ← ofIdeal_span]
  rfl

lemma ofIdeal_map (h : A ≤ B) (I : Ideal A) :
    ofIdeal (I.map (Subalgebra.inclusion h)) = extendSpan B (ofIdeal I) := by
  rw [ofIdeal_map_eq, ← ringSpan_coe, coe_ofIdeal]
  rfl

lemma ideal_ofIdeal_of_le (h : A ≤ B) (I : Ideal A) :
    ideal B (ofIdeal I) = I.map (Subalgebra.inclusion h) := by
  rw [← ideal_extendSpan (le_refl B), ← ofIdeal_map h, ideal_ofIdeal]

lemma map_ideal (h : A ≤ B) (hM : M ≤ A.toSubmodule) :
    (ideal A M).map (Subalgebra.inclusion h) = ideal B M := by
  rw [← ideal_ofIdeal_of_le, ofIdeal_ideal hM, ideal_extendSpan h]

end OAI.RingTheory.CommonField
end


-- === MODULE OAI.AlgebraicGeometry.Resolution.Atlas.BlowupStalk ===
section

open OAI.RingTheory.CommonField OAI.AlgebraicGeometry.Blowup

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
universe u

namespace OAI.AlgebraicGeometry.Resolution.Atlas

variable {X Y : Scheme.{u}} {I : X.IdealSheafData} {f : Y ⟶ X}
  {k K : Type u} [Field k] [Field K] [Algebra k K]

private lemma exists_embedding (h : IsProperModel I f) (y : Y)
    {U : X.Opens} (hy : f y ∈ U) :
    ∃ (x : X) (hx : x ∈ U) (b : Y.presheaf.stalk y →+* X.presheaf.stalk x),
      Function.Injective b ∧
      ∀ a, b (f.stalkMap y (X.presheaf.germ _ _ hy a)) = X.presheaf.germ _ _ hx a := by
  have := h.integral
  have := h.iso
  let η := genericPoint Y
  have hx : f η ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff (f ⁻¹ᵁ U).isOpen).mpr ⟨y, trivial, hy⟩
  obtain ⟨z, hz⟩ := h.dense_preimage.nonempty
  have ho : η ∈ f ⁻¹ᵁ I.support.compl :=
    ((genericPoint_spec Y).mem_open_set_iff (f ⁻¹ᵁ I.support.compl).isOpen).mpr ⟨z, trivial, hz⟩
  have : IsIso (f.stalkMap η) :=
    (Arrow.isIso_iff_isIso_of_isIso (morphismRestrictStalkMap f _ ⟨η, ho⟩).hom).mp
      ((isIso_iff_isIso_stalkMap _).mp h.iso |>.2 ⟨η, ho⟩)
  let e := (asIso (f.stalkMap η)).commRingCatIsoToRingEquiv
  refine ⟨_, hx, e.symm.toRingHom.comp (algebraMap _ Y.functionField),
    e.symm.injective.comp (IsFractionRing.injective _ Y.functionField), fun a => ?_⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨y, hy⟩⟩
  erw [RingHom.comp_apply, f.germ_stalkMap_apply, Y.algebraMap_germ_eq_germToFunctionField]
  exact e.symm_apply_eq.mpr (f.germ_stalkMap_apply _ η hx a).symm

private lemma surjective_of_factor {R S : CommRingCat.{u}} [IsLocalRing R] [IsLocalRing S]
    (y : Y) (e : Y.presheaf.stalk y ⟶ R) [IsLocalHom e.hom] (he : Function.Surjective e)
    (i : S ⟶ R) [IsLocalHom i.hom] (g : Spec S ⟶ Y)
    (comm : CategoryStruct.comp (Spec.map i) g = CategoryStruct.comp (Spec.map e) (Y.fromSpecStalk y)) :
    Function.Surjective i := by
  have h : g (closedPoint S) = y := by
    erw [← Spec_closedPoint (f := i), ← Scheme.Hom.comp_apply, comm, Scheme.Hom.comp_apply,
      Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
  subst y
  have eq : CategoryStruct.comp (Scheme.stalkClosedPointTo g) i = e := by
    rw [← Spec.map_inj, ← cancel_mono (Y.fromSpecStalk _), Spec.map_comp, Category.assoc,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk, comm]
  intro r
  obtain ⟨a, rfl⟩ := he r
  rw [← eq]
  exact ⟨_, rfl⟩

private lemma principal_minimal (h : IsProperModel I f) (y : Y)
    {U : X.affineOpens} (hy : f y ∈ U.1)
    {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] (e : Y.presheaf.stalk y ≃+* R)
    (a : Γ(X, U) →+* R) (inj : Function.Injective a)
    (comm : ∀ t, e (f.stalkMap y (X.presheaf.germ _ _ hy t)) = a t) :
    ((I.ideal U).map a).IsPrincipal ∧
    ∀ (S : Type u) [CommRing S] [IsDomain S] [IsLocalRing S] (b : Γ(X, U) →+* S)
      (i : S →+* R), IsLocalHom i → i.comp b = a →
        ((I.ideal U).map b).IsPrincipal → Function.Surjective i := by
  let e' := CommRingCat.ofHom e.toRingHom
  have he : CategoryStruct.comp (CategoryStruct.comp (Spec.map e') (Y.fromSpecStalk y)) f =
      CategoryStruct.comp (Spec.map (CommRingCat.ofHom a)) U.property.fromSpec := by
    have eq : CategoryStruct.comp (X.presheaf.germ _ _ hy) (CategoryStruct.comp (f.stalkMap y) e') = CommRingCat.ofHom a := by
      ext t
      exact comm t
    erw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← U.property.fromSpecStalk_eq_fromSpecStalk hy, IsAffineOpen.fromSpecStalk, ← eq]
    simp only [Spec.map_comp, Category.assoc]
  have hp := h.localLiftCriterion U ⟨_, hy⟩ a inj
  refine ⟨hp.exists_iff.mp ⟨_, he⟩, ?_⟩
  intro S _ _ _ b i hi eq principal
  subst a
  obtain ⟨g, hg⟩ := (h.localLiftCriterion U ⟨_, hy⟩ b (Function.Injective.of_comp inj)).exists_iff.mpr principal
  have : IsLocalHom e'.hom := ⟨fun x h => (isUnit_map_iff e x).mp h⟩
  have : IsLocalHom (CommRingCat.ofHom i).hom := hi
  refine surjective_of_factor y e' e.surjective (CommRingCat.ofHom i) g (hp.unique ?_ he)
  rw [Category.assoc, hg, ← Spec.map_comp_assoc]
  rfl

private lemma range_algebra {T : Type u} [CommRing T] (b : T →+* K)
    (inj : Function.Injective b) {A : Subalgebra k K} (hle : A.toSubring ≤ b.range) :
    ∃ (R : Subalgebra k K) (e : T ≃+* R), A ≤ R ∧ ∀ t, (e t : K) = b t := by
  let R : Subalgebra k K :=
    { b.range with algebraMap_mem' := fun x => hle (A.algebraMap_mem x) }
  have bij : Function.Bijective b.rangeRestrict :=
    ⟨fun _ _ h => inj (congrArg Subtype.val h), b.rangeRestrict_surjective⟩
  exact ⟨R, RingEquiv.ofBijective _ bij, hle, fun _ => rfl⟩

lemma Realization.exists_stalkEquiv_of_blowup {ι : Type u} (D : Realization X k K ι)
    (h : IsProperModel I f) (y : Y) {i : ι} (hy : f y ∈ (D.chart i).1)
    {M : Submodule k K} (hne : M ≠ 0) (hle : M ≤ (D.coordRing i).toSubmodule)
    (heq : (I.ideal (D.chart i)).map (D.coordEquiv i) = ideal (D.coordRing i) M) :
    ∃ (R : Subalgebra k K) (_ : IsLocalRing R) (e : Y.presheaf.stalk y ≃+* R),
      IsPoint (D.coordRing i) M R ∧
      ∀ a, (e (f.stalkMap y (X.presheaf.germ _ _ hy a)) : K) = D.coordEquiv i a := by
  
  obtain ⟨x, hx, b, hb, hb'⟩ := exists_embedding h y hy
  let g := (D.localRing x).val.toRingHom.comp ((D.stalkEquiv x).toRingHom.comp b)
  have hg : Function.Injective g := Subtype.val_injective.comp ((D.stalkEquiv x).injective.comp hb)
  have hgc (a) : g (f.stalkMap y (X.presheaf.germ _ _ hy a)) = D.coordEquiv i a := by
    simp only [g, RingHom.comp_apply, hb']
    exact D.map_germ hx a
  have hga : (D.coordRing i).toSubring ≤ g.range := by
    rintro a ha
    obtain ⟨t, ht⟩ := (D.coordEquiv i).surjective ⟨a, ha⟩
    exact ⟨_, (hgc t).trans (congrArg Subtype.val ht)⟩
  obtain ⟨R, e, hR, he⟩ := range_algebra g hg hga
  have : IsLocalRing R := IsLocalRing.of_surjective' e.toRingHom e.surjective
  refine ⟨R, this, e, ?_, fun a => (he _).trans (hgc a)⟩
  
  let φ {S : Subalgebra k K} (hS : D.coordRing i ≤ S) :=
    (Subalgebra.inclusion hS).toRingHom.comp (D.coordEquiv i).toRingHom
  have hp {S : Subalgebra k K} (hS : D.coordRing i ≤ S) :
      ((I.ideal (D.chart i)).map (φ hS)).IsPrincipal ↔ Principal S M := by
    rw [← Ideal.map_map]
    change (((I.ideal (D.chart i)).map (D.coordEquiv i)).map (Subalgebra.inclusion hS)).IsPrincipal ↔ _
    rw [heq, map_ideal hS hle]
    exact ideal_isPrincipal_iff (fun _ ha => hS (hle ha))
  obtain ⟨hp₁, hp₂⟩ := principal_minimal h y hy e (φ hR)
    ((Subalgebra.inclusion_injective hR).comp (D.coordEquiv i).injective)
    (fun a => Subtype.ext ((he _).trans (hgc a)))
  refine ⟨hR, hne, (hp hR).mp hp₁, ?_⟩
  intro S _ hS hpS hs a ha
  obtain ⟨s, hs'⟩ := hp₂ S (φ hS) (Subalgebra.inclusion hs.le).toRingHom
    ⟨hs.isLocalHom.1⟩ (by ext; rfl) ((hp hS).mpr hpS) ⟨a, ha⟩
  rw [← show (s : K) = a from congrArg Subtype.val hs']
  exact s.2

end OAI.AlgebraicGeometry.Resolution.Atlas
end


-- === MODULE OAI.AlgebraicGeometry.Resolution.Atlas.IdealSheaves ===
section

open OAI.RingTheory.CommonField

noncomputable section

universe u

open OAI.AlgebraicGeometry.IdealSheaf

namespace OAI.AlgebraicGeometry.Resolution.Atlas.Realization

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} {k K ι : Type u} [Field k] [Field K] [Algebra k K]
  (D : Realization X k K ι)

private lemma ofIdeal_map_germ {i : ι} (I : Ideal Γ(X, D.chart i))
    {x : X} (hx : x ∈ (D.chart i).1) :
    ofIdeal ((I.map (X.presheaf.germ _ _ hx).hom).map (D.stalkEquiv x)) =
      extendSpan (D.localRing x) (ofIdeal (I.map (D.coordEquiv i))) := by
  let g := (X.presheaf.germ _ _ hx).hom
  let p := (Subalgebra.inclusion (D.localization hx).le).toRingHom
  have e : (D.stalkEquiv x).toRingHom.comp g = p.comp (D.coordEquiv i).toRingHom :=
    RingHom.ext (D.map_germ_eq_inclusion hx)
  have e' :
      (I.map g).map (D.stalkEquiv x).toRingHom = (I.map (D.coordEquiv i).toRingHom).map p := by
    rw [Ideal.map_map, Ideal.map_map, e]
  exact (congrArg ofIdeal e').trans (ofIdeal_map (D.localization hx).le _)

theorem exists_marking [IsIntegral X] (I : X.IdealSheafData) (h : I ≠ ⊥) :
    ∃ a, IsMarking D.coordRing a ∧ ∀ i, (I.ideal (D.chart i)).map (D.coordEquiv i) = ideal (D.coordRing i) (a i) := by
  let a i := ofIdeal ((I.ideal (D.chart i)).map (D.coordEquiv i))
  refine ⟨a, {
    agree := ?_
    ne_zero := ?_
    stable := fun _ ↦ stable_ofIdeal _
    le := fun _ ↦ ofIdeal_le _
  }, fun _ ↦ (ideal_ofIdeal _).symm⟩
  · intro i j
    apply extendSpan_eq_of_localizationOf
    intro R _ hR
    obtain ⟨x, hx, rfl⟩ := D.exists_point ((D.overlap i j).localization R hR)
    have hx' : x ∈ (D.chart j).1 := D.mem_of_le (le_sup_right.trans hR.le)
    dsimp only [a]
    rw [← D.ofIdeal_map_germ _ hx, ← D.ofIdeal_map_germ _ hx',
      ← stalk_eq I hx, ← stalk_eq I hx']
  · intro i
    have := D.nonempty i
    dsimp only [a]
    rw [ofIdeal_ne_zero, Ne, Ideal.map_eq_bot_iff_of_injective (D.coordEquiv i).injective]
    exact IdealSheaf.ideal_ne_bot h _

theorem exists_idealSheaf [Nonempty ι] {a} (h : IsMarking D.coordRing a) :
    ∃ I : X.IdealSheafData, I ≠ ⊥ ∧
      ∀ i, (I.ideal (D.chart i)).map (D.coordEquiv i) = ideal (D.coordRing i) (a i) := by
  let J i := (ideal (D.coordRing i) (a i)).comap (D.coordEquiv i)
  have hJ (i) : (J i).map (D.coordEquiv i) = ideal (D.coordRing i) (a i) :=
    Ideal.map_comap_of_surjective _ (D.coordEquiv i).surjective _
  obtain ⟨I, hIJ⟩ := IdealSheaf.exists_of_stalks_agree D.chart D.cover J (by
    intro i j x hi hj
    have hinj : Function.Injective (Ideal.map (D.stalkEquiv x)) := by
      intro I I' e
      ext t
      rw [← Ideal.apply_mem_of_equiv_iff (f := D.stalkEquiv x), e, Ideal.apply_mem_of_equiv_iff]
    apply hinj
    apply ofIdeal_injective
    rw [D.ofIdeal_map_germ, D.ofIdeal_map_germ, hJ, hJ,
      (h.stable i).ofIdeal_ideal_eq (h.le i), (h.stable j).ofIdeal_ideal_eq (h.le j)]
    exact extendSpan_eq_of_le (sup_le (D.localization hi).le (D.localization hj).le) (h.agree i j))
  have hI (i) : (I.ideal (D.chart i)).map (D.coordEquiv i) = ideal (D.coordRing i) (a i) := by
    rw [hIJ, hJ]
  refine ⟨I, ?_, hI⟩
  rintro rfl
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply (ideal_ne_bot (h.le i)).mpr (h.ne_zero i)
  rw [← hI]
  exact Ideal.map_bot

end OAI.AlgebraicGeometry.Resolution.Atlas.Realization
end


-- === MODULE OAI.RingTheory.LocalAlgebra.RegularSmooth ===
section

section

open Function IsLocalRing TensorProduct KaehlerDifferential

namespace OAI.RingTheory.LocalAlgebra

variable {K R P : Type*}
variable [Field K]
variable [CommRing R] [IsLocalRing R] [Algebra K R]
variable [CommRing P] [IsLocalRing P]

section

private lemma tensor_ideal_zero (I : Ideal P) (x : I) :
    (1 : ResidueField P) ⊗ₜ[P] x = 0 ↔ (x : P) ∈ maximalIdeal P * I := by
  have he : (maximalIdeal P • (⊤ : Submodule P I)).map I.subtype = maximalIdeal P * I := by
    rw [Submodule.map_smul'', Submodule.map_subtype_top, smul_eq_mul]
  change (1 : P ⧸ maximalIdeal P) ⊗ₜ[P] x = 0 ↔ _
  rw [← (quotTensorEquivQuotSMul I (maximalIdeal P)).map_eq_zero_iff,
    quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero, ← he]
  refine ⟨fun h => ⟨x, h, rfl⟩, ?_⟩
  rintro ⟨y, hy, e⟩
  exact (Subtype.ext e : y = x) ▸ hy

section

variable [Algebra K P] [Algebra.EssFiniteType K P] [Algebra.FormallySmooth K P]

variable (K) in

lemma formallySmooth_quotient_iff_differential [Algebra P R] [IsScalarTower K P R]
    (h : Surjective (algebraMap P R)) :
    Algebra.FormallySmooth K R ↔
    ∀ x ∈ RingHom.ker (algebraMap P R),
      ((1 : ResidueField P) ⊗ₜ[P] D K P x = 0 ↔
        x ∈ maximalIdeal P * RingHom.ker (algebraMap P R)) := by
  have : Module.Free P Ω[P⁄K] := Module.free_of_flat_of_isLocalRing
  have := Algebra.EssFiniteType.isNoetherianRing K P
  have hk : RingHom.ker (algebraMap P R) ≤ RingHom.ker (residue P) :=
    (le_maximalIdeal (RingHom.ker_ne_top _)).trans ker_residue.ge
  let := ((algebraMap P R).liftOfSurjective h ⟨residue P, hk⟩).toAlgebra
  have : IsScalarTower P R (ResidueField P) :=
    IsScalarTower.of_algebraMap_eq' ((algebraMap P R).liftOfSurjective_comp h
      ⟨residue P, hk⟩).symm
  have hm : maximalIdeal R ≤ RingHom.ker (algebraMap R (ResidueField P)) := by
    rw [← map_maximalIdeal_of_surjective _ h, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, ← IsScalarTower.algebraMap_apply]
    exact (residue_eq_zero_iff x).mpr hx
  rw [Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange _ _ h
    (IsNoetherian.noetherian _) hm]
  constructor
  · intro inj x hx
    have hi := inj.eq_iff (a := (1 : ResidueField P) ⊗ₜ[P] ⟨x, hx⟩) (b := 0)
    rw [map_zero, cotangentComplexBaseChange_tmul, kerToTensor_apply, one_smul,
      tensor_ideal_zero] at hi
    exact hi
  · intro hv
    rw [injective_iff_map_eq_zero]
    intro z
    obtain ⟨x, rfl⟩ := mk_surjective P _ (ResidueField P) residue_surjective z
    rw [mk_apply, cotangentComplexBaseChange_tmul, kerToTensor_apply, one_smul,
      tensor_ideal_zero]
    exact (hv _ x.2).mp

variable [PerfectField K]

variable (K) in
lemma differential_zero_iff_mem_sq {x : P} (hx : x ∈ maximalIdeal P) :
    (1 : ResidueField P) ⊗ₜ[P] D K P x = 0 ↔ x ∈ maximalIdeal P ^ 2 := by
  have h : Surjective (algebraMap P (ResidueField P)) := residue_surjective
  have := Algebra.EssFiniteType.of_surjective
    (IsScalarTower.toAlgHom K P (ResidueField P)) h
  have := (formallySmooth_quotient_iff_differential K h).mp inferInstance
  have e : RingHom.ker (algebraMap P (ResidueField P)) = maximalIdeal P := ker_residue
  rw [e] at this
  rw [pow_two]
  exact this x hx

variable (K) in
lemma formallySmooth_quotient_iff_ker_inf_sq_le [Algebra P R] [IsScalarTower K P R]
    (h : Surjective (algebraMap P R)) :
    Algebra.FormallySmooth K R ↔
      RingHom.ker (algebraMap P R) ⊓ maximalIdeal P ^ 2 ≤
        maximalIdeal P * RingHom.ker (algebraMap P R) := by
  have hk : RingHom.ker (algebraMap P R) ≤ maximalIdeal P :=
    le_maximalIdeal (RingHom.ker_ne_top _)
  rw [formallySmooth_quotient_iff_differential K h]
  constructor
  · exact fun hv _ hx =>
      (hv _ hx.1).mp ((differential_zero_iff_mem_sq K (hk hx.1)).mpr hx.2)
  · intro h' x hx
    rw [differential_zero_iff_mem_sq K (hk hx)]
    refine ⟨fun hm => h' ⟨hx, hm⟩, ?_⟩
    rw [pow_two]
    exact fun hx' => Ideal.mul_mono_right hk hx'

end

lemma exists_localizedPolynomial_presentation (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing B]
    [Algebra A B] [Algebra.EssFiniteType A B] :
    ∃ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) A)) (_ : p.IsPrime)
      (g : Localization.AtPrime p →ₐ[A] B), Surjective g := by
  obtain ⟨S, M, _, _⟩ := (Algebra.essFiniteType_iff_exists_subalgebra A B).mp inferInstance
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType A S)
  let f' := S.val.comp f
  let p := (maximalIdeal B).comap f'
  have : p.IsPrime := inferInstance
  have hp (x) : x ∈ p.primeCompl ↔ IsUnit (f' x) := not_not
  let g : Localization.AtPrime p →ₐ[A] B := IsLocalization.liftAlgHom
    (f := f') (M := p.primeCompl) (fun x => (hp x).mp x.2)
  refine ⟨n, p, this, g, ?_⟩
  intro b
  obtain ⟨⟨a, d, hd⟩, e⟩ := IsLocalization.surj M b
  obtain ⟨a, rfl⟩ := hf a
  obtain ⟨d, rfl⟩ := hf d
  have hd' : d ∈ p.primeCompl := (hp d).mpr (IsLocalization.map_units B (M := M) ⟨f d, hd⟩)
  refine ⟨IsLocalization.mk' (M := p.primeCompl) _ a ⟨d, hd'⟩, ?_⟩
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_mk'_spec, mul_comm]
  exact e.symm

end

variable (K R) in

theorem regular_iff_formallySmooth [PerfectField K] [Algebra.EssFiniteType K R] :
    IsRegularLocalRing R ↔ Algebra.FormallySmooth K R := by
  obtain ⟨n, p, _, g, hg⟩ := exists_localizedPolynomial_presentation K R
  let S := MvPolynomial (Fin n) K
  let A := Localization.AtPrime p
  let : Algebra A R := g.toAlgebra
  have : IsScalarTower K A R := .of_algebraMap_eq' g.comp_algebraMap.symm
  have : Algebra.FormallySmooth S A := .of_isLocalization p.primeCompl
  have : Algebra.FormallySmooth K A := .comp _ S _
  change Surjective (algebraMap A R) at hg
  rw [regular_quotient_iff_ker_inf_sq_le _ hg, formallySmooth_quotient_iff_ker_inf_sq_le K hg]

end OAI.RingTheory.LocalAlgebra
end


-- === MODULE OAI.AlgebraicGeometry.Smooth.Regular ===
section

section

universe u

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.Smooth

variable {k : Type u} [Field k] {X : Scheme.{u}}

private noncomputable def stalkFieldIso (x : PrimeSpectrum k) :
    CommRingCat.of k ≅ (Spec (.of k)).presheaf.stalk x := by
  let e : k ≃ₐ[k] (Spec.structureSheaf k).presheaf.stalk x :=
    IsLocalization.atUnits k x.asIdeal.primeCompl fun a ha ↦
      (IsUnit.mem_submonoid_iff _).mpr <| isUnit_iff_ne_zero.mpr fun h ↦
      ha (h ▸ x.asIdeal.zero_mem)
  exact e.toRingEquiv.toCommRingCatIso

lemma exists_stalk_algebra_formallySmooth_iff (π : X ⟶ Spec (.of k))
    [LocallyOfFiniteType π] (x : X) :
    ∃ _ : Algebra k (X.presheaf.stalk x), Algebra.EssFiniteType k (X.presheaf.stalk x) ∧
      (Algebra.FormallySmooth k (X.presheaf.stalk x) ↔ (π.stalkMap x).hom.FormallySmooth) :=
  let e := stalkFieldIso (π x)
  ⟨((π.stalkMap x).hom.comp e.hom.hom).toAlgebra,
    (RingHom.EssFiniteType.respectsIso.cancel_left_isIso e.hom (π.stalkMap x)).mpr
      (LocallyOfFiniteType.stalkMap π x),
    RingHom.FormallySmooth.respectsIso.cancel_left_isIso e.hom (π.stalkMap x)⟩

lemma essFiniteType_stalk (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π] (x : X) :
    ∃ _ : Algebra k (X.presheaf.stalk x), Algebra.EssFiniteType k (X.presheaf.stalk x) := by
  obtain ⟨a, ha, -⟩ := exists_stalk_algebra_formallySmooth_iff π x
  exact ⟨a, ha⟩

lemma mem_smoothLocus_iff_regular [PerfectField k]
    (π : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation π] (x : X) :
    x ∈ π.smoothLocus ↔ IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨alg, hft, h⟩ := exists_stalk_algebra_formallySmooth_iff π x
  exact Scheme.Hom.mem_smoothLocus.trans
    (h.symm.trans (OAI.RingTheory.LocalAlgebra.regular_iff_formallySmooth k _).symm)

lemma smooth_of_regular [PerfectField k]
    (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    (hX : ∀ x, IsRegularLocalRing (X.presheaf.stalk x)) : Smooth π := by
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact Scheme.Hom.smoothLocus_eq_top_iff.mp <| top_unique fun x _ ↦
    (mem_smoothLocus_iff_regular π x).mpr (hX x)

end OAI.AlgebraicGeometry.Smooth
end


-- === MODULE OAI.RingTheory.CommonField.FiniteGeneration ===
section

section

open scoped Pointwise

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {A B : Subalgebra k K} {M N : Submodule k K} {s t : Set K} {x y : K}

variable {ι : Type*} {u : Finset ι} {F : ι → Submodule k K}

lemma finitelyGenerated_congr (h : extendSpan A M = extendSpan A N) :
    FinitelyGenerated A M ↔ FinitelyGenerated A N := by
  rw [FinitelyGenerated, FinitelyGenerated, h]

lemma FinitelyGenerated.extend (h : FinitelyGenerated A M) (hle : A ≤ B) :
    FinitelyGenerated B M := by
  obtain ⟨s, hs, hs'⟩ := h
  exact ⟨s, hs, by rw [← extendSpan_trans hle, hs', extendSpan_ringSpan hle]⟩

lemma finitelyGenerated_extendSpan (h : A ≤ B) :
    FinitelyGenerated B (extendSpan A M) ↔ FinitelyGenerated B M :=
  finitelyGenerated_congr (extendSpan_trans h _)

lemma finitelyGenerated_span (A : Subalgebra k K) (hs : s.Finite) :
    FinitelyGenerated A (Submodule.span k s) :=
  ⟨s, hs, rfl⟩

lemma finitelyGenerated_ringSpan (A : Subalgebra k K) (hs : s.Finite) :
    FinitelyGenerated A (ringSpan A s) :=
  ⟨s, hs, (stable_ringSpan A s).eq⟩

lemma finitelyGenerated_zero (A : Subalgebra k K) : FinitelyGenerated A 0 :=
  (principal_zero A).finitelyGenerated

lemma finitelyGenerated_one (A : Subalgebra k K) : FinitelyGenerated A 1 :=
  (principal_one A).finitelyGenerated

lemma finitelyGenerated_self (A : Subalgebra k K) : FinitelyGenerated A A.toSubmodule :=
  (unitSpan_self A).principal.finitelyGenerated

lemma finitelyGenerated_principalSpan (A : Subalgebra k K) (x : K) :
    FinitelyGenerated A (principalSpan A x) :=
  (principal_principalSpan A x).finitelyGenerated

lemma FinitelyGenerated.mul (h : FinitelyGenerated A M) (h' : FinitelyGenerated A N) :
    FinitelyGenerated A (M * N) := by
  obtain ⟨s, hs, hs'⟩ := h
  obtain ⟨t, ht, ht'⟩ := h'
  exact ⟨s * t, hs.mul ht, by rw [extendSpan_mul, hs', ht', ringSpan_mul]⟩

lemma FinitelyGenerated.pow (h : FinitelyGenerated A M) (n : ℕ) : FinitelyGenerated A (M ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact finitelyGenerated_one _
  | succ _ ih => rw [pow_succ]; exact ih.mul h

lemma FinitelyGenerated.prod (h : ∀ i ∈ u, FinitelyGenerated A (F i)) :
    FinitelyGenerated A (∏ i ∈ u, F i) :=
  Finset.prod_induction F (FinitelyGenerated A) (fun _ _ => FinitelyGenerated.mul)
    (finitelyGenerated_one _) h

lemma FinitelyGenerated.sup (h : FinitelyGenerated A M) (h' : FinitelyGenerated A N) :
    FinitelyGenerated A (M ⊔ N) := by
  obtain ⟨s, hs, hs'⟩ := h
  obtain ⟨t, ht, ht'⟩ := h'
  exact ⟨s ∪ t, hs.union ht, by rw [extendSpan_sup, hs', ht', ringSpan_union]⟩

lemma FinitelyGenerated.iSup {α : Sort*} [Finite α] {F : α → Submodule k K}
    (h : ∀ i, FinitelyGenerated A (F i)) : FinitelyGenerated A (⨆ i, F i) := by
  choose s hs hs' using h
  exact ⟨⋃ i, s i, Set.finite_iUnion hs, by rw [extendSpan_iSup, ringSpan_iUnion]; exact iSup_congr hs'⟩

lemma FinitelyGenerated.add (h : FinitelyGenerated A M) (h' : FinitelyGenerated A N) :
    FinitelyGenerated A (M + N) := h.sup h'

lemma FinitelyGenerated.sum (h : ∀ i ∈ u, FinitelyGenerated A (F i)) :
    FinitelyGenerated A (∑ i ∈ u, F i) :=
  Finset.sum_induction F (FinitelyGenerated A) (fun _ _ => FinitelyGenerated.add)
    (finitelyGenerated_zero _) h

lemma finitelyGenerated_iff_fg : FinitelyGenerated A M ↔ (Submodule.span A (M : Set K)).FG := by
  rw [FinitelyGenerated, Submodule.fg_def]
  simp only [extendSpan_eq, ringSpan_eq, Submodule.restrictScalars_inj]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

lemma FinitelyGenerated.fg (h : FinitelyGenerated A M) : (Submodule.span A (M : Set K)).FG :=
  finitelyGenerated_iff_fg.mp h

lemma FinitelyGenerated.exists_subset (h : FinitelyGenerated A M)
    (hs : extendSpan A M = ringSpan A s) :
    ∃ t ⊆ s, t.Finite ∧ extendSpan A M = ringSpan A t := by
  have hfg := h.fg
  rw [extendSpan_eq, ringSpan_eq, Submodule.restrictScalars_inj] at hs
  rw [hs, Submodule.fg_span_iff_fg_span_finset_subset] at hfg
  obtain ⟨t, ht, ht'⟩ := hfg
  exact ⟨t, ht, t.finite_toSet, by rw [extendSpan_eq, ringSpan_eq, hs, ht']⟩

lemma FinitelyGenerated.exists_generators (h : FinitelyGenerated A M) :
    ∃ s ⊆ (M : Set K), s.Finite ∧ extendSpan A M = ringSpan A s :=
  h.exists_subset (ringSpan_coe A M).symm

lemma FinitelyGenerated.exists_finset_of_le_iSup (h : FinitelyGenerated A M)
    (hle : extendSpan A M ≤ ⨆ i, extendSpan A (F i)) :
    ∃ s : Finset ι, extendSpan A M ≤ ⨆ i ∈ s, extendSpan A (F i) := by
  simp only [extendSpan_eq, ← Submodule.restrictScalars_iSup,
    Submodule.restrictScalars_le] at hle ⊢
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (Submodule.fg_iff_compact _).mp h.fg
    (Set.range fun s : Finset ι => ⨆ i ∈ s, Submodule.span ↥A (F i : Set K))
    (⨆ i, Submodule.span ↥A (F i : Set K))
    ⟨_, ∅, rfl⟩
    (by
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
      classical
      exact ⟨_, ⟨s ∪ t, rfl⟩,
        iSup₂_le fun i hi => le_iSup₂_of_le i (Finset.mem_union_left _ hi) le_rfl,
        iSup₂_le fun i hi => le_iSup₂_of_le i (Finset.mem_union_right _ hi) le_rfl⟩)
    ⟨by rintro _ ⟨s, rfl⟩; exact iSup₂_le fun i _ => le_iSup (fun j => Submodule.span ↥A (F j : Set K)) i,
     fun b hb => iSup_le fun i => le_trans (le_iSup₂_of_le i (Finset.mem_singleton_self i) le_rfl) (hb ⟨{i}, rfl⟩)⟩
    hle
  exact ⟨s, hs⟩

lemma mem_ringSpan_finite (hx : x ∈ ringSpan A s) :
    ∃ t ⊆ s, t.Finite ∧ x ∈ ringSpan A t := by
  obtain ⟨t, ht, ht'⟩ := Submodule.mem_span_finite_of_mem_span (mem_ringSpan_iff.mp hx)
  exact ⟨t, ht, t.finite_toSet, mem_ringSpan_iff.mpr ht'⟩

lemma ideal_fg_iff (h : M ≤ A.toSubmodule) : (ideal A M).FG ↔ FinitelyGenerated A M := by
  change Submodule.FG (ideal A M) ↔ _
  rw [Submodule.fg_def]
  constructor
  · rintro ⟨s, hs, hs'⟩
    exact ⟨_, hs.image _, (ideal_eq_span_iff h s).mp hs'.symm⟩
  · rintro ⟨s, hs, hs'⟩
    have hsub : s ⊆ A := (stable_self A).ringSpan_le.mp (hs' ▸ extendSpan_le_self.mpr h)
    refine ⟨_, hs.preimage Subtype.val_injective.injOn, ?_⟩
    rw [← ideal_extendSpan (le_refl A), hs', ideal_ringSpan hsub]

lemma finitelyGenerated_ofIdeal {I : Ideal A} : FinitelyGenerated A (ofIdeal I) ↔ I.FG := by
  rw [← ideal_fg_iff (ofIdeal_le I), ideal_ofIdeal]

section

variable [IsNoetherianRing A]

lemma FinitelyGenerated.of_le_extendSpan (h : FinitelyGenerated A M) (hle : N ≤ extendSpan A M) :
    FinitelyGenerated A N := by
  rw [← extendSpan_le_extendSpan, extendSpan_eq, extendSpan_eq, Submodule.restrictScalars_le] at hle
  exact finitelyGenerated_iff_fg.mpr (h.fg.of_le hle)

lemma FinitelyGenerated.of_le (h : FinitelyGenerated A M) (hle : N ≤ M) : FinitelyGenerated A N :=
  h.of_le_extendSpan (hle.trans (le_extendSpan A M))

lemma finitelyGenerated_of_le (h : M ≤ A.toSubmodule) : FinitelyGenerated A M :=
  (finitelyGenerated_self A).of_le h

lemma FinitelyGenerated.div (h : FinitelyGenerated A M) (hne : N ≠ 0) :
    FinitelyGenerated A (M / N) := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
  apply (h.mul (principal_span_singleton A x⁻¹).finitelyGenerated).of_le
  intro y hy
  exact Submodule.mem_mul_span_singleton.mpr
    ⟨_, Submodule.mem_div_iff_forall_mul_mem.mp hy x hx, mul_inv_cancel_right₀ hx0 y⟩

end

end OAI.RingTheory.CommonField
end


-- === DESCENT HELPERS ===
section


open scoped TensorProduct
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData
open OAI.RingTheory OAI.RingTheory.CommonField OAI.RingTheory.LocalAlgebra
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.IdealSheaf
open OAI.AlgebraicGeometry.Resolution OAI.AlgebraicGeometry.Resolution.Atlas

section DescentHelpers

universe u v

/-! ### 1. FormallySmooth descends along any field extension `k₀ → k` -/

lemma formallySmooth_of_baseChange {k₀ : Type u} {k : Type v} {B₀ : Type u}
    [Field k₀] [Field k] [Algebra k₀ k] [CommRing B₀] [Algebra k₀ B₀]
    [Algebra.FormallySmooth k (k ⊗[k₀] B₀)] :
    Algebra.FormallySmooth k₀ B₀ := by
  obtain ⟨π, hπ1⟩ : ∃ π : k →ₗ[k₀] k₀, π 1 = 1 := by
    let p : Submodule k₀ k := Submodule.span k₀ {(1 : k)}
    obtain ⟨q, hq⟩ := Submodule.exists_isCompl p
    let proj : k →ₗ[k₀] p := p.projectionOnto q hq
    let coord : p →ₗ[k₀] k₀ :=
      { toFun := fun x => Classical.choose (Submodule.mem_span_singleton.mp x.2)
        map_add' := fun x y => by
          have hx := Classical.choose_spec (Submodule.mem_span_singleton.mp x.2)
          have hy := Classical.choose_spec (Submodule.mem_span_singleton.mp y.2)
          have hxy := Classical.choose_spec (Submodule.mem_span_singleton.mp (x + y).2)
          have heq : (Classical.choose (Submodule.mem_span_singleton.mp (x + y).2) • (1 : k)) =
              (Classical.choose (Submodule.mem_span_singleton.mp x.2) +
                Classical.choose (Submodule.mem_span_singleton.mp y.2)) • (1 : k) := by
            rw [hxy, add_smul, hx, hy]; rfl
          apply (algebraMap k₀ k).injective
          simpa [Algebra.smul_def, map_add] using heq
        map_smul' := fun c x => by
          have hx := Classical.choose_spec (Submodule.mem_span_singleton.mp x.2)
          have hcx := Classical.choose_spec (Submodule.mem_span_singleton.mp (c • x).2)
          have heq : (Classical.choose (Submodule.mem_span_singleton.mp (c • x).2) • (1 : k)) =
              (c * Classical.choose (Submodule.mem_span_singleton.mp x.2)) • (1 : k) := by
            rw [hcx, mul_smul, hx]; rfl
          apply (algebraMap k₀ k).injective
          simpa [Algebra.smul_def, map_mul] using heq }
    refine ⟨coord.comp proj, ?_⟩
    have hmem : (1 : k) ∈ p := Submodule.subset_span (Set.mem_singleton 1)
    have hproj : proj 1 = ⟨1, hmem⟩ := Submodule.projectionOnto_apply_left hq ⟨1, hmem⟩
    simp only [LinearMap.comp_apply, hproj]
    have hspec := Classical.choose_spec (Submodule.mem_span_singleton.mp hmem)
    apply (algebraMap k₀ k).injective
    simp only [coord, LinearMap.coe_mk, AddHom.coe_mk, map_one]
    rw [Algebra.smul_def, mul_one] at hspec
    exact hspec
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro T _ _ I hI g
  let T' := k ⊗[k₀] T
  let incT : T →ₐ[k₀] T' := Algebra.TensorProduct.includeRight
  let I' : Ideal T' := I.map incT.toRingHom
  have hI' : I' ^ 2 = ⊥ := by
    rw [← Ideal.map_pow, hI, Ideal.map_bot]
  let mkI : T →ₐ[k₀] T ⧸ I := Ideal.Quotient.mkₐ k₀ I
  let q' : T' →ₐ[k] k ⊗[k₀] (T ⧸ I) := Algebra.TensorProduct.map (AlgHom.id k k) mkI
  have hker_q' : ∀ z : T', q' z = 0 → z ∈ I' := by
    classical
    let b := Module.Basis.ofVectorSpace k₀ k
    let ι := Module.Basis.ofVectorSpaceIndex k₀ k
    let coeff : ι → T' →ₗ[k₀] T := fun j => TensorProduct.lift (LinearMap.lsmul k₀ T ∘ₗ b.coord j)
    let coeffQ : ι → (k ⊗[k₀] (T ⧸ I)) →ₗ[k₀] (T ⧸ I) :=
      fun j => TensorProduct.lift (LinearMap.lsmul k₀ (T ⧸ I) ∘ₗ b.coord j)
    have hcomm : ∀ (j : ι) (x : T'), mkI (coeff j x) = coeffQ j (q' x) := by
      intro j x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul c t =>
        change mkI (b.coord j c • t) = coeffQ j (q' (c ⊗ₜ[k₀] t))
        rw [show q' (c ⊗ₜ[k₀] t) = c ⊗ₜ[k₀] mkI t from Algebra.TensorProduct.map_tmul _ _ _ _]
        change mkI (b.coord j c • t) = b.coord j c • mkI t
        exact map_smul mkI _ _
      | add x y ihx ihy => simp [map_add, ihx, ihy]
    have hcoeff_fin : ∀ x : T', ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
        x = ∑ j ∈ t, b j ⊗ₜ[k₀] coeff j x := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => exact ⟨∅, fun t _ => by simp⟩
      | tmul c t =>
        refine ⟨(b.repr c).support, fun s hs => ?_⟩
        have hsum : c = ∑ j ∈ s, b.repr c j • b j := by
          have h1 : c = ∑ j ∈ (b.repr c).support, b.repr c j • b j := by
            conv_lhs => rw [← b.linearCombination_repr c]
            rw [Finsupp.linearCombination_apply, Finsupp.sum]
          conv_lhs => rw [h1]
          exact Finset.sum_subset hs fun j _ hj => by
            rw [Finsupp.notMem_support_iff.mp hj, zero_smul]
        conv_lhs => rw [hsum]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (b.repr c j • b j) ⊗ₜ[k₀] t = b j ⊗ₜ[k₀] (b.coord j c • t)
        rw [TensorProduct.smul_tmul]
        rfl
      | add x y ihx ihy =>
        obtain ⟨sx, hx⟩ := ihx
        obtain ⟨sy, hy⟩ := ihy
        refine ⟨sx ∪ sy, fun s hs => ?_⟩
        conv_lhs => rw [hx s (Finset.subset_union_left.trans hs), hy s (Finset.subset_union_right.trans hs)]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_add, TensorProduct.tmul_add]
    intro z hz
    obtain ⟨s, hs⟩ := hcoeff_fin z
    rw [hs s Finset.Subset.rfl]
    refine sum_mem fun j _ => ?_
    have hmem : coeff j z ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change mkI (coeff j z) = 0
      rw [hcomm j z, hz, map_zero]
    have h1 : (1 : k) ⊗ₜ[k₀] coeff j z ∈ I' := Ideal.mem_map_of_mem _ hmem
    have h2 : b j ⊗ₜ[k₀] coeff j z = (b j ⊗ₜ[k₀] (1 : T)) * ((1 : k) ⊗ₜ[k₀] coeff j z) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [h2]
    exact I'.mul_mem_left _ h1
  let liftQuot : T ⧸ I →ₐ[k₀] T' ⧸ I' :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ k₀ I').comp incT) fun a ha => by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  let g' : k ⊗[k₀] B₀ →ₐ[k] T' ⧸ I' :=
    Algebra.TensorProduct.lift (Algebra.ofId k (T' ⧸ I')) (liftQuot.comp g) fun _ _ => Commute.all _ _
  obtain ⟨f', hf'⟩ := Algebra.FormallySmooth.comp_surjective k (k ⊗[k₀] B₀) I' hI' g'
  let f₁ : B₀ →ₐ[k₀] T' := (f'.restrictScalars k₀).comp Algebra.TensorProduct.includeRight
  let πT : T' →ₗ[k₀] T := TensorProduct.lift (LinearMap.lsmul k₀ T ∘ₗ π)
  let πQ : (k ⊗[k₀] (T ⧸ I)) →ₗ[k₀] (T ⧸ I) := TensorProduct.lift (LinearMap.lsmul k₀ (T ⧸ I) ∘ₗ π)
  have hπT_tmul : ∀ (c : k) (t : T), πT (c ⊗ₜ[k₀] t) = π c • t := fun _ _ => rfl
  have hπQ_tmul : ∀ (c : k) (t : T ⧸ I), πQ (c ⊗ₜ[k₀] t) = π c • t := fun _ _ => rfl
  have hπT_one : ∀ t : T, πT ((1 : k) ⊗ₜ[k₀] t) = t := fun t => by simp [hπT_tmul, hπ1]
  have hπT_mul_left : ∀ (t : T) (x : T'), πT (((1 : k) ⊗ₜ[k₀] t) * x) = t * πT x := by
    intro t x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c s =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hπT_tmul, hπT_tmul, mul_smul_comm]
    | add x y ihx ihy => simp [mul_add, map_add, ihx, ihy]
  have hπT_mul_right : ∀ (x : T') (t : T), πT (x * ((1 : k) ⊗ₜ[k₀] t)) = πT x * t := by
    intro x t
    rw [mul_comm, hπT_mul_left, mul_comm]
  have hπ_comm : ∀ x : T', mkI (πT x) = πQ (q' x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c t =>
      rw [hπT_tmul, show q' (c ⊗ₜ[k₀] t) = c ⊗ₜ[k₀] mkI t from Algebra.TensorProduct.map_tmul _ _ _ _,
        hπQ_tmul, map_smul]
    | add x y ihx ihy => simp [map_add, ihx, ihy]
  have hq'_f₁ : ∀ b : B₀, q' (f₁ b) = (1 : k) ⊗ₜ[k₀] g b := by
    intro b
    have h1 : Ideal.Quotient.mk I' (f₁ b) = liftQuot (g b) := by
      have h := AlgHom.congr_fun hf' ((1 : k) ⊗ₜ[k₀] b)
      change Ideal.Quotient.mk I' (f₁ b) = g' ((1 : k) ⊗ₜ[k₀] b) at h
      rw [h]
      simp [g', Algebra.TensorProduct.lift_tmul]
    have hq'_zero : ∀ y ∈ I', q' y = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
        (fun r x _ hx => by simp [hx]) hy
      rintro _ ⟨a, ha, rfl⟩
      change q' ((1 : k) ⊗ₜ[k₀] a) = 0
      rw [Algebra.TensorProduct.map_tmul]
      have h0 : mkI a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
      rw [h0, TensorProduct.tmul_zero]
    let t0 : T := Quotient.out (g b)
    have hout : Ideal.Quotient.mk I t0 = g b := Quotient.out_eq (g b)
    have hdiff : f₁ b - (1 : k) ⊗ₜ[k₀] t0 ∈ I' := by
      rw [← Ideal.Quotient.eq, h1]
      change liftQuot (g b) = Ideal.Quotient.mk I' (incT t0)
      rw [← hout]
      rfl
    have := hq'_zero _ hdiff
    rw [map_sub, sub_eq_zero] at this
    rw [this]
    change (Algebra.TensorProduct.map (AlgHom.id k k) mkI) ((1 : k) ⊗ₜ[k₀] t0) = _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact congrArg ((1 : k) ⊗ₜ[k₀] ·) hout
  have hmk_f₁ : ∀ b : B₀, mkI (πT (f₁ b)) = g b := by
    intro b
    rw [hπ_comm, hq'_f₁, hπQ_tmul, hπ1, one_smul]
  have hδ_mem : ∀ b : B₀, f₁ b - (1 : k) ⊗ₜ[k₀] πT (f₁ b) ∈ I' := by
    intro b
    apply hker_q'
    rw [map_sub, hq'_f₁, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hmk_f₁, sub_self]
  have hπ_δ : ∀ b : B₀, πT (f₁ b - (1 : k) ⊗ₜ[k₀] πT (f₁ b)) = 0 := by
    intro b
    rw [map_sub, hπT_one, sub_self]
  refine ⟨
    { toFun := fun b => πT (f₁ b)
      map_one' := by rw [map_one]; exact hπT_one 1
      map_mul' := fun a b => by
        let δa := f₁ a - (1 : k) ⊗ₜ[k₀] πT (f₁ a)
        let δb := f₁ b - (1 : k) ⊗ₜ[k₀] πT (f₁ b)
        have hmul0 : δa * δb = 0 := by
          have hmem : δa * δb ∈ I' ^ 2 := by
            rw [pow_two]; exact Ideal.mul_mem_mul (hδ_mem a) (hδ_mem b)
          rw [hI'] at hmem
          exact hmem
        have hdecomp : f₁ (a * b) =
            (1 : k) ⊗ₜ[k₀] (πT (f₁ a) * πT (f₁ b)) +
            ((1 : k) ⊗ₜ[k₀] πT (f₁ a)) * δb +
            δa * ((1 : k) ⊗ₜ[k₀] πT (f₁ b)) + δa * δb := by
          rw [map_mul]
          have ha : f₁ a = (1 : k) ⊗ₜ[k₀] πT (f₁ a) + δa := by simp [δa]
          have hb : f₁ b = (1 : k) ⊗ₜ[k₀] πT (f₁ b) + δb := by simp [δb]
          conv_lhs => rw [ha, hb]
          rw [add_mul, mul_add, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          abel
        rw [hdecomp, hmul0, add_zero, map_add, map_add, hπT_one, hπT_mul_left, hπT_mul_right,
          hπ_δ a, hπ_δ b, mul_zero, zero_mul, add_zero, add_zero]
      map_zero' := by simp
      map_add' := fun a b => by simp
      commutes' := fun c => by
        rw [AlgHom.commutes, ← incT.commutes c]
        exact hπT_one _ },
    ?_⟩
  ext b
  exact hmk_f₁ b

/-! ### 2. SmoothOff -> FormallySmooth on principal localization A[1/f] -/

lemma formallySmooth_of_primeLocalizations {k : Type u} [Field k] [PerfectField k]
    {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    (hreg : ∀ p : PrimeSpectrum R, IsRegularLocalRing (Localization.AtPrime p.asIdeal)) :
    Algebra.FormallySmooth k R := by
  let π : Spec (.of R) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k R))
  have hft : LocallyOfFiniteType π := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hsm : Smooth π := by
    apply OAI.AlgebraicGeometry.Smooth.smooth_of_regular π
    intro x
    let U := isAffineOpen_top (Spec (.of R))
    let p := U.primeIdealOf (⟨x, trivial⟩ : (⊤ : (Spec (.of R)).Opens))
    let : Algebra Γ(Spec (.of R), ⊤) ((Spec (.of R)).presheaf.stalk x) :=
      (Spec (.of R)).presheaf.algebra_section_stalk (⟨x, trivial⟩ : (⊤ : (Spec (.of R)).Opens))
    have : IsLocalization p.asIdeal.primeCompl ((Spec (.of R)).presheaf.stalk x) :=
      U.isLocalization_stalk (⟨x, trivial⟩ : (⊤ : (Spec (.of R)).Opens))
    let eΓ : Γ(Spec (.of R), ⊤) ≃+* R := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
    let q : PrimeSpectrum R := ⟨p.asIdeal.map eΓ.toRingHom, Ideal.map_isPrime_of_equiv eΓ⟩
    have : q.asIdeal.IsPrime := q.isPrime
    have hq_map : p.asIdeal.primeCompl.map eΓ.toMonoidHom = q.asIdeal.primeCompl := by
      ext r
      simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
      constructor
      · rintro ⟨a, ha, rfl⟩ hr
        apply ha
        change eΓ.toRingHom a ∈ Ideal.map eΓ.toRingHom p.asIdeal at hr
        rw [← Ideal.mem_comap (f := eΓ.toRingHom), Ideal.comap_map_of_bijective eΓ.toRingHom eΓ.bijective] at hr
        exact hr
      · intro hr
        refine ⟨eΓ.symm r, fun ha => hr ?_, eΓ.apply_symm_apply r⟩
        have hmem := Ideal.mem_map_of_mem eΓ.toRingHom ha
        simpa [q] using hmem
    have := hreg q
    let eLoc : (Spec (.of R)).presheaf.stalk x ≃+* Localization.AtPrime q.asIdeal :=
      IsLocalization.ringEquivOfRingEquiv _ _ eΓ hq_map
    exact IsRegularLocalRing.of_ringEquiv eLoc.symm
  have hsmR : Algebra.Smooth k R := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at hsm
    exact RingHom.smooth_algebraMap.mp hsm
  exact hsmR.formallySmooth

lemma formallySmooth_away_of_smoothOff {k K : Type u} [Field k] [PerfectField k]
    [Field K] [Algebra k K] {A : Subalgebra k K} [Algebra.FiniteType k A]
    {b : Submodule k K} (hb : b ≤ A.toSubmodule) (hs : Graded.SmoothOff A b)
    {f : K} (hf : f ∈ b) (hf0 : f ≠ 0) :
    let Af := localizedSubalgebra A (Submonoid.powers (⟨f, hb hf⟩ : A))
    Algebra.FormallySmooth k Af := by
  intro Af
  have h0M : (0 : A) ∉ Submonoid.powers (⟨f, hb hf⟩ : A) := by
    rintro ⟨n, hn⟩
    have : f ^ n = 0 := congrArg Subtype.val hn
    exact pow_ne_zero n hf0 this
  have hloc_Af : LocalizationOf A Af := localizationOf_localizedSubalgebra _ h0M
  have hAf_eq : Af = A ⊔ Algebra.adjoin k ({f⁻¹} : Set K) := by
    apply le_antisymm
    · rintro x ⟨d, ⟨n, rfl⟩, hdx⟩
      have heq : x = (f⁻¹) ^ n * ((⟨f, hb hf⟩ : A) ^ n * x) := by
        change x = (f⁻¹) ^ n * (f ^ n * x)
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hf0, one_pow, one_mul]
      rw [heq]
      have h1 : f⁻¹ ∈ A ⊔ Algebra.adjoin k ({f⁻¹} : Set K) :=
        (le_sup_right : Algebra.adjoin k ({f⁻¹} : Set K) ≤ _) (Algebra.subset_adjoin (Set.mem_singleton f⁻¹))
      have h2 : ((⟨f, hb hf⟩ : A) ^ n : K) * x ∈ A ⊔ Algebra.adjoin k ({f⁻¹} : Set K) :=
        (le_sup_left : A ≤ _) hdx
      exact mul_mem (pow_mem h1 n) h2
    · rw [sup_le_iff, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      refine ⟨hloc_Af.le, ⟨⟨f, hb hf⟩, ⟨1, pow_one _⟩, ?_⟩⟩
      change f * f⁻¹ ∈ A
      rw [mul_inv_cancel₀ hf0]
      exact one_mem A
  have hft_Af : Algebra.FiniteType k Af := by
    rw [← Subalgebra.fg_iff_finiteType, hAf_eq]
    exact Subalgebra.FG.sup ((Subalgebra.fg_iff_finiteType A).mpr inferInstance)
      ⟨{f⁻¹}, by simp⟩
  apply formallySmooth_of_primeLocalizations
  intro p
  let R := primeLocalization Af p.asIdeal
  have hloc_p : LocalizationOf Af R := localizationOf_primeLocalization p.asIdeal
  have hloc_A : LocalizationOf A R := hloc_Af.trans hloc_p
  have hf_unit : UnitIn R f := by
    refine ⟨hloc_A.le (hb hf), hloc_p.le ⟨⟨f, hb hf⟩, ⟨1, pow_one _⟩, ?_⟩, hf0⟩
    change f * f⁻¹ ∈ A
    rw [mul_inv_cancel₀ hf0]
    exact one_mem A
  have hu : UnitSpan R b := unitSpan_of_mem_unitIn (fun _ hx => hloc_A.le (hb hx)) hf hf_unit
  have hsm : Algebra.FormallySmooth k R := hs R hloc_A hu
  have : Algebra.EssFiniteType k R := hloc_A.essFiniteType
  have hregR : IsRegularLocalRing R := (regular_iff_formallySmooth k R).mpr hsm
  exact IsRegularLocalRing.of_ringEquiv (primeLocalizationEquiv p.asIdeal).symm.toRingEquiv

/-! ### 3. Linear disjointness & tensor product isomorphism -/

lemma linearDisjoint_tensor_equiv {k K : Type u} [Field k] [Field K] [Algebra k K]
    (k₀ : Subfield k) (K₀ : Subfield K)
    [Algebra k₀ K₀] [IsScalarTower k₀ K₀ K]
    (hcalg : ∀ c : k₀, ((algebraMap k₀ K₀ c : K₀) : K) = algebraMap k K (c : k))
    (hld : ∀ (r : ℕ) (v : Fin r → K₀) (c : Fin r → k),
      LinearIndependent k₀ v →
      ∑ j, algebraMap k K (c j) * (v j : K) = 0 → ∀ j, c j = 0)
    (B₀ : Subalgebra k₀ K₀) :
    Nonempty (k ⊗[k₀] B₀ ≃ₐ[k] Algebra.adjoin k (Subtype.val '' (B₀ : Set K₀))) := by
  classical
  let B : Subalgebra k K := Algebra.adjoin k (Subtype.val '' (B₀ : Set K₀))
  let incB : B₀ →ₐ[k₀] B :=
    { toFun := fun x => ⟨(x : K₀), Algebra.subset_adjoin ⟨(x : K₀), x.2, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun c => Subtype.ext (hcalg c) }
  let μ : k ⊗[k₀] B₀ →ₐ[k] B :=
    Algebra.TensorProduct.lift (Algebra.ofId k B) incB fun _ _ => Commute.all _ _
  have hsurj : Function.Surjective μ := by
    intro y
    have hy : (y : K) ∈ (μ.range.map B.val : Subalgebra k K) := by
      have hle : B ≤ μ.range.map B.val := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨μ ((1 : k) ⊗ₜ[k₀] ⟨x, hx⟩), ⟨(1 : k) ⊗ₜ[k₀] ⟨x, hx⟩, rfl⟩, by simp [μ, incB]⟩
      exact hle y.2
    obtain ⟨z, ⟨w, rfl⟩, hz⟩ := hy
    exact ⟨w, Subtype.ext hz⟩
  have hinj : Function.Injective μ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    let b := Module.Basis.ofVectorSpace k₀ B₀
    let ι := Module.Basis.ofVectorSpaceIndex k₀ B₀
    let coeff : ι → (k ⊗[k₀] B₀) →ₗ[k₀] k :=
      fun j => TensorProduct.lift (LinearMap.lsmul k₀ k ∘ₗ b.coord j).flip
    have hcoeff_fin : ∀ x : k ⊗[k₀] B₀, ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
        x = ∑ j ∈ t, coeff j x ⊗ₜ[k₀] b j := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => exact ⟨∅, fun t _ => by simp⟩
      | tmul c y =>
        refine ⟨(b.repr y).support, fun s hs => ?_⟩
        have hsum : y = ∑ j ∈ s, b.repr y j • b j := by
          have h1 : y = ∑ j ∈ (b.repr y).support, b.repr y j • b j := by
            conv_lhs => rw [← b.linearCombination_repr y]
            rw [Finsupp.linearCombination_apply, Finsupp.sum]
          conv_lhs => rw [h1]
          exact Finset.sum_subset hs fun j _ hj => by
            rw [Finsupp.notMem_support_iff.mp hj, zero_smul]
        conv_lhs => rw [hsum]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change c ⊗ₜ[k₀] (b.repr y j • b j) = (b.coord j y • c) ⊗ₜ[k₀] b j
        rw [← TensorProduct.smul_tmul]
        rfl
      | add x y ihx ihy =>
        obtain ⟨sx, hx⟩ := ihx
        obtain ⟨sy, hy⟩ := ihy
        refine ⟨sx ∪ sy, fun s hs => ?_⟩
        conv_lhs => rw [hx s (Finset.subset_union_left.trans hs), hy s (Finset.subset_union_right.trans hs)]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_add, TensorProduct.add_tmul]
    obtain ⟨s, hs⟩ := hcoeff_fin z
    have hz_eq := hs s Finset.Subset.rfl
    let eFin : Fin s.card ≃ s := s.equivFin.symm
    let v : Fin s.card → K₀ := fun i => (b (eFin i).1 : K₀)
    let c : Fin s.card → k := fun i => coeff (eFin i).1 z
    have hv_li : LinearIndependent k₀ v := by
      have hli1 : LinearIndependent k₀ (fun i : Fin s.card => b (eFin i).1) :=
        b.linearIndependent.comp (fun i => (eFin i).1) (Subtype.val_injective.comp eFin.injective)
      exact hli1.map' (B₀.val.toLinearMap) (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hsum0 : ∑ i : Fin s.card, algebraMap k K (c i) * (v i : K) = 0 := by
      have hμz : (μ z : K) = 0 := congrArg Subtype.val hz
      rw [hz_eq, map_sum, AddSubmonoidClass.coe_finsetSum] at hμz
      have hrew : ∑ j ∈ s, (μ (coeff j z ⊗ₜ[k₀] b j) : K) =
          ∑ i : Fin s.card, algebraMap k K (c i) * (v i : K) := by
        rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp eFin]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [μ, incB, c, v, Algebra.TensorProduct.lift_tmul]
      rw [← hrew]
      exact hμz
    have hc0 := hld s.card v c hv_li hsum0
    rw [hz_eq]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hcj : coeff j z = 0 := by
      have := hc0 (eFin.symm ⟨j, hj⟩)
      simpa [c] using this
    rw [hcj, TensorProduct.zero_tmul]
  exact ⟨AlgEquiv.ofBijective μ ⟨hinj, hsurj⟩⟩

end DescentHelpers


/-! ### 4. Countable Subfield Closure, Coefficient Extraction, and Conductor Witnesses -/

section CountableDescent

universe u v

lemma countable_subfield_closure {E : Type u} [Field E] {s : Set E} (hs : s.Countable) :
    (Subfield.closure s : Set E).Countable := by
  let step : Set E → Set E := fun A =>
    A ∪ ({0, 1} : Set E) ∪
    ((fun p : E × E => p.1 + p.2) '' (A ×ˢ A)) ∪
    ((fun p : E × E => p.1 * p.2) '' (A ×ˢ A)) ∪
    (Neg.neg '' A) ∪ (Inv.inv '' A)
  let U : ℕ → Set E := Nat.rec s fun _ A => step A
  have hU_mono : Monotone U := by
    refine monotone_nat_of_le_succ fun n x hx => ?_
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have hU_cnt : ∀ n, (U n).Countable := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih =>
      refine (((((ih.union (Set.to_countable _)).union
        ((ih.prod ih).image _)).union
        ((ih.prod ih).image _)).union
        (ih.image _)).union
        (ih.image _))
  let F : Subfield E :=
    { carrier := ⋃ n, U n
      zero_mem' := Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))⟩
      one_mem' := Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl)))))⟩
      add_mem' := by
        rintro x y hx hy
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inl (Or.inr ?_)))⟩
        exact ⟨(x, y), ⟨hU_mono (le_max_left m n) hm, hU_mono (le_max_right m n) hn⟩, rfl⟩
      mul_mem' := by
        rintro x y hx hy
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inr ?_))⟩
        exact ⟨(x, y), ⟨hU_mono (le_max_left m n) hm, hU_mono (le_max_right m n) hn⟩, rfl⟩
      neg_mem' := by
        rintro x hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inr ⟨x, hn, rfl⟩)⟩
      inv_mem' := by
        rintro x hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨x, hn, rfl⟩⟩ }
  have hle : (Subfield.closure s : Set E) ⊆ (F : Set E) :=
    Subfield.closure_le.mpr fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩
  exact (Set.countable_iUnion hU_cnt).mono hle

lemma extract_k_coeffs {k K : Type u} [Field k] [Field K] [Algebra k K]
    (S : Set K) {z : K} (hz : z ∈ Algebra.adjoin k S) :
    ∃ C : Finset k, z ∈ Subring.closure (algebraMap k K '' (C : Set k) ∪ S) := by
  classical
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact ⟨∅, Subring.subset_closure (Or.inr hx)⟩
  | algebraMap r => exact ⟨{r}, Subring.subset_closure (Or.inl ⟨r, by simp, rfl⟩)⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨Cx, hCx⟩ := ihx
    obtain ⟨Cy, hCy⟩ := ihy
    refine ⟨Cx ∪ Cy, add_mem ?_ ?_⟩
    · exact Subring.closure_mono (Set.union_subset_union_left S (Set.image_mono (by simp))) hCx
    · exact Subring.closure_mono (Set.union_subset_union_left S (Set.image_mono (by simp))) hCy
  | mul x y _ _ ihx ihy =>
    obtain ⟨Cx, hCx⟩ := ihx
    obtain ⟨Cy, hCy⟩ := ihy
    refine ⟨Cx ∪ Cy, mul_mem ?_ ?_⟩
    · exact Subring.closure_mono (Set.union_subset_union_left S (Set.image_mono (by simp))) hCx
    · exact Subring.closure_mono (Set.union_subset_union_left S (Set.image_mono (by simp))) hCy

lemma preservesLocalizations_conductor {k K : Type u} [Field k] [Field K] [Algebra k K]
    {A B : Subalgebra k K} (h : PreservesLocalizations A B) {y : K} (hy : y ∈ B) :
    ∃ (l : List (K × K)),
      (∀ p ∈ l, p.1 ∈ A ∧ p.1 * y ∈ A ∧ p.2 ∈ B) ∧
      (l.map fun p => p.2 * p.1).sum = 1 := by
  let S : Set B := { d : B | (d : K) ∈ A ∧ (d : K) * y ∈ A }
  let J : Ideal B := Ideal.span S
  have hJ : J = ⊤ := by
    by_contra hne
    obtain ⟨M, _, hJM⟩ := Ideal.exists_le_maximal J hne
    let R := primeLocalization B M
    have hlocB : LocalizationOf B R := localizationOf_primeLocalization M
    have hlocA : LocalizationOf A R := h.localization R hlocB
    obtain ⟨d, hdA, hdu, hdy⟩ := hlocA.exists_denominator y (hlocB.le hy)
    have hdM : (⟨d, h.le hdA⟩ : B) ∈ M := hJM (Ideal.subset_span ⟨hdA, hdy⟩)
    exact (unitIn_primeLocalization M ⟨d, h.le hdA⟩).mp hdu hdM
  have h1 : (1 : B) ∈ J := by rw [hJ]; trivial
  have hgen : ∀ x ∈ J, ∃ (l : List (K × K)),
      (∀ p ∈ l, p.1 ∈ A ∧ p.1 * y ∈ A ∧ p.2 ∈ B) ∧
      (l.map fun p => p.2 * p.1).sum = (x : K) := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro d hd
      exact ⟨[((d : K), 1)], by simp [hd.1, hd.2, one_mem], by simp⟩
    · exact ⟨[], by simp, by simp⟩
    · rintro u v _ _ ⟨lu, hlu, hsu⟩ ⟨lv, hlv, hsv⟩
      refine ⟨lu ++ lv, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hlu p hp
        · exact hlv p hp
      · simp [hsu, hsv]
    · rintro b u _ ⟨lu, hlu, hsu⟩
      refine ⟨lu.map fun p => (p.1, (b : K) * p.2), ?_, ?_⟩
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact ⟨(hlu q hq).1, (hlu q hq).2.1, mul_mem b.2 (hlu q hq).2.2⟩
      · have : (List.map (fun p : K × K => p.2 * p.1) (List.map (fun p => (p.1, (b : K) * p.2)) lu)).sum =
            (b : K) * (List.map (fun p : K × K => p.2 * p.1) lu).sum := by
          clear hlu hsu
          induction lu with
          | nil => simp
          | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih, mul_add, mul_assoc]
        rw [this, hsu]
        rfl
  exact hgen 1 h1

lemma mem_ringSpan_iff_list {k K : Type u} [Field k] [Field K] [Algebra k K]
    (A : Subalgebra k K) (T : Set K) {x : K} :
    x ∈ ringSpan A T ↔
      ∃ l : List (K × K), (∀ p ∈ l, p.1 ∈ A ∧ p.2 ∈ T) ∧ (l.map fun p => p.1 * p.2).sum = x := by
  constructor
  · intro hx
    rw [ringSpan, extendSpan] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      induction hb using Submodule.span_induction with
      | mem t ht =>
        exact ⟨[(a, t)], by simp [ht]; exact ha, by simp⟩
      | zero => exact ⟨[], by simp, by simp⟩
      | add u v _ _ ihu ihv =>
        obtain ⟨lu, hlu, hsu⟩ := ihu
        obtain ⟨lv, hlv, hsv⟩ := ihv
        refine ⟨lu ++ lv, ?_, by simp [hsu, hsv, mul_add]⟩
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hlu p hp
        · exact hlv p hp
      | smul c u _ ihu =>
        obtain ⟨lu, hlu, hsu⟩ := ihu
        refine ⟨lu.map fun p => (algebraMap k K c * p.1, p.2), ?_, ?_⟩
        · intro p hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact ⟨mul_mem (A.algebraMap_mem c) (hlu q hq).1, (hlu q hq).2⟩
        · have : (List.map (fun p : K × K => p.1 * p.2)
              (List.map (fun p => (algebraMap k K c * p.1, p.2)) lu)).sum =
              algebraMap k K c * (List.map (fun p : K × K => p.1 * p.2) lu).sum := by
            clear hlu hsu
            induction lu with
            | nil => simp
            | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih, mul_add, mul_assoc]
          rw [this, hsu, Algebra.smul_def, mul_left_comm]
    · rintro u v ⟨lu, hlu, hsu⟩ ⟨lv, hlv, hsv⟩
      refine ⟨lu ++ lv, ?_, by simp [hsu, hsv]⟩
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hlu p hp
      · exact hlv p hp
  · rintro ⟨l, hl, rfl⟩
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hhd := hl hd (List.mem_cons_self ..)
      exact add_mem (mul_mem_extendSpan hhd.1 (Submodule.subset_span hhd.2))
        (ih fun p hp => hl p (List.mem_cons_of_mem _ hp))

/-! ### 5. Transporting Atlas Data Along Field Equivalences -/

lemma resolving_center_transport {k₁ K₁ ι₁ : Type u} {k₂ K₂ ι₂ : Type v}
    [Field k₁] [Field K₁] [Algebra k₁ K₁]
    [Field k₂] [Field K₂] [Algebra k₂ K₂]
    (ek : k₁ ≃+* k₂) (eK : K₁ ≃+* K₂) (eι : ι₁ ≃ ι₂)
    (hcomm : ∀ c : k₁, eK (algebraMap k₁ K₁ c) = algebraMap k₂ K₂ (ek c)) :
    let mapSubalg : Subalgebra k₁ K₁ ≃o Subalgebra k₂ K₂ :=
      { toFun := fun A =>
          { carrier := eK '' (A : Set K₁)
            mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, mul_mem ha hb, map_mul eK a b⟩
            one_mem' := ⟨1, one_mem A, map_one eK⟩
            add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, add_mem ha hb, map_add eK a b⟩
            zero_mem' := ⟨0, zero_mem A, map_zero eK⟩
            algebraMap_mem' := fun c => ⟨algebraMap k₁ K₁ (ek.symm c), A.algebraMap_mem _,
              by rw [hcomm, ek.apply_symm_apply]⟩ }
        invFun := fun B =>
          { carrier := eK.symm '' (B : Set K₂)
            mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, mul_mem ha hb, map_mul eK.symm a b⟩
            one_mem' := ⟨1, one_mem B, map_one eK.symm⟩
            add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, add_mem ha hb, map_add eK.symm a b⟩
            zero_mem' := ⟨0, zero_mem B, map_zero eK.symm⟩
            algebraMap_mem' := fun c => ⟨algebraMap k₂ K₂ (ek c), B.algebraMap_mem _,
              by rw [← hcomm, eK.symm_apply_apply]⟩ }
        left_inv := fun A => by
          ext x
          change x ∈ eK.symm '' (eK '' (A : Set K₁)) ↔ x ∈ A
          simp
        right_inv := fun B => by
          ext x
          change x ∈ eK '' (eK.symm '' (B : Set K₂)) ↔ x ∈ B
          simp
        map_rel_iff' := fun {A B} => by
          constructor
          · intro h x hx
            obtain ⟨y, hy, hyx⟩ := h ⟨x, hx, rfl⟩
            exact eK.injective hyx ▸ hy
          · rintro h _ ⟨x, hx, rfl⟩; exact ⟨x, h hx, rfl⟩ }
    let mapSubmod : Submodule k₁ K₁ ≃o Submodule k₂ K₂ :=
      { toFun := fun M =>
          { carrier := eK '' (M : Set K₁)
            add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, add_mem ha hb, map_add eK a b⟩
            zero_mem' := ⟨0, zero_mem M, map_zero eK⟩
            smul_mem' := by
              rintro c _ ⟨x, hx, rfl⟩
              refine ⟨ek.symm c • x, M.smul_mem _ hx, ?_⟩
              rw [Algebra.smul_def, Algebra.smul_def, map_mul, hcomm, ek.apply_symm_apply] }
        invFun := fun N =>
          { carrier := eK.symm '' (N : Set K₂)
            add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, add_mem ha hb, map_add eK.symm a b⟩
            zero_mem' := ⟨0, zero_mem N, map_zero eK.symm⟩
            smul_mem' := by
              rintro c _ ⟨x, hx, rfl⟩
              refine ⟨ek c • x, N.smul_mem _ hx, ?_⟩
              rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← hcomm, eK.symm_apply_apply] }
        left_inv := fun M => by
          ext x
          change x ∈ eK.symm '' (eK '' (M : Set K₁)) ↔ x ∈ M
          simp
        right_inv := fun N => by
          ext x
          change x ∈ eK '' (eK.symm '' (N : Set K₂)) ↔ x ∈ N
          simp
        map_rel_iff' := fun {M N} => by
          constructor
          · intro h x hx
            obtain ⟨y, hy, hyx⟩ := h ⟨x, hx, rfl⟩
            exact eK.injective hyx ▸ hy
          · rintro h _ ⟨x, hx, rfl⟩; exact ⟨x, h hx, rfl⟩ }
    ∀ (A : ι₁ → Subalgebra k₁ K₁) (a : ι₁ → Submodule k₁ K₁),
      (IsBirational A → IsBirational (fun j => mapSubalg (A (eι.symm j)))) ∧
      (IsMarking A a → IsMarking (fun j => mapSubalg (A (eι.symm j))) (fun j => mapSubmod (a (eι.symm j)))) ∧
      ((∀ i, Graded.SmoothOff (A i) (a i)) →
        ∀ j, Graded.SmoothOff (mapSubalg (A (eι.symm j))) (mapSubmod (a (eι.symm j)))) ∧
      (∀ (I₂ : ι₂ → Submodule k₂ K₂),
        IsMarking (fun j => mapSubalg (A (eι.symm j))) I₂ →
        (∀ j, Graded.Resolves (mapSubalg (A (eι.symm j))) (mapSubmod (a (eι.symm j))) (I₂ j)) →
        IsMarking A (fun i => mapSubmod.symm (I₂ (eι i))) ∧
        (∀ i (R : Subalgebra k₁ K₁) [IsLocalRing R], A i ≤ R →
          (UnitSpan R (a i) ↔ UnitSpan R (mapSubmod.symm (I₂ (eι i))))) ∧
        (∀ i (R : Subalgebra k₁ K₁) [IsLocalRing R],
          Blowup.IsPoint (A i) (mapSubmod.symm (I₂ (eι i))) R →
          Algebra.FormallySmooth k₁ R)) := by
  classical
  intro mapSubalg mapSubmod A a
  have hUnit : ∀ (R : Subalgebra k₁ K₁) (x : K₁), UnitIn (mapSubalg R) (eK x) ↔ UnitIn R x := by
    intro R x
    constructor
    · rintro ⟨⟨a, ha, hax⟩, ⟨b, hb, hbx⟩, hx0⟩
      refine ⟨eK.injective hax ▸ ha, ?_, fun h => hx0 (by rw [h, map_zero])⟩
      rw [← map_inv₀ eK] at hbx
      exact eK.injective hbx ▸ hb
    · rintro ⟨hx, hxi, hx0⟩
      exact ⟨⟨x, hx, rfl⟩, ⟨x⁻¹, hxi, map_inv₀ eK x⟩, fun h => hx0 (eK.injective (h.trans (map_zero eK).symm))⟩
  have hLoc : ∀ (R S : Subalgebra k₁ K₁),
      LocalizationOf (mapSubalg R) (mapSubalg S) ↔ LocalizationOf R S := by
    intro R S
    constructor
    · rintro ⟨hle, hden⟩
      refine ⟨mapSubalg.map_rel_iff.mp hle, fun x hx => ?_⟩
      obtain ⟨d₂, ⟨d, hd, rfl⟩, hdu, ⟨c, hc, hcx⟩⟩ := hden (eK x) ⟨x, hx, rfl⟩
      refine ⟨d, hd, (hUnit S d).mp hdu, ?_⟩
      rw [← map_mul eK] at hcx
      exact eK.injective hcx ▸ hc
    · rintro ⟨hle, hden⟩
      refine ⟨mapSubalg.map_rel_iff.mpr hle, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨d, hd, hdu, hdx⟩ := hden x hx
      exact ⟨eK d, ⟨d, hd, rfl⟩, (hUnit S d).mpr hdu, ⟨d * x, hdx, map_mul eK d x⟩⟩
  have hDom : ∀ (R S : Subalgebra k₁ K₁),
      DominatedBy (mapSubalg R) (mapSubalg S) ↔ DominatedBy R S := by
    intro R S
    constructor
    · rintro ⟨hle, href⟩
      refine ⟨mapSubalg.map_rel_iff.mp hle, fun x hx hu => ?_⟩
      exact (hUnit R x).mp (href (eK x) ⟨x, hx, rfl⟩ ((hUnit S x).mpr hu))
    · rintro ⟨hle, href⟩
      refine ⟨mapSubalg.map_rel_iff.mpr hle, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ hu
      exact (hUnit R x).mpr (href x hx ((hUnit S x).mp hu))
  have hExt : ∀ (R : Subalgebra k₁ K₁) (M : Submodule k₁ K₁),
      extendSpan (mapSubalg R) (mapSubmod M) = mapSubmod (extendSpan R M) := by
    intro R M
    ext y
    constructor
    · intro hy
      induction hy using extendSpan_induction with
      | mul _ hr _ hm =>
        obtain ⟨r, hr, rfl⟩ := hr
        obtain ⟨m, hm, rfl⟩ := hm
        exact ⟨r * m, mul_mem_extendSpan hr hm, map_mul eK r m⟩
      | add _ _ _ _ ihu ihv =>
        obtain ⟨u, hu, rfl⟩ := ihu
        obtain ⟨v, hv, rfl⟩ := ihv
        exact ⟨u + v, add_mem hu hv, map_add eK u v⟩
    · rintro ⟨x, hx, rfl⟩
      induction hx using extendSpan_induction with
      | mul r hr m hm =>
        rw [map_mul]
        exact mul_mem_extendSpan ⟨r, hr, rfl⟩ ⟨m, hm, rfl⟩
      | add u v _ _ ihu ihv =>
        rw [map_add]
        exact add_mem ihu ihv
  have hUS : ∀ (R : Subalgebra k₁ K₁) (M : Submodule k₁ K₁),
      UnitSpan (mapSubalg R) (mapSubmod M) ↔ UnitSpan R M := by
    intro R M
    simp only [UnitSpan, hExt]
    constructor
    · intro h
      have : mapSubmod (extendSpan R M) = mapSubmod R.toSubmodule := by
        rw [h]; ext y; rfl
      exact mapSubmod.injective this
    · intro h
      rw [h]; ext y; rfl
  have hPrinc : ∀ (R : Subalgebra k₁ K₁) (M : Submodule k₁ K₁),
      Principal (mapSubalg R) (mapSubmod M) ↔ Principal R M := by
    intro R M
    constructor
    · rintro ⟨g₂, hg⟩
      refine ⟨eK.symm g₂, ?_⟩
      apply mapSubmod.injective
      rw [← hExt, hg]
      ext y
      constructor
      · intro hy
        rw [mem_principalSpan] at hy
        obtain ⟨r₂, ⟨r, hr, rfl⟩, rfl⟩ := hy
        exact ⟨r * eK.symm g₂, mem_principalSpan.mpr ⟨r, hr, rfl⟩, by simp⟩
      · rintro ⟨x, hx, rfl⟩
        change x ∈ principalSpan R (eK.symm g₂) at hx
        rw [mem_principalSpan] at hx
        obtain ⟨r, hr, rfl⟩ := hx
        rw [map_mul, eK.apply_symm_apply]
        exact mem_principalSpan.mpr ⟨eK r, ⟨r, hr, rfl⟩, rfl⟩
    · rintro ⟨g, hg⟩
      refine ⟨eK g, ?_⟩
      rw [hExt, hg]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        change x ∈ principalSpan R g at hx
        rw [mem_principalSpan] at hx
        obtain ⟨r, hr, rfl⟩ := hx
        rw [map_mul]
        exact mem_principalSpan.mpr ⟨eK r, ⟨r, hr, rfl⟩, rfl⟩
      · intro hy
        rw [mem_principalSpan] at hy
        obtain ⟨r₂, ⟨r, hr, rfl⟩, rfl⟩ := hy
        exact ⟨r * g, mem_principalSpan.mpr ⟨r, hr, rfl⟩, map_mul eK r g⟩
  let hSubRingEq : ∀ (R : Subalgebra k₁ K₁), R ≃+* mapSubalg R := fun R =>
    { toFun := fun x => ⟨eK x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨eK.symm y.1, by obtain ⟨a, ha, hae⟩ := y.2; rw [← hae, eK.symm_apply_apply]; exact ha⟩
      left_inv := fun x => Subtype.ext (eK.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eK.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul eK x.1 y.1)
      map_add' := fun x y => Subtype.ext (map_add eK x.1 y.1) }
  have hSmooth : ∀ (R : Subalgebra k₁ K₁),
      Algebra.FormallySmooth k₁ R ↔ Algebra.FormallySmooth k₂ (mapSubalg R) := by
    intro R
    have hcomp : ∀ (c : k₁), (hSubRingEq R) (algebraMap k₁ R c) = algebraMap k₂ (mapSubalg R) (ek c) :=
      fun c => Subtype.ext (hcomm c)
    constructor
    · intro h
      rw [Algebra.FormallySmooth.iff_comp_surjective]
      intro B _ _ I hI g
      let : Algebra k₁ B := (algebraMap k₂ B |>.comp ek.toRingHom).toAlgebra
      let g₁ : R →ₐ[k₁] B ⧸ I :=
        { toFun := fun r => g (hSubRingEq R r)
          map_one' := by simp
          map_mul' := fun x y => by simp
          map_zero' := by simp
          map_add' := fun x y => by simp
          commutes' := fun c => by rw [hcomp c, AlgHom.commutes]; rfl }
      obtain ⟨f₁, hf₁⟩ := Algebra.FormallySmooth.comp_surjective k₁ R I hI g₁
      refine ⟨
        { toFun := fun r => f₁ ((hSubRingEq R).symm r)
          map_one' := by simp
          map_mul' := fun x y => by simp
          map_zero' := by simp
          map_add' := fun x y => by simp
          commutes' := fun c => by
            have hc : (hSubRingEq R).symm (algebraMap k₂ (mapSubalg R) c) = algebraMap k₁ R (ek.symm c) := by
              apply (hSubRingEq R).injective
              rw [(hSubRingEq R).apply_symm_apply, hcomp, ek.apply_symm_apply]
            rw [hc, AlgHom.commutes]
            change algebraMap k₂ B (ek (ek.symm c)) = algebraMap k₂ B c
            rw [ek.apply_symm_apply] },
        ?_⟩
      ext r
      have := AlgHom.congr_fun hf₁ ((hSubRingEq R).symm r)
      simpa [g₁] using this
    · intro h
      rw [Algebra.FormallySmooth.iff_comp_surjective]
      intro B _ _ I hI g
      let : Algebra k₂ B := (algebraMap k₁ B |>.comp ek.symm.toRingHom).toAlgebra
      let g₂ : mapSubalg R →ₐ[k₂] B ⧸ I :=
        { toFun := fun r => g ((hSubRingEq R).symm r)
          map_one' := by simp
          map_mul' := fun x y => by simp
          map_zero' := by simp
          map_add' := fun x y => by simp
          commutes' := fun c => by
            have hc : (hSubRingEq R).symm (algebraMap k₂ (mapSubalg R) c) = algebraMap k₁ R (ek.symm c) := by
              apply (hSubRingEq R).injective
              rw [(hSubRingEq R).apply_symm_apply, hcomp, ek.apply_symm_apply]
            rw [hc, AlgHom.commutes]; rfl }
      obtain ⟨f₂, hf₂⟩ := Algebra.FormallySmooth.comp_surjective k₂ (mapSubalg R) I hI g₂
      refine ⟨
        { toFun := fun r => f₂ (hSubRingEq R r)
          map_one' := by simp
          map_mul' := fun x y => by simp
          map_zero' := by simp
          map_add' := fun x y => by simp
          commutes' := fun c => by
            rw [hcomp c, AlgHom.commutes]
            change algebraMap k₁ B (ek.symm (ek c)) = algebraMap k₁ B c
            rw [ek.symm_apply_apply] },
        ?_⟩
      ext r
      have := AlgHom.congr_fun hf₂ (hSubRingEq R r)
      simpa [g₂] using this
  have hBlowPt : ∀ (R : Subalgebra k₁ K₁) (M : Submodule k₁ K₁) (S : Subalgebra k₁ K₁) [IsLocalRing S],
      Blowup.IsPoint (mapSubalg R) (mapSubmod M) (mapSubalg S) ↔ Blowup.IsPoint R M S := by
    intro R M S _
    constructor
    · rintro ⟨hle, hne, hp, hmin⟩
      refine ⟨mapSubalg.map_rel_iff.mp hle, fun h => hne (by rw [h]; ext x; simp),
        (hPrinc S M).mp hp, fun T _ hRT hTp hTS => ?_⟩
      have : IsLocalRing (mapSubalg T) := IsLocalRing.of_surjective' (hSubRingEq T).toRingHom (hSubRingEq T).surjective
      exact mapSubalg.map_rel_iff.mp (hmin (mapSubalg T) (mapSubalg.map_rel_iff.mpr hRT) ((hPrinc T M).mpr hTp) ((hDom T S).mpr hTS))
    · rintro ⟨hle, hne, hp, hmin⟩
      refine ⟨mapSubalg.map_rel_iff.mpr hle, fun h => hne (mapSubmod.injective (h.trans (by ext x; simp))),
        (hPrinc S M).mpr hp, fun T₂ hlocT₂ hRT hTp hTS => ?_⟩
      obtain ⟨T, rfl⟩ := mapSubalg.surjective T₂
      have : IsLocalRing T := IsLocalRing.of_surjective' (hSubRingEq T).symm.toRingHom (hSubRingEq T).symm.surjective
      exact mapSubalg.map_rel_iff.mpr (hmin T (mapSubalg.map_rel_iff.mp hRT) ((hPrinc T M).mp hTp) ((hDom T S).mp hTS))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hA
    refine ⟨fun j => ?_, fun j => ?_, fun j₁ j₂ => ?_⟩
    · obtain ⟨s, hs⟩ := (Subalgebra.fg_iff_finiteType (A (eι.symm j))).mpr (hA.finiteType (eι.symm j))
      rw [← Subalgebra.fg_iff_finiteType]
      refine ⟨s.image eK, ?_⟩
      apply le_antisymm
      · rw [Algebra.adjoin_le_iff]
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨x, hs ▸ Algebra.subset_adjoin hx, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        rw [← hs] at hx
        induction hx using Algebra.adjoin_induction with
        | mem u hu => exact Algebra.subset_adjoin (Finset.mem_image_of_mem eK hu)
        | algebraMap r => rw [hcomm r]; exact Subalgebra.algebraMap_mem _ _
        | add _ _ _ _ ih1 ih2 => rw [map_add]; exact add_mem ih1 ih2
        | mul _ _ _ _ ih1 ih2 => rw [map_mul]; exact mul_mem ih1 ih2
    · have := hA.fractionRing (eι.symm j)
      refine ⟨⟨?_, ?_, ?_⟩⟩
      · intro y
        have hy0 : (y.1 : K₂) ≠ 0 := fun h =>
          nonZeroDivisors.ne_zero y.2 (Subtype.ext h)
        exact isUnit_iff_ne_zero.mpr hy0
      · intro z
        obtain ⟨⟨a, d⟩, hdz⟩ := IsLocalization.surj (nonZeroDivisors (A (eι.symm j))) (eK.symm z)
        have hd0 : (d.1 : K₁) ≠ 0 := fun h => nonZeroDivisors.ne_zero d.2 (Subtype.ext h)
        have hed0 : (⟨eK d.1, ⟨d.1, d.1.2, rfl⟩⟩ : mapSubalg (A (eι.symm j))) ≠ 0 := fun h =>
          hd0 (eK.injective ((congrArg Subtype.val h).trans (map_zero eK).symm))
        refine ⟨(⟨eK a.1, ⟨a.1, a.2, rfl⟩⟩, ⟨⟨eK d.1, ⟨d.1, d.1.2, rfl⟩⟩, mem_nonZeroDivisors_of_ne_zero hed0⟩), ?_⟩
        have := congrArg eK hdz
        simpa [map_mul] using this
      · intro x y hxy
        exact ⟨1, by rw [Subtype.ext hxy]⟩
    · refine ⟨le_sup_left, fun R₂ hlocR₂ hloc => ?_⟩
      obtain ⟨R, rfl⟩ := mapSubalg.surjective R₂
      have : IsLocalRing R := IsLocalRing.of_surjective' (hSubRingEq R).symm.toRingHom (hSubRingEq R).symm.surjective
      have hsup : mapSubalg (A (eι.symm j₁) ⊔ A (eι.symm j₂)) =
          mapSubalg (A (eι.symm j₁)) ⊔ mapSubalg (A (eι.symm j₂)) := mapSubalg.map_sup _ _
      rw [← hsup, hLoc] at hloc
      exact (hLoc (A (eι.symm j₁)) R).mpr ((hA.overlap (eι.symm j₁) (eι.symm j₂)).localization R hloc)
  · intro ha
    refine ⟨⟨fun j₁ j₂ => ?_⟩, fun j => ?_, fun j => ?_, fun j => ?_⟩
    · rw [← mapSubalg.map_sup, hExt, hExt, ha.agree (eι.symm j₁) (eι.symm j₂)]
    · intro h; exact ha.ne_zero (eι.symm j) (mapSubmod.injective (h.trans (by ext x; simp)))
    · rw [Stable, hExt, ha.stable (eι.symm j)]
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, ha.le (eι.symm j) hx, rfl⟩
  · intro hs j R₂ hlocR₂ hloc hu
    obtain ⟨R, rfl⟩ := mapSubalg.surjective R₂
    have : IsLocalRing R := IsLocalRing.of_surjective' (hSubRingEq R).symm.toRingHom (hSubRingEq R).symm.surjective
    exact (hSmooth R).mp (hs (eι.symm j) R ((hLoc _ _).mp hloc) ((hUS _ _).mp hu))
  · intro I₂ hI₂ hres₂
    let I : ι₁ → Submodule k₁ K₁ := fun i => mapSubmod.symm (I₂ (eι i))
    have hI_eq : ∀ i, mapSubmod (I i) = I₂ (eι i) := fun i => mapSubmod.apply_symm_apply (I₂ (eι i))
    refine ⟨⟨⟨fun i₁ i₂ => ?_⟩, fun i => ?_, fun i => ?_, fun i => ?_⟩, fun i R _ hle => ?_, fun i R _ hpt => ?_⟩
    · apply mapSubmod.injective
      rw [← hExt, ← hExt, mapSubalg.map_sup, hI_eq, hI_eq]
      have hag := hI₂.agree (eι i₁) (eι i₂)
      simpa using hag
    · intro h
      have h0 : mapSubmod (I i) = 0 := by
        rw [show I i = 0 from h]
        ext x; simp
      exact hI₂.ne_zero (eι i) ((hI_eq i).symm.trans h0)
    · apply mapSubmod.injective
      rw [← hExt, hI_eq]
      have hst := (hI₂.stable (eι i)).eq
      simpa using hst
    · intro x hx
      have hx2 : eK x ∈ I₂ (eι i) := by
        rw [← hI_eq i]
        exact ⟨x, hx, rfl⟩
      have hmem : eK x ∈ (mapSubalg (A i)).toSubmodule := by
        have := hI₂.le (eι i) hx2
        simpa using this
      obtain ⟨y, hy, hyx⟩ := hmem
      exact eK.injective hyx ▸ hy
    · have : IsLocalRing (mapSubalg R) := IsLocalRing.of_surjective' (hSubRingEq R).toRingHom (hSubRingEq R).surjective
      rw [← hUS R (a i), ← hUS R (I i), hI_eq i]
      have hsup := (hres₂ (eι i)).support (mapSubalg R) (by simpa using mapSubalg.map_rel_iff.mpr hle)
      simpa using hsup
    · have : IsLocalRing (mapSubalg R) := IsLocalRing.of_surjective' (hSubRingEq R).toRingHom (hSubRingEq R).surjective
      have hpt₂ : Blowup.IsPoint (mapSubalg (A (eι.symm (eι i)))) (I₂ (eι i)) (mapSubalg R) := by
        rw [eι.symm_apply_apply, ← hI_eq i]; exact (hBlowPt (A i) (I i) R).mpr hpt
      exact (hSmooth R).mpr ((hres₂ (eι i)).smooth_monomial (mapSubalg R) hpt₂).1

end CountableDescent

/-! ### 6. Full Countable Perfect Subfield Descent + Lift to Resolution -/

section FullDescent

universe u

private lemma exists_unitIn_of_sum_eq_one {k K : Type u} [Field k] [Field K] [Algebra k K]
    {R : Subalgebra k K} [IsLocalRing R] (l : List K) (hmem : ∀ x ∈ l, x ∈ R)
    (hsum : l.sum = 1) : ∃ x ∈ l, UnitIn R x := by
  by_contra hno
  push Not at hno
  have hsum_mem : ∀ (l' : List K), (∀ x ∈ l', x ∈ R) → (∀ x ∈ l', ¬ UnitIn R x) →
      ∃ h : l'.sum ∈ R, (⟨l'.sum, h⟩ : R) ∈ IsLocalRing.maximalIdeal R := by
    intro l'
    induction l' with
    | nil =>
      intro _ _
      exact ⟨zero_mem R, zero_mem _⟩
    | cons a t ih =>
      intro hm hn
      have haR : a ∈ R := hm a (List.mem_cons_self ..)
      have haM : (⟨a, haR⟩ : R) ∈ IsLocalRing.maximalIdeal R := fun hu =>
        hn a (List.mem_cons_self ..) (UnitIn.coe_iff.mpr hu)
      obtain ⟨htR, htM⟩ := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
        (fun x hx => hn x (List.mem_cons_of_mem _ hx))
      refine ⟨add_mem haR htR, ?_⟩
      change (⟨a, haR⟩ : R) + ⟨t.sum, htR⟩ ∈ IsLocalRing.maximalIdeal R
      exact add_mem haM htM
  obtain ⟨hlR, hlM⟩ := hsum_mem l hmem hno
  have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    convert hlM using 1
    exact Subtype.ext hsum.symm
  exact h1 isUnit_one

lemma lift_resolving_center {k K : Type u} [Field k] [Field K] [Algebra k K]
    (k₀ : Subfield k) (K₀ : Subfield K)
    [Algebra k₀ K₀] [IsScalarTower k₀ K₀ K]
    (hcalg : ∀ c : k₀, ((algebraMap k₀ K₀ c : K₀) : K) = algebraMap k K (c : k))
    (hld : ∀ (r : ℕ) (v : Fin r → K₀) (c : Fin r → k),
      LinearIndependent k₀ v →
      ∑ j, algebraMap k K (c j) * (v j : K) = 0 → ∀ j, c j = 0)
    {ι : Type u}
    (A : ι → Subalgebra k K) (b : ι → Submodule k K)
    (A₀ : ι → Subalgebra k₀ K₀) (b₀ : ι → Submodule k₀ K₀)
    (hA_eq : ∀ i, A i = Algebra.adjoin k (Subtype.val '' (A₀ i : Set K₀)))
    (hb_eq : ∀ i, b i = ringSpan (A i) (Subtype.val '' (b₀ i : Set K₀)))
    (hb₀_le : ∀ i, b₀ i ≤ (A₀ i).toSubmodule)
    (m₀ : ι → Submodule k₀ K₀)
    (hm₀ : IsMarking A₀ m₀)
    (hsupp₀ : ∀ i (R₀ : Subalgebra k₀ K₀) [IsLocalRing R₀], A₀ i ≤ R₀ →
      (UnitSpan R₀ (b₀ i) ↔ UnitSpan R₀ (m₀ i)))
    (hsm₀ : ∀ i (R₀ : Subalgebra k₀ K₀) [IsLocalRing R₀], Blowup.IsPoint (A₀ i) (m₀ i) R₀ →
      Algebra.FormallySmooth k₀ R₀) :
    let m : ι → Submodule k K := fun i => ringSpan (A i) (Subtype.val '' (m₀ i : Set K₀))
    IsMarking A m ∧
    (∀ i (R : Subalgebra k K) [IsLocalRing R], A i ≤ R → (UnitSpan R (b i) ↔ UnitSpan R (m i))) ∧
    (∀ i (R : Subalgebra k K) [IsLocalRing R], Blowup.IsPoint (A i) (m i) R → Algebra.FormallySmooth k R) := by
  intro m
  have hA₀_mem : ∀ i {x : K₀}, x ∈ A₀ i → (x : K) ∈ A i := fun i _ hx => by
    rw [hA_eq i]; exact Algebra.subset_adjoin ⟨_, hx, rfl⟩
  have hSup_mem : ∀ i j {x : K₀}, x ∈ A₀ i ⊔ A₀ j → (x : K) ∈ A i ⊔ A j := by
    intro i j x hx
    let P : Subalgebra k₀ K₀ :=
      { carrier := {y : K₀ | (y : K) ∈ A i ⊔ A j}
        mul_mem' := fun ha hb => (A i ⊔ A j).mul_mem ha hb
        one_mem' := (A i ⊔ A j).one_mem
        add_mem' := fun ha hb => (A i ⊔ A j).add_mem ha hb
        zero_mem' := (A i ⊔ A j).zero_mem
        algebraMap_mem' := fun c => by
          show ((algebraMap k₀ K₀ c : K₀) : K) ∈ A i ⊔ A j
          rw [hcalg c]; exact (A i ⊔ A j).algebraMap_mem (c : k) }
    have hle : A₀ i ⊔ A₀ j ≤ P := sup_le (fun y hy => (le_sup_left : A i ≤ _) (hA₀_mem i hy))
      (fun y hy => (le_sup_right : A j ≤ _) (hA₀_mem j hy))
    exact hle hx
  have hExt_eq : ∀ (R : Subalgebra k K) (i : ι) (N₀ : Submodule k₀ K₀),
      A i ≤ R → extendSpan R (ringSpan (A i) (Subtype.val '' (N₀ : Set K₀))) =
        ringSpan R (Subtype.val '' (N₀ : Set K₀)) := fun R i N₀ hAR =>
    extendSpan_ringSpan hAR _
  let hPull : Subalgebra k K → Subalgebra k₀ K₀ := fun R =>
    { carrier := {x : K₀ | (x : K) ∈ R}
      mul_mem' := fun ha hb => R.mul_mem ha hb
      one_mem' := R.one_mem
      add_mem' := fun ha hb => R.add_mem ha hb
      zero_mem' := R.zero_mem
      algebraMap_mem' := fun c => by
        show ((algebraMap k₀ K₀ c : K₀) : K) ∈ R
        rw [hcalg c]; exact R.algebraMap_mem (c : k) }
  have hPull_unit : ∀ (R : Subalgebra k K) (x : K₀), UnitIn (hPull R) x ↔ UnitIn R (x : K) := by
    intro R x
    constructor
    · rintro ⟨hx, hxi, hx0⟩
      exact ⟨hx, hxi, fun h => hx0 (Subtype.ext h)⟩
    · rintro ⟨hx, hxi, hx0⟩
      exact ⟨hx, hxi, fun h => hx0 (congrArg Subtype.val h)⟩
  have hPull_local : ∀ (R : Subalgebra k K) [IsLocalRing R], IsLocalRing (hPull R) := by
    intro R _
    let f : hPull R →ₐ[k₀] R :=
      { toFun := fun x => ⟨(x.1 : K), x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun c => Subtype.ext (hcalg c) }
    have hf : IsLocalHom f := by
      constructor
      intro x hx
      exact UnitIn.coe_iff.mp ((hPull_unit R x.1).mpr (UnitIn.coe_iff.mpr hx))
    exact local_of_algHom f hf
  refine ⟨?_, ?_, ?_⟩
  · -- IsMarking A m
    refine ⟨⟨fun i j => ?_⟩, fun i => ?_, fun i => stable_ringSpan _ _, fun i => ?_⟩
    · rw [hExt_eq (A i ⊔ A j) i (m₀ i) le_sup_left, hExt_eq (A i ⊔ A j) j (m₀ j) le_sup_right]
      have hdir : ∀ i₁ i₂, ringSpan (A i₁ ⊔ A i₂) (Subtype.val '' (m₀ i₁ : Set K₀)) ≤
          ringSpan (A i₁ ⊔ A i₂) (Subtype.val '' (m₀ i₂ : Set K₀)) := by
        intro i₁ i₂
        rw [ringSpan, (stable_ringSpan _ _).extendSpan_le, Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have hx' : x ∈ extendSpan (A₀ i₁ ⊔ A₀ i₂) (m₀ i₂) := by
          rw [← hm₀.agree i₁ i₂]; exact mem_extendSpan _ hx
        clear hx
        induction hx' using extendSpan_induction with
        | mul r hr y hy =>
          exact mul_mem_extendSpan (hSup_mem i₁ i₂ hr) (Submodule.subset_span ⟨y, hy, rfl⟩)
        | add _ _ _ _ ihu ihv =>
          exact add_mem ihu ihv
      exact le_antisymm (hdir i j) (by rw [sup_comm]; exact hdir j i)
    · intro h0
      apply hm₀.ne_zero i
      ext x
      change x ∈ m₀ i ↔ x = 0
      constructor
      · intro hx
        have : (x : K) ∈ m i := mem_extendSpan _ (Submodule.subset_span ⟨x, hx, rfl⟩)
        rw [h0] at this
        exact Subtype.ext this
      · rintro rfl; exact zero_mem _
    · change ringSpan (A i) (Subtype.val '' (m₀ i : Set K₀)) ≤ (A i).toSubmodule
      rw [ringSpan, (stable_self _).extendSpan_le, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact hA₀_mem i (hm₀.le i hx)
  · -- Support equivalence
    intro i R _ hAR
    let R₀ := hPull R
    have : IsLocalRing R₀ := hPull_local R
    have hA₀R₀ : A₀ i ≤ R₀ := fun x hx => hAR (hA₀_mem i hx)
    have hUS : ∀ (N₀ : Submodule k₀ K₀), N₀ ≤ (A₀ i).toSubmodule →
        (UnitSpan R (ringSpan (A i) (Subtype.val '' (N₀ : Set K₀))) ↔ UnitSpan R₀ N₀) := by
      intro N₀ hN₀
      constructor
      · intro hu
        have h1 : (1 : K) ∈ ringSpan R (Subtype.val '' (N₀ : Set K₀)) := by
          rw [← hExt_eq R i N₀ hAR]; exact hu.one_mem
        obtain ⟨l, hl, hsum⟩ := (mem_ringSpan_iff_list R _).mp h1
        obtain ⟨y, hy, hyu⟩ := exists_unitIn_of_sum_eq_one (l.map fun p => p.1 * p.2) (by
          intro z hz
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
          obtain ⟨hp1, x, hx, hp2⟩ := hl p hp
          have hxR : (x : K) ∈ R := hA₀R₀ (hN₀ hx)
          exact mul_mem hp1 (hp2 ▸ hxR)) hsum
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        obtain ⟨hp1, x, hx, hp2⟩ := hl p hp
        have hxR : (x : K) ∈ R := hA₀R₀ (hN₀ hx)
        have hxu : UnitIn R (x : K) := by
          have hyu' : UnitIn R (p.1 * (x : K)) := hp2.symm ▸ hyu
          have : IsUnit ((⟨p.1, hp1⟩ : R) * (⟨x, hxR⟩ : R)) := UnitIn.coe_iff.mp hyu'
          exact UnitIn.coe_iff.mpr (isUnit_of_mul_isUnit_right this)
        exact unitSpan_of_mem_unitIn (fun z hz => hA₀R₀ (hN₀ hz)) hx ((hPull_unit R x).mpr hxu)
      · intro hu
        obtain ⟨x, hx, hxu⟩ := hu.exists_unitIn
        refine unitSpan_of_mem_unitIn ?_ (mem_extendSpan _ (Submodule.subset_span ⟨x, hx, rfl⟩))
          ((hPull_unit R x).mp hxu)
        rw [ringSpan, ((stable_self R).of_le hAR).extendSpan_le, Submodule.span_le]
        rintro _ ⟨z, hz, rfl⟩
        exact hA₀R₀ (hN₀ hz)
    rw [hb_eq i, hUS (b₀ i) (hb₀_le i), hUS (m₀ i) (hm₀.le i)]
    exact hsupp₀ i R₀ hA₀R₀
  · -- Blowup smoothness
    intro i R _ hpt
    obtain ⟨g, hg, hg0, hloc_g⟩ := hpt.exists_localizationOf_chart
    have hchart_le : Blowup.chart (A i) (m i) g ≤ R := hloc_g.le
    obtain ⟨l, hl, hsum_g⟩ := (mem_ringSpan_iff_list (A i) _).mp hg
    have hsum1 : (l.map fun p => p.1 * (p.2 / g)).sum = 1 := by
      have : (l.map fun p => p.1 * (p.2 / g)).sum = (l.map fun p => p.1 * p.2).sum / g := by
        clear hl hsum_g
        induction l with
        | nil => simp
        | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih, add_div, mul_div_assoc]
      rw [this, hsum_g, div_self hg0]
    obtain ⟨z, hz, hzu⟩ := exists_unitIn_of_sum_eq_one (l.map fun p => p.1 * (p.2 / g)) (by
      intro w hw
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
      obtain ⟨hp1, x, hx, hp2⟩ := hl p hp
      have hdiv : p.2 / g ∈ R := hchart_le (Blowup.div_mem_chart (A i) g
        (hp2 ▸ mem_extendSpan _ (Submodule.subset_span ⟨x, hx, rfl⟩)))
      exact mul_mem (hpt.le hp1) hdiv) hsum1
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hp1, g₀, hg₀, hp2⟩ := hl p hp
    have hdiv_mem : (g₀ : K) / g ∈ R := hchart_le (Blowup.div_mem_chart (A i) g
      (mem_extendSpan _ (Submodule.subset_span ⟨g₀, hg₀, rfl⟩)))
    have hdiv_u : UnitIn R ((g₀ : K) / g) := by
      have hzu' : UnitIn R (p.1 * ((g₀ : K) / g)) := hp2.symm ▸ hzu
      have : IsUnit ((⟨p.1, hpt.le hp1⟩ : R) * (⟨(g₀ : K) / g, hdiv_mem⟩ : R)) := UnitIn.coe_iff.mp hzu'
      exact UnitIn.coe_iff.mpr (isUnit_of_mul_isUnit_right this)
    have hg₀_ne : g₀ ≠ 0 := by
      intro h0
      have : (g₀ : K) / g = 0 := by rw [h0]; simp
      exact hdiv_u.ne_zero this
    have hg₀_eq_g : principalSpan R (g₀ : K) = principalSpan R g := by
      apply le_antisymm
      · rw [(stable_principalSpan R g).principalSpan_le, mem_principalSpan_iff_div_mem hg0]
        exact hdiv_mem
      · rw [(stable_principalSpan R (g₀ : K)).principalSpan_le,
          mem_principalSpan_iff_div_mem (fun h => hg₀_ne (Subtype.ext h))]
        have hinv := hdiv_u.inv_mem
        rwa [inv_div] at hinv
    have hExt_g₀ : extendSpan R (m i) = principalSpan R (g₀ : K) := by
      rw [hg₀_eq_g]
      exact ((Blowup.chart_le_iff_generator (mem_extendSpan (A i) hg) hg0).mp hchart_le).2
    have hloc_B : LocalizationOf (Blowup.chart (A i) (m i) (g₀ : K)) R :=
      hpt.localizationOf_chart (mem_extendSpan (A i) (mem_extendSpan _ (Submodule.subset_span ⟨g₀, hg₀, rfl⟩))) hExt_g₀
    let B₀ := Blowup.chart (A₀ i) (m₀ i) g₀
    let B := Blowup.chart (A i) (m i) (g₀ : K)
    have hB_le : B ≤ Algebra.adjoin k (Subtype.val '' (B₀ : Set K₀)) := by
      rw [Blowup.chart_le_iff]
      refine ⟨?_, ?_⟩
      · rw [hA_eq i]
        exact Algebra.adjoin_mono (Set.image_mono (Blowup.le_chart (A₀ i) (m₀ i) g₀))
      · intro x hx
        obtain ⟨lx, hlx, rfl⟩ := (mem_ringSpan_iff_list (A i) _).mp hx
        clear hx
        have : (lx.map fun p => p.1 * p.2).sum / (g₀ : K) = (lx.map fun p => p.1 * (p.2 / (g₀ : K))).sum := by
          clear hlx
          induction lx with
          | nil => simp
          | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih, add_div, mul_div_assoc]
        rw [this]
        clear this
        induction lx with
        | nil => exact zero_mem _
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          obtain ⟨h1, y, hy, h2⟩ := hlx hd (List.mem_cons_self ..)
          have h1' : hd.1 ∈ Algebra.adjoin k (Subtype.val '' (B₀ : Set K₀)) := by
            rw [hA_eq i] at h1
            exact Algebra.adjoin_mono (Set.image_mono (Blowup.le_chart (A₀ i) (m₀ i) g₀)) h1
          have h2' : hd.2 / (g₀ : K) ∈ Algebra.adjoin k (Subtype.val '' (B₀ : Set K₀)) := by
            rw [← h2]
            exact Algebra.subset_adjoin ⟨y / g₀, Blowup.div_mem_chart (A₀ i) g₀ hy, rfl⟩
          exact add_mem (mul_mem h1' h2') (ih fun q hq => hlx q (List.mem_cons_of_mem _ hq))
    have hB_ge : Algebra.adjoin k (Subtype.val '' (B₀ : Set K₀)) ≤ B := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨x, hx, rfl⟩
      let Q : Subalgebra k₀ K₀ :=
        { carrier := {y : K₀ | (y : K) ∈ B}
          mul_mem' := fun ha hb => B.mul_mem ha hb
          one_mem' := B.one_mem
          add_mem' := fun ha hb => B.add_mem ha hb
          zero_mem' := B.zero_mem
          algebraMap_mem' := fun c => by
            show ((algebraMap k₀ K₀ c : K₀) : K) ∈ B
            rw [hcalg c]; exact B.algebraMap_mem (c : k) }
      have hQ : B₀ ≤ Q := by
        rw [Blowup.chart_le_iff]
        refine ⟨fun y hy => Blowup.le_chart _ _ _ (hA₀_mem i hy), fun y hy => ?_⟩
        exact Blowup.div_mem_chart (A i) (g₀ : K) (mem_extendSpan _ (Submodule.subset_span ⟨y, hy, rfl⟩))
      exact hQ hx
    have hB_eq : B = Algebra.adjoin k (Subtype.val '' (B₀ : Set K₀)) := le_antisymm hB_le hB_ge
    let R₀ := hPull R
    have : IsLocalRing R₀ := hPull_local R
    have hB₀R₀ : B₀ ≤ R₀ := fun x hx => hloc_B.le (hB_ge (Algebra.subset_adjoin ⟨x, hx, rfl⟩))
    let P₀ : Ideal B₀ := centerPrime hB₀R₀
    let S₀ := primeLocalization B₀ P₀
    have hpt₀ : Blowup.IsPoint (A₀ i) (m₀ i) S₀ :=
      Blowup.IsPoint.of_localization (localizationOf_primeLocalization P₀) hg₀ hg₀_ne
    have hsm₀_S : Algebra.FormallySmooth k₀ S₀ := hsm₀ i S₀ hpt₀
    have hsm_ten : Algebra.FormallySmooth k (k ⊗[k₀] S₀) := inferInstance
    let S := Algebra.adjoin k (Subtype.val '' (S₀ : Set K₀))
    obtain ⟨eS⟩ := linearDisjoint_tensor_equiv k₀ K₀ hcalg hld S₀
    have hsm_S : Algebra.FormallySmooth k S := Algebra.FormallySmooth.of_equiv eS
    have hBS : B ≤ S := by
      rw [hB_eq]
      exact Algebra.adjoin_mono (Set.image_mono (le_primeLocalization P₀))
    have hSR : S ≤ R := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨x, ⟨d, hd, hdx⟩, rfl⟩
      have hdu : UnitIn R₀ (d : K₀) := (notMem_centerPrime hB₀R₀ d).mp hd
      have hdu' : UnitIn R (d : K) := (hPull_unit R d.1).mp hdu
      have hdx' : (d : K) * (x : K) ∈ R := hB₀R₀ hdx
      exact (hdu'.mul_mem_iff).mp hdx'
    have hloc_SR : LocalizationOf S R := hloc_B.mono_left hBS hSR
    let := inclusionAlgebra hloc_SR.le
    have := inclusionAlgebra_tower hloc_SR.le
    have := hloc_SR.isLocalization
    have : Algebra.FormallySmooth S R := Algebra.FormallySmooth.of_isLocalization (localizationUnits hloc_SR.le)
    exact Algebra.FormallySmooth.comp k S R

end FullDescent


/-! ### 7. Main Countable Perfect Subfield Descent + `Type u → Type 0` Reduction -/

section MainDescent

universe u

private lemma build_countable_perfect_pair {k K : Type u}
    [Field k] [PerfectField k] [Fact (ringChar k).Prime] [Field K] [Algebra k K]
    (C₀ : Finset k) (S_all : Finset K) :
    ∃ (k₀ : Subfield k) (K₀ : Subfield K),
      Countable k₀ ∧ Countable K₀ ∧
      (∀ c ∈ C₀, c ∈ k₀) ∧ (∀ x ∈ S_all, x ∈ K₀) ∧
      (∀ c : k₀, algebraMap k K (c : k) ∈ K₀) ∧
      (∀ x ∈ K₀, ∃ (E : Subfield k), (∀ c ∈ E, c ∈ k₀) ∧
        x ∈ Subfield.closure (algebraMap k K '' (E : Set k) ∪ (S_all : Set K))) ∧
      (∀ a : k₀, ∃ b : k₀, b ^ ringChar k = a) ∧
      (∀ (r : ℕ) (v : Fin r → K₀) (c : Fin r → k),
        (∀ c₀ : Fin r → k₀, ∑ j, algebraMap k K (c₀ j : k) * (v j : K) = 0 → ∀ j, c₀ j = 0) →
        ∑ j, algebraMap k K (c j) * (v j : K) = 0 → ∀ j, c j = 0) := by
  classical
  let p := ringChar k
  have hp : p.Prime := Fact.out
  have hchar_k : CharP k p := ringChar.charP k
  have hperf_k : PerfectRing k p := PerfectField.toPerfectRing p
  have hsurj_frob : Function.Surjective (frobenius k p) := PerfectRing.bijective_frobenius.surjective
  let Ksub : Subfield k → Subfield K := fun E =>
    Subfield.closure (algebraMap k K '' (E : Set k) ∪ (S_all : Set K))
  let nextF : Subfield k → Subfield k := fun E =>
    let roots : Set k := (fun a : E => Classical.choose (hsurj_frob (a : k))) '' Set.univ
    let deps : Set k := ⋃ (r : ℕ) (v : Fin r → Ksub E),
      if h : ∃ c : Fin r → k, c ≠ 0 ∧ ∑ j, algebraMap k K (c j) * (v j : K) = 0
      then Set.range (Classical.choose h) else ∅
    Subfield.closure ((E : Set k) ∪ roots ∪ deps)
  let F : ℕ → Subfield k := Nat.rec (Subfield.closure (C₀ : Set k)) fun _ E => nextF E
  have hF_mono : Monotone F := monotone_nat_of_le_succ fun n x hx =>
    Subfield.subset_closure (Or.inl (Or.inl hx))
  have hKsub_mono : Monotone Ksub := fun _ _ h =>
    Subfield.closure_mono (Set.union_subset_union_left _ (Set.image_mono h))
  have hKn_mono : Monotone (fun n => Ksub (F n)) := hKsub_mono.comp hF_mono
  have hF_cnt : ∀ n, (SetLike.coe (F n)).Countable := by
    intro n
    induction n with
    | zero => exact countable_subfield_closure (Finset.countable_toSet C₀)
    | succ n ih =>
      have : Countable ↥(F n) := ih.to_subtype
      have hKn_cnt : (SetLike.coe (Ksub (F n))).Countable :=
        countable_subfield_closure ((ih.image _).union (Finset.countable_toSet S_all))
      have : Countable ↥(Ksub (F n)) := hKn_cnt.to_subtype
      apply countable_subfield_closure
      refine (ih.union (Set.countable_univ.image _)).union ?_
      refine Set.countable_iUnion fun r => Set.countable_iUnion fun v => ?_
      split_ifs
      · exact Set.countable_range _
      · exact Set.countable_empty
  let k₀ : Subfield k := ⨆ n, F n
  let K₀ : Subfield K := ⨆ n, Ksub (F n)
  have hk₀_mem : ∀ x, x ∈ k₀ ↔ ∃ n, x ∈ F n := fun x =>
    Subfield.mem_iSup_of_directed hF_mono.directed_le
  have hK₀_mem : ∀ x, x ∈ K₀ ↔ ∃ n, x ∈ Ksub (F n) := fun x =>
    Subfield.mem_iSup_of_directed hKn_mono.directed_le
  have hk₀_cnt : Countable k₀ := by
    have hsub : SetLike.coe k₀ = ⋃ n, SetLike.coe (F n) := by
      ext x; simp only [SetLike.mem_coe, Set.mem_iUnion, hk₀_mem]
    change Countable {x : k // x ∈ SetLike.coe k₀}
    exact (hsub ▸ Set.countable_iUnion hF_cnt).to_subtype
  have hK₀_cnt : Countable K₀ := by
    have hsub : SetLike.coe K₀ = ⋃ n, SetLike.coe (Ksub (F n)) := by
      ext x; simp only [SetLike.mem_coe, Set.mem_iUnion, hK₀_mem]
    change Countable {x : K // x ∈ SetLike.coe K₀}
    exact (hsub ▸ Set.countable_iUnion fun n =>
      countable_subfield_closure (((hF_cnt n).image _).union (Finset.countable_toSet S_all))).to_subtype
  refine ⟨k₀, K₀, hk₀_cnt, hK₀_cnt,
    fun c hc => (hk₀_mem c).mpr ⟨0, Subfield.subset_closure hc⟩,
    fun x hx => (hK₀_mem x).mpr ⟨0, Subfield.subset_closure (Or.inr hx)⟩,
    fun c => ?_, fun x hx => ?_, fun a => ?_, fun r v c hv hsum => ?_⟩
  · obtain ⟨n, hn⟩ := (hk₀_mem c.1).mp c.2
    exact (hK₀_mem _).mpr ⟨n, Subfield.subset_closure (Or.inl ⟨c.1, hn, rfl⟩)⟩
  · obtain ⟨n, hn⟩ := (hK₀_mem x).mp hx
    exact ⟨F n, fun c hc => (hk₀_mem c).mpr ⟨n, hc⟩, hn⟩
  · obtain ⟨n, hn⟩ := (hk₀_mem a.1).mp a.2
    let b : k := Classical.choose (hsurj_frob (a : k))
    have hb_eq : b ^ p = (a : k) := Classical.choose_spec (hsurj_frob (a : k))
    have hb_mem : b ∈ k₀ := (hk₀_mem b).mpr ⟨n + 1, Subfield.subset_closure
      (Or.inl (Or.inr ⟨⟨a.1, hn⟩, trivial, rfl⟩))⟩
    exact ⟨⟨b, hb_mem⟩, Subtype.ext hb_eq⟩
  · by_contra hc_ne
    have hc0 : c ≠ 0 := fun h => hc_ne fun j => by rw [h]; rfl
    have hvn : ∀ j : Fin r, ∃ n, (v j : K) ∈ Ksub (F n) := fun j => (hK₀_mem _).mp (v j).2
    choose nv hnv using hvn
    let N : ℕ := Finset.univ.sup nv
    have hvN : ∀ j : Fin r, (v j : K) ∈ Ksub (F N) := fun j =>
      hKn_mono (Finset.le_sup (f := nv) (Finset.mem_univ j)) (hnv j)
    let vN : Fin r → Ksub (F N) := fun j => ⟨(v j : K), hvN j⟩
    have hex : ∃ c' : Fin r → k, c' ≠ 0 ∧ ∑ j, algebraMap k K (c' j) * (vN j : K) = 0 :=
      ⟨c, hc0, hsum⟩
    let c' := Classical.choose hex
    have hc'_spec := Classical.choose_spec hex
    have hc'_k₀ : ∀ j : Fin r, c' j ∈ k₀ := fun j =>
      (hk₀_mem _).mpr ⟨N + 1, Subfield.subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨r,
        Set.mem_iUnion.mpr ⟨vN, by rw [dif_pos hex]; exact ⟨j, rfl⟩⟩⟩))⟩
    let c₀ : Fin r → k₀ := fun j => ⟨c' j, hc'_k₀ j⟩
    have hzero := hv c₀ hc'_spec.2
    apply hc'_spec.1
    funext j
    exact congrArg Subtype.val (hzero j)

private lemma exists_small_field_equiv (E : Type u) [Field E] [Countable E] :
    ∃ (E' : Type) (_ : Field E'), Nonempty (E ≃+* E') := by
  obtain ⟨f, hf⟩ := exists_injective_nat E
  let E' : Type := Set.range f
  let e : E ≃ E' := Equiv.ofInjective f hf
  let hF : Field E' := e.symm.field
  refine ⟨E', hF, ⟨{
    toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_mul' := fun x y => by
      change e (x * y) = e (e.symm (e x) * e.symm (e y))
      simp
    map_add' := fun x y => by
      change e (x + y) = e (e.symm (e x) + e.symm (e y))
      simp }⟩⟩


private lemma extract_k_coeffs_eq {k K : Type u} [Field k] [Field K] [Algebra k K]
    (S : Finset K) {A : Subalgebra k K} (hS : Algebra.adjoin k (S : Set K) = A)
    {z : K} (hz : z ∈ A) :
    ∃ C : Finset k, z ∈ Subring.closure (algebraMap k K '' (C : Set k) ∪ (S : Set K)) := by
  have hz' : z ∈ Algebra.adjoin k (S : Set K) := hS.symm ▸ hz
  exact extract_k_coeffs (S : Set K) hz'

set_option maxHeartbeats 400000 in
theorem resolving_center_of_type0
    (hRes0 : ∀ {k K ι : Type} [Field k] [PerfectField k] [Fact (ringChar k).Prime]
      [Field K] [Algebra k K] [Finite ι] [Nonempty ι]
      (A : ι → Subalgebra k K) (a : ι → Submodule k K),
      IsBirational A → IsMarking A a → (∀ i, Graded.SmoothOff (A i) (a i)) →
      ∃ I, IsMarking A I ∧ ∀ i, Graded.Resolves (A i) (a i) (I i))
    {k K ι : Type u} [Field k] [PerfectField k] [Fact (ringChar k).Prime]
    [Field K] [Algebra k K] [Finite ι] [Nonempty ι]
    (A : ι → Subalgebra k K) (b : ι → Submodule k K)
    (hA : IsBirational A) (hb : IsMarking A b) (hs : ∀ i, Graded.SmoothOff (A i) (b i)) :
    ∃ m, IsMarking A m ∧
      (∀ i (R : Subalgebra k K) [IsLocalRing R], A i ≤ R → (UnitSpan R (b i) ↔ UnitSpan R (m i))) ∧
      (∀ i (R : Subalgebra k K) [IsLocalRing R], Blowup.IsPoint (A i) (m i) R → Algebra.FormallySmooth k R) := by
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  -- Step 1: Finite generators S i for A i and T i for b i
  have hfgA : ∀ i, ∃ s : Finset K, Algebra.adjoin k (s : Set K) = A i :=
    fun i => (Subalgebra.fg_iff_finiteType (A i)).mpr (hA.finiteType i)
  obtain ⟨S, hS⟩ := Classical.axiomOfChoice hfgA
  have hfgb : ∀ i, ∃ t : Finset K, (∀ x ∈ t, x ∈ b i) ∧ b i = ringSpan (A i) (t : Set K) ∧
      ∃ x ∈ t, x ≠ 0 := by
    intro i
    have := hA.finiteType i
    have := Algebra.FiniteType.isNoetherianRing k (A i)
    obtain ⟨s0, hs0⟩ := (IsNoetherian.noetherian (ideal (A i) (b i)))
    have hne : ∃ y ∈ b i, y ≠ 0 := by
      by_contra h
      push Not at h
      exact hb.ne_zero i ((Submodule.eq_bot_iff _).mpr h)
    obtain ⟨y0, hy0, hy0ne⟩ := hne
    let t : Finset K := insert y0 (s0.image Subtype.val)
    refine ⟨t, ?_, ?_, y0, Finset.mem_insert_self .., hy0ne⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hy0
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
        have haI : a ∈ ideal (A i) (b i) := hs0 ▸ Submodule.subset_span ha
        have hae := mem_ideal.mp haI
        rwa [(hb.stable i).eq] at hae
    · apply le_antisymm
      · intro x hx
        have hxI : (⟨x, hb.le i hx⟩ : A i) ∈ ideal (A i) (b i) := mem_ideal.mpr (mem_extendSpan _ hx)
        rw [← hs0] at hxI
        refine Submodule.span_induction (p := fun (u : A i) _ => (u : K) ∈ ringSpan (A i) (t : Set K))
          ?_ (zero_mem _) (fun _ _ _ _ h1 h2 => add_mem h1 h2)
          (fun r u _ hu => (stable_ringSpan _ _).mul_mem r.2 hu) hxI
        intro u hu
        exact mem_ringSpan _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hu))
      · rw [(hb.stable i).ringSpan_le]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hy0
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
          have hae := mem_ideal.mp (hs0 ▸ Submodule.subset_span ha)
          rwa [(hb.stable i).eq] at hae
  obtain ⟨T, hT_all⟩ := Classical.axiomOfChoice hfgb
  have hT_mem := fun i => (hT_all i).1
  have hT_span := fun i => (hT_all i).2.1
  have hT_ne := fun i => (hT_all i).2.2
  let S_all : Finset K := Finset.univ.biUnion S ∪ Finset.univ.biUnion T
  -- Step 2: Collect finite coefficient seed C₀ : Finset k for all finite witnesses
  -- (a) T i ⊆ A i
  have hC_le : ∀ (i : ι) (t : T i), ∃ C : Finset k, (t : K) ∈ Subring.closure (algebraMap k K '' (C : Set k) ∪ (S i : Set K)) :=
    fun i t => extract_k_coeffs_eq (S i) (hS i) (hb.le i (hT_mem i t.1 t.2))
  obtain ⟨C_le, hC_le_spec⟩ := (Classical.axiomOfChoice fun i => Classical.axiomOfChoice (hC_le i))
  -- (b) Fraction ring: every x ∈ S_all has (d, n, Cd, Cn) with d ≠ 0, d * x = n
  have hFrac : ∀ (i : ι) (x : S_all), ∃ q : K × K × Finset k × Finset k,
      q.1 ≠ 0 ∧ q.1 * (x : K) = q.2.1 ∧
      q.1 ∈ Subring.closure (algebraMap k K '' (q.2.2.1 : Set k) ∪ (S i : Set K)) ∧
      q.2.1 ∈ Subring.closure (algebraMap k K '' (q.2.2.2 : Set k) ∪ (S i : Set K)) := by
    intro i x
    have := hA.fractionRing i
    obtain ⟨⟨n, d⟩, hdn⟩ := IsLocalization.surj (nonZeroDivisors (A i)) (x : K)
    have hd0 : (d.1 : K) ≠ 0 := fun h => nonZeroDivisors.ne_zero d.2 (Subtype.ext h)
    have hdn' : (d.1 : K) * (x : K) = (n : K) := by
      have hdn0 : (x : K) * (d.1 : K) = (n : K) := hdn
      rw [mul_comm]
      exact hdn0
    obtain ⟨Cd, hCd⟩ := extract_k_coeffs_eq (S i) (hS i) d.1.2
    obtain ⟨Cn, hCn⟩ := extract_k_coeffs_eq (S i) (hS i) n.2
    exact ⟨((d.1 : K), (n : K), Cd, Cn), hd0, hdn', hCd, hCn⟩
  obtain ⟨qF, hqF⟩ := Classical.axiomOfChoice fun i => Classical.axiomOfChoice (hFrac i)
  let dF := fun i x => (qF i x).1
  let nF := fun i x => (qF i x).2.1
  let CdF := fun i x => (qF i x).2.2.1
  let CnF := fun i x => (qF i x).2.2.2
  have hdF0 : ∀ i x, dF i x ≠ 0 := fun i x => (hqF i x).1
  have hdF_eq : ∀ i x, dF i x * (x : K) = nF i x := fun i x => (hqF i x).2.1
  have hdF_mem : ∀ i x, dF i x ∈ Subring.closure (algebraMap k K '' (CdF i x : Set k) ∪ (S i : Set K)) :=
    fun i x => (hqF i x).2.2.1
  have hnF_mem : ∀ i x, nF i x ∈ Subring.closure (algebraMap k K '' (CnF i x : Set k) ∪ (S i : Set K)) :=
    fun i x => (hqF i x).2.2.2
  -- (c) Compatibility: every t ∈ T i is a sum ∑ p.1 * p.2 with p.1 ∈ A i ⊔ A j, p.2 ∈ T j
  have hSup_adj : ∀ i j, A i ⊔ A j = Algebra.adjoin k ((S i ∪ S j : Finset K) : Set K) := fun i j => by
    rw [Finset.coe_union, Algebra.adjoin_union, hS i, hS j]
  have hComp : ∀ (i j : ι) (t : T i), ∃ q : List (K × K) × Finset k,
      (∀ p ∈ q.1, p.1 ∈ Subring.closure (algebraMap k K '' (q.2 : Set k) ∪ ((S i ∪ S j : Finset K) : Set K)) ∧ p.2 ∈ T j) ∧
      (q.1.map fun p => p.1 * p.2).sum = (t : K) := by
    intro i j t
    have ht : (t : K) ∈ ringSpan (A i ⊔ A j) (T j : Set K) := by
      rw [← extendSpan_ringSpan (le_sup_right : A j ≤ A i ⊔ A j), ← hT_span j, ← hb.agree i j]
      exact mem_extendSpan _ (hT_mem i t.1 t.2)
    obtain ⟨l, hl, hsum⟩ := (mem_ringSpan_iff_list (A i ⊔ A j) (T j : Set K)).mp ht
    have hlistC : ∀ (l' : List (K × K)), (∀ p ∈ l', p.1 ∈ A i ⊔ A j ∧ p.2 ∈ T j) →
        ∃ C : Finset k, ∀ p ∈ l',
          p.1 ∈ Subring.closure (algebraMap k K '' (C : Set k) ∪ ((S i ∪ S j : Finset K) : Set K)) ∧ p.2 ∈ T j := by
      intro l'
      induction l' with
      | nil => intro _; exact ⟨∅, by simp⟩
      | cons a r ih =>
        intro har
        have ha := har a (List.mem_cons_self ..)
        obtain ⟨Ca, hCa⟩ := extract_k_coeffs_eq (S i ∪ S j) (hSup_adj i j).symm ha.1
        obtain ⟨Cr, hCr⟩ := ih fun p hp => har p (List.mem_cons_of_mem _ hp)
        refine ⟨Ca ∪ Cr, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨Subring.closure_mono (Set.union_subset_union_left _ (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left))) hCa, ha.2⟩
        · exact ⟨Subring.closure_mono (Set.union_subset_union_left _ (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right))) (hCr p hp').1, (hCr p hp').2⟩
    obtain ⟨C, hC⟩ := hlistC l hl
    exact ⟨(l, C), hC, hsum⟩
  obtain ⟨qComp, hqComp⟩ := Classical.axiomOfChoice fun i => Classical.axiomOfChoice fun j => Classical.axiomOfChoice (hComp i j)
  let lComp := fun i j t => (qComp i j t).1
  let CComp := fun i j t => (qComp i j t).2
  have hlComp := fun i j t => (hqComp i j t).1
  have hsumComp := fun i j t => (hqComp i j t).2
  -- (d) Overlap conductor: for i, j, y ∈ S j, ∑ b * d = 1 with d, d*y ∈ A i and b ∈ A i ⊔ A j
  have hOv : ∀ (i j : ι) (y : S j), ∃ q : List (K × K) × Finset k,
      (∀ p ∈ q.1,
        p.1 ∈ Subring.closure (algebraMap k K '' (q.2 : Set k) ∪ (S i : Set K)) ∧
        p.1 * (y : K) ∈ Subring.closure (algebraMap k K '' (q.2 : Set k) ∪ (S i : Set K)) ∧
        p.2 ∈ Subring.closure (algebraMap k K '' (q.2 : Set k) ∪ ((S i ∪ S j : Finset K) : Set K))) ∧
      (q.1.map fun p => p.2 * p.1).sum = 1 := by
    intro i j y
    have hy : (y : K) ∈ A i ⊔ A j := (le_sup_right : A j ≤ _) (by rw [← hS j]; exact Algebra.subset_adjoin y.2)
    obtain ⟨l, hl, hsum⟩ := preservesLocalizations_conductor (hA.overlap i j) hy
    have hlistC : ∀ (l' : List (K × K)), (∀ p ∈ l', p.1 ∈ A i ∧ p.1 * (y : K) ∈ A i ∧ p.2 ∈ A i ⊔ A j) →
        ∃ C : Finset k, ∀ p ∈ l',
          p.1 ∈ Subring.closure (algebraMap k K '' (C : Set k) ∪ (S i : Set K)) ∧
          p.1 * (y : K) ∈ Subring.closure (algebraMap k K '' (C : Set k) ∪ (S i : Set K)) ∧
          p.2 ∈ Subring.closure (algebraMap k K '' (C : Set k) ∪ ((S i ∪ S j : Finset K) : Set K)) := by
      intro l'
      induction l' with
      | nil => intro _; exact ⟨∅, by simp⟩
      | cons a r ih =>
        intro har
        obtain ⟨h1, h2, h3⟩ := har a (List.mem_cons_self ..)
        obtain ⟨C1, hC1⟩ := extract_k_coeffs_eq (S i) (hS i) h1
        obtain ⟨C2, hC2⟩ := extract_k_coeffs_eq (S i) (hS i) h2
        obtain ⟨C3, hC3⟩ := extract_k_coeffs_eq (S i ∪ S j) (hSup_adj i j).symm h3
        obtain ⟨Cr, hCr⟩ := ih fun p hp => har p (List.mem_cons_of_mem _ hp)
        refine ⟨C1 ∪ C2 ∪ C3 ∪ Cr, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · refine ⟨Subring.closure_mono (Set.union_subset_union_left _ (Set.image_mono
              (Finset.coe_subset.mpr (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))))) hC1,
            Subring.closure_mono (Set.union_subset_union_left _ (Set.image_mono
              (Finset.coe_subset.mpr (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))))) hC2,
            Subring.closure_mono (Set.union_subset_union_left _ (Set.image_mono
              (Finset.coe_subset.mpr (Finset.subset_union_right.trans Finset.subset_union_left)))) hC3⟩
        · obtain ⟨r1, r2, r3⟩ := hCr p hp'
          refine ⟨Subring.closure_mono (Set.union_subset_union_left _ (Set.image_mono
              (Finset.coe_subset.mpr Finset.subset_union_right))) r1,
            Subring.closure_mono (Set.union_subset_union_left _ (Set.image_mono
              (Finset.coe_subset.mpr Finset.subset_union_right))) r2,
            Subring.closure_mono (Set.union_subset_union_left _ (Set.image_mono
              (Finset.coe_subset.mpr Finset.subset_union_right))) r3⟩
    obtain ⟨C, hC⟩ := hlistC l hl
    exact ⟨(l, C), hC, hsum⟩
  obtain ⟨qOv, hqOv⟩ := Classical.axiomOfChoice fun i => Classical.axiomOfChoice fun j => Classical.axiomOfChoice (hOv i j)
  let lOv := fun i j y => (qOv i j y).1
  let COv := fun i j y => (qOv i j y).2
  have hlOv := fun i j y => (hqOv i j y).1
  have hsumOv := fun i j y => (hqOv i j y).2
  let C₁ : Finset k := Finset.univ.biUnion fun i => (T i).attach.biUnion fun t => C_le i t
  let C₂ : Finset k := Finset.univ.biUnion fun i => S_all.attach.biUnion fun x => CdF i x ∪ CnF i x
  let C₃ : Finset k := Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (T i).attach.biUnion fun t => CComp i j t
  let C₄ : Finset k := Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (S j).attach.biUnion fun y => COv i j y
  let C₀ : Finset k := C₁ ∪ C₂ ∪ C₃ ∪ C₄
  -- Step 3: Build countable perfect linearly-disjoint pair (k₀, K₀)
  let p := ringChar k
  have hp : p.Prime := Fact.out
  obtain ⟨k₀, K₀, hk₀_cnt, hK₀_cnt, hC₀_k₀, hSall_K₀, hkk, hK₀_gen, hroots_k₀, hld_raw⟩ :=
    build_countable_perfect_pair C₀ S_all
  have hC1_k₀ : ∀ i t c, c ∈ C_le i t → c ∈ k₀ := fun i t c hc =>
    hC₀_k₀ c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨t, Finset.mem_attach _ _, hc⟩⟩))))
  have hC2d_k₀ : ∀ i x c, c ∈ CdF i x → c ∈ k₀ := fun i x c hc =>
    hC₀_k₀ c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨x, Finset.mem_attach _ _, Finset.mem_union_left _ hc⟩⟩))))
  have hC2n_k₀ : ∀ i x c, c ∈ CnF i x → c ∈ k₀ := fun i x c hc =>
    hC₀_k₀ c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨x, Finset.mem_attach _ _, Finset.mem_union_right _ hc⟩⟩))))
  have hC3_k₀ : ∀ i j t c, c ∈ CComp i j t → c ∈ k₀ := fun i j t c hc =>
    hC₀_k₀ c (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨t, Finset.mem_attach _ _, hc⟩⟩⟩)))
  have hC4_k₀ : ∀ i j y c, c ∈ COv i j y → c ∈ k₀ := fun i j y c hc =>
    hC₀_k₀ c (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨y, Finset.mem_attach _ _, hc⟩⟩⟩))
  let : Algebra k₀ K₀ :=
    (RingHom.codRestrict ((algebraMap k K).comp k₀.subtype) K₀ fun c => hkk c).toAlgebra
  have hcalg : ∀ c : k₀, ((algebraMap k₀ K₀ c : K₀) : K) = algebraMap k K (c : k) := fun _ => rfl
  have : IsScalarTower k₀ K₀ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hchar_k₀ : CharP k₀ p := by
    constructor
    intro n
    rw [← Subtype.coe_inj]
    change k₀.subtype (n : k₀) = 0 ↔ p ∣ n
    rw [map_natCast]
    exact CharP.cast_eq_zero_iff k p n
  have hperf_k₀ : PerfectField k₀ := by
    have : PerfectRing k₀ p := ⟨⟨frobenius_inj k₀ p, fun a => hroots_k₀ a⟩⟩
    exact PerfectRing.toPerfectField k₀ p
  have hringChar_k₀ : ringChar k₀ = p := ringChar.eq k₀ p
  have hFact_k₀ : Fact (ringChar k₀).Prime := ⟨hringChar_k₀ ▸ hp⟩
  have hld : ∀ (r : ℕ) (v : Fin r → K₀) (c : Fin r → k),
      LinearIndependent k₀ v →
      ∑ j, algebraMap k K (c j) * (v j : K) = 0 → ∀ j, c j = 0 := by
    intro r v c hv hsum
    refine hld_raw r v c (fun c₀ h0 => Fintype.linearIndependent_iff.mp hv c₀ ?_) hsum
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
    exact h0
  -- Step 4: Define A₀ i and b₀ i in K₀
  let S₀ : ι → Finset K₀ := fun i =>
    (S i).attach.image fun x => ⟨x.1, hSall_K₀ x.1 (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, x.2⟩))⟩
  let T₀ : ι → Finset K₀ := fun i =>
    (T i).attach.image fun x => ⟨x.1, hSall_K₀ x.1 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, x.2⟩))⟩
  let A₀ : ι → Subalgebra k₀ K₀ := fun i => Algebra.adjoin k₀ (S₀ i : Set K₀)
  let b₀ : ι → Submodule k₀ K₀ := fun i => ringSpan (A₀ i) (T₀ i : Set K₀)
  have hS₀_img : ∀ i, Subtype.val '' (S₀ i : Set K₀) = (S i : Set K) := by
    intro i; ext x; constructor
    · rintro ⟨a, ha, rfl⟩; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha; exact b.2
    · intro hx; exact ⟨⟨x, hSall_K₀ x (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  have hT₀_img : ∀ i, Subtype.val '' (T₀ i : Set K₀) = (T i : Set K) := by
    intro i; ext x; constructor
    · rintro ⟨a, ha, rfl⟩; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha; exact b.2
    · intro hx; exact ⟨⟨x, hSall_K₀ x (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  have hSubring_A₀ : ∀ {i : ι} {C : Finset k} (hC : ∀ c ∈ C, c ∈ k₀) {z : K},
      z ∈ Subring.closure (algebraMap k K '' (C : Set k) ∪ (S i : Set K)) →
      ∃ z₀ : K₀, z₀ ∈ A₀ i ∧ (z₀ : K) = z := by
    intro i C hC z hz
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨c, hc, rfl⟩ | hx
      · exact ⟨algebraMap k₀ K₀ ⟨c, hC c hc⟩, (A₀ i).algebraMap_mem _, rfl⟩
      · have hxK : x ∈ K₀ := hSall_K₀ x (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))
        refine ⟨⟨x, hxK⟩, Algebra.subset_adjoin ?_, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
    | zero => exact ⟨0, zero_mem _, rfl⟩
    | one => exact ⟨1, one_mem _, rfl⟩
    | add _ _ _ _ ih1 ih2 =>
      obtain ⟨x, hx, rfl⟩ := ih1; obtain ⟨y, hy, rfl⟩ := ih2
      exact ⟨x + y, add_mem hx hy, rfl⟩
    | neg _ _ ih =>
      obtain ⟨x, hx, rfl⟩ := ih; exact ⟨-x, neg_mem hx, rfl⟩
    | mul _ _ _ _ ih1 ih2 =>
      obtain ⟨x, hx, rfl⟩ := ih1; obtain ⟨y, hy, rfl⟩ := ih2
      exact ⟨x * y, mul_mem hx hy, rfl⟩
  have hSubring_Sup₀ : ∀ {i j : ι} {C : Finset k} (hC : ∀ c ∈ C, c ∈ k₀) {z : K},
      z ∈ Subring.closure (algebraMap k K '' (C : Set k) ∪ ((S i ∪ S j : Finset K) : Set K)) →
      ∃ z₀ : K₀, z₀ ∈ A₀ i ⊔ A₀ j ∧ (z₀ : K) = z := by
    intro i j C hC z hz
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨c, hc, rfl⟩ | hx
      · exact ⟨algebraMap k₀ K₀ ⟨c, hC c hc⟩, (A₀ i ⊔ A₀ j).algebraMap_mem _, rfl⟩
      · rcases Finset.mem_union.mp hx with hxi | hxj
        · have hxK : x ∈ K₀ := hSall_K₀ x (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩))
          exact ⟨⟨x, hxK⟩, (le_sup_left : A₀ i ≤ _) (Algebra.subset_adjoin (Finset.mem_image.mpr ⟨⟨x, hxi⟩, Finset.mem_attach _ _, rfl⟩)), rfl⟩
        · have hxK : x ∈ K₀ := hSall_K₀ x (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxj⟩))
          exact ⟨⟨x, hxK⟩, (le_sup_right : A₀ j ≤ _) (Algebra.subset_adjoin (Finset.mem_image.mpr ⟨⟨x, hxj⟩, Finset.mem_attach _ _, rfl⟩)), rfl⟩
    | zero => exact ⟨0, zero_mem _, rfl⟩
    | one => exact ⟨1, one_mem _, rfl⟩
    | add _ _ _ _ ih1 ih2 =>
      obtain ⟨x, hx, rfl⟩ := ih1; obtain ⟨y, hy, rfl⟩ := ih2
      exact ⟨x + y, add_mem hx hy, rfl⟩
    | neg _ _ ih =>
      obtain ⟨x, hx, rfl⟩ := ih; exact ⟨-x, neg_mem hx, rfl⟩
    | mul _ _ _ _ ih1 ih2 =>
      obtain ⟨x, hx, rfl⟩ := ih1; obtain ⟨y, hy, rfl⟩ := ih2
      exact ⟨x * y, mul_mem hx hy, rfl⟩
  have hA_eq : ∀ i, A i = Algebra.adjoin k (Subtype.val '' (A₀ i : Set K₀)) := by
    intro i
    apply le_antisymm
    · rw [← hS i, Algebra.adjoin_le_iff]
      intro x hx
      rw [← hS₀_img i] at hx
      obtain ⟨x₀, hx₀, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨x₀, Algebra.subset_adjoin hx₀, rfl⟩
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨x, hx, rfl⟩
      induction hx using Algebra.adjoin_induction with
      | mem y hy =>
        have : (y : K) ∈ (S i : Set K) := hS₀_img i ▸ ⟨y, hy, rfl⟩
        exact hS i ▸ Algebra.subset_adjoin this
      | algebraMap c => exact (A i).algebraMap_mem (c : k)
      | add _ _ _ _ ih1 ih2 => exact add_mem ih1 ih2
      | mul _ _ _ _ ih1 ih2 => exact mul_mem ih1 ih2
  have hb_eq : ∀ i, b i = ringSpan (A i) (Subtype.val '' (b₀ i : Set K₀)) := by
    intro i
    apply le_antisymm
    · rw [hT_span i, (stable_ringSpan _ _).ringSpan_le]
      intro x hx
      rw [← hT₀_img i] at hx
      obtain ⟨x₀, hx₀, rfl⟩ := hx
      exact mem_ringSpan (A i) ⟨x₀, mem_ringSpan (A₀ i) hx₀, rfl⟩
    · rw [(hb.stable i).ringSpan_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨l, hl, rfl⟩ := (mem_ringSpan_iff_list (A₀ i) (T₀ i : Set K₀)).mp hx
      clear hx
      induction l with
      | nil => exact zero_mem _
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, Subfield.coe_add, Subfield.coe_mul]
        have hhd := hl hd (List.mem_cons_self ..)
        have h1 : (hd.1 : K) ∈ A i := hA_eq i ▸ Algebra.subset_adjoin ⟨hd.1, hhd.1, rfl⟩
        have h2 : (hd.2 : K) ∈ b i := hT_mem i hd.2 (by rw [← Finset.mem_coe, ← hT₀_img i]; exact ⟨hd.2, hhd.2, rfl⟩)
        exact add_mem ((hb.stable i).mul_mem h1 h2) (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
  have hb₀_le : ∀ i, b₀ i ≤ (A₀ i).toSubmodule := by
    intro i
    rw [(stable_self _).ringSpan_le]
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z₀, hz₀, hz_eq⟩ := hSubring_A₀ (hC1_k₀ i t) (hC_le_spec i t)
    have hzt : z₀ = ⟨t.1, hSall_K₀ t.1 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, t.2⟩))⟩ := Subtype.ext hz_eq
    exact hzt ▸ hz₀
  -- Step 5: Verify IsBirational A₀, IsMarking A₀ b₀, SmoothOff A₀ b₀
  have hA₀_bir : IsBirational A₀ := by
    refine ⟨fun i => (Subalgebra.fg_iff_finiteType (A₀ i)).mp ⟨S₀ i, rfl⟩, fun i => ?_, fun i j => ?_⟩
    · -- IsFractionRing (A₀ i) K₀
      refine { map_units := fun y => isUnit_iff_ne_zero.mpr (fun h => nonZeroDivisors.ne_zero y.2 (Subtype.ext h)), surj := ?_, exists_of_eq := fun {x y} hxy => ⟨1, by rw [show x = y from Subtype.ext hxy]⟩ }
      let FracSet : Subfield K₀ :=
        { carrier := {x : K₀ | ∃ d : A₀ i, d ≠ 0 ∧ (d : K₀) * x ∈ A₀ i}
          zero_mem' := ⟨1, one_ne_zero, by simp⟩
          one_mem' := ⟨1, one_ne_zero, by simp⟩
          add_mem' := by
            rintro x y ⟨a, ha, hax⟩ ⟨b, hb, hby⟩
            refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
            change (a : K₀) * b * (x + y) ∈ A₀ i
            rw [mul_add, mul_assoc, mul_assoc, mul_left_comm (a : K₀) b x]
            exact add_mem (mul_mem b.2 hax) (mul_mem a.2 hby)
          neg_mem' := by
            rintro x ⟨a, ha, hax⟩
            exact ⟨a, ha, by rw [mul_neg]; exact neg_mem hax⟩
          mul_mem' := by
            rintro x y ⟨a, ha, hax⟩ ⟨b, hb, hby⟩
            refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
            change (a : K₀) * b * (x * y) ∈ A₀ i
            rw [mul_mul_mul_comm]
            exact mul_mem hax hby
          inv_mem' := by
            rintro x ⟨a, ha, hax⟩
            by_cases hx0 : x = 0
            · subst hx0; exact ⟨1, one_ne_zero, by simp⟩
            · refine ⟨⟨(a : K₀) * x, hax⟩, fun h => mul_ne_zero (fun h0 => ha (Subtype.ext h0)) hx0 (congrArg Subtype.val h), ?_⟩
              change ((a : K₀) * x) * x⁻¹ ∈ A₀ i
              rw [mul_inv_cancel_right₀ hx0]
              exact a.2 }
      have hK₀_le : ∀ x : K₀, x ∈ FracSet := by
        intro x
        obtain ⟨E, hEk₀, hn⟩ := hK₀_gen x.1 x.2
        have hsub : Subfield.closure (algebraMap k K '' (E : Set k) ∪ (S_all : Set K)) ≤
            (Subfield.map K₀.subtype FracSet) := by
          rw [Subfield.closure_le]
          rintro z (⟨c, hc, rfl⟩ | hz)
          · have hck : c ∈ k₀ := hEk₀ c hc
            refine ⟨algebraMap k₀ K₀ ⟨c, hck⟩, ⟨1, one_ne_zero, by simpa using (A₀ i).algebraMap_mem ⟨c, hck⟩⟩, rfl⟩
          · obtain ⟨d₀, hd₀, hd_eq⟩ := hSubring_A₀ (hC2d_k₀ i ⟨z, hz⟩) (hdF_mem i ⟨z, hz⟩)
            obtain ⟨n₀, hn₀, hn_eq⟩ := hSubring_A₀ (hC2n_k₀ i ⟨z, hz⟩) (hnF_mem i ⟨z, hz⟩)
            refine ⟨⟨z, hSall_K₀ z hz⟩, ⟨⟨d₀, hd₀⟩, fun h => hdF0 i ⟨z, hz⟩ (hd_eq.symm.trans (congrArg Subtype.val (congrArg Subtype.val h))), ?_⟩, rfl⟩
            have heq : d₀ * (⟨z, hSall_K₀ z hz⟩ : K₀) = n₀ := Subtype.ext (by
              change (d₀ : K) * z = (n₀ : K)
              rw [hd_eq, hn_eq]; exact hdF_eq i ⟨z, hz⟩)
            exact heq ▸ hn₀
        obtain ⟨y, hy, hyx⟩ := hsub hn
        exact Subtype.ext hyx ▸ hy
      intro z
      obtain ⟨d, hd0, hdz⟩ := hK₀_le z
      exact ⟨(⟨(d : K₀) * z, hdz⟩, ⟨d, mem_nonZeroDivisors_of_ne_zero hd0⟩), by change z * (d : K₀) = (d : K₀) * z; ring⟩
    · -- PreservesLocalizations (A₀ i) (A₀ i ⊔ A₀ j)
      refine ⟨le_sup_left, fun R₀ _ hloc => ?_⟩
      -- Every element of A₀ i ⊔ A₀ j has a unit denominator in A₀ i wrt R₀
      let Good : Subalgebra k₀ K₀ :=
        { carrier := {x : K₀ | ∃ d ∈ A₀ i, UnitIn R₀ d ∧ d * x ∈ A₀ i}
          one_mem' := ⟨1, one_mem _, UnitIn.one R₀, by simp⟩
          zero_mem' := ⟨1, one_mem _, UnitIn.one R₀, by simp⟩
          add_mem' := by
            rintro x y ⟨a, ha, hau, hax⟩ ⟨b, hb, hbu, hby⟩
            refine ⟨a * b, mul_mem ha hb, hau.mul hbu, ?_⟩
            rw [mul_add, mul_assoc, mul_assoc, mul_left_comm a b x]
            exact add_mem (mul_mem hb hax) (mul_mem ha hby)
          mul_mem' := by
            rintro x y ⟨a, ha, hau, hax⟩ ⟨b, hb, hbu, hby⟩
            refine ⟨a * b, mul_mem ha hb, hau.mul hbu, ?_⟩
            rw [mul_mul_mul_comm]; exact mul_mem hax hby
          algebraMap_mem' := fun c => ⟨1, one_mem _, UnitIn.one R₀, by simpa using (A₀ i).algebraMap_mem c⟩ }
      have hSup_good : A₀ i ⊔ A₀ j ≤ Good := by
        refine sup_le (fun x hx => ⟨1, one_mem _, UnitIn.one R₀, by simpa using hx⟩) ?_
        rw [Algebra.adjoin_le_iff]
        intro y hy
        obtain ⟨yj, hyj, rfl⟩ := Finset.mem_image.mp hy
        have hCsub : ∀ c ∈ COv i j yj, c ∈ k₀ := hC4_k₀ i j yj
        have hlist₀ : ∀ (l' : List (K × K)),
            (∀ p ∈ l',
              p.1 ∈ Subring.closure (algebraMap k K '' (COv i j yj : Set k) ∪ (S i : Set K)) ∧
              p.1 * (yj : K) ∈ Subring.closure (algebraMap k K '' (COv i j yj : Set k) ∪ (S i : Set K)) ∧
              p.2 ∈ Subring.closure (algebraMap k K '' (COv i j yj : Set k) ∪ ((S i ∪ S j : Finset K) : Set K))) →
            ∃ l₀ : List (K₀ × K₀),
              (∀ q ∈ l₀, q.1 ∈ A₀ i ∧ q.1 * (⟨yj.1, hSall_K₀ yj.1 (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, yj.2⟩))⟩ : K₀) ∈ A₀ i ∧ q.2 ∈ A₀ i ⊔ A₀ j) ∧
              ((l₀.map fun q => q.2 * q.1).sum : K₀).val = (l'.map fun p => p.2 * p.1).sum := by
          intro l'
          induction l' with
          | nil => intro _; exact ⟨[], by simp, by simp⟩
          | cons hd tl ih =>
            intro hlt
            obtain ⟨h1, h2, h3⟩ := hlt hd (List.mem_cons_self ..)
            obtain ⟨d₀, hd₀, hd_eq⟩ := hSubring_A₀ hCsub h1
            obtain ⟨dy₀, hdy₀, hdy_eq⟩ := hSubring_A₀ hCsub h2
            obtain ⟨b₀', hb₀', hb_eq⟩ := hSubring_Sup₀ hCsub h3
            obtain ⟨tl₀, htl₀, hsum_tl⟩ := ih fun p hp => hlt p (List.mem_cons_of_mem _ hp)
            refine ⟨(d₀, b₀') :: tl₀, ?_, ?_⟩
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq'
              · refine ⟨hd₀, ?_, hb₀'⟩
                have heq : d₀ * (⟨yj.1, hSall_K₀ yj.1 (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, yj.2⟩))⟩ : K₀) = dy₀ := Subtype.ext (by
                  change (d₀ : K) * yj.1 = (dy₀ : K); rw [hd_eq, hdy_eq])
                exact heq ▸ hdy₀
              · exact htl₀ q hq'
            · simp only [List.map_cons, List.sum_cons, Subfield.coe_add, Subfield.coe_mul,
                hb_eq, hd_eq, hsum_tl]
        obtain ⟨l₀, hl₀, hsum₀⟩ := hlist₀ (lOv i j yj) (hlOv i j yj)
        have hsum1 : (l₀.map fun q => q.2 * q.1).sum = 1 := Subtype.ext (hsum₀.trans (hsumOv i j yj))
        obtain ⟨z, hz, hzu⟩ := exists_unitIn_of_sum_eq_one (l₀.map fun q => q.2 * q.1) (by
          intro w hw
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
          exact mul_mem (hloc.le (hl₀ q hq).2.2) (hloc.le ((le_sup_left : A₀ i ≤ _) (hl₀ q hq).1))) hsum1
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
        obtain ⟨hq1, hq1y, hq2⟩ := hl₀ q hq
        have hqu : UnitIn R₀ q.1 := by
          have : IsUnit ((⟨q.2, hloc.le hq2⟩ : R₀) * (⟨q.1, hloc.le ((le_sup_left : A₀ i ≤ _) hq1)⟩ : R₀)) :=
            UnitIn.coe_iff.mp hzu
          exact UnitIn.coe_iff.mpr (isUnit_of_mul_isUnit_right this)
        exact ⟨q.1, hq1, hqu, hq1y⟩
      have hloc_sup : LocalizationOf (A₀ i) (A₀ i ⊔ A₀ j) → LocalizationOf (A₀ i) R₀ := fun h => h.trans hloc
      refine ⟨(le_sup_left : A₀ i ≤ _).trans hloc.le, fun x hx => ?_⟩
      obtain ⟨d, hd, hdu, hdx⟩ := hloc.exists_denominator x hx
      obtain ⟨a, ha, hau, had⟩ := hSup_good hd
      obtain ⟨b, hb', hbu, hbdx⟩ := hSup_good hdx
      refine ⟨b * (a * d), mul_mem hb' had, hbu.mul (hau.mul hdu), ?_⟩
      rw [mul_left_comm b a d, mul_assoc, mul_assoc]
      exact mul_mem ha hbdx
  have hmk₀ : IsMarking A₀ b₀ := by
    refine ⟨⟨fun i j => ?_⟩, fun i => ?_, fun i => stable_ringSpan _ _, hb₀_le⟩
    · have hdir : ∀ i₁ i₂, extendSpan (A₀ i₁ ⊔ A₀ i₂) (b₀ i₁) ≤ extendSpan (A₀ i₁ ⊔ A₀ i₂) (b₀ i₂) := by
        intro i₁ i₂
        rw [extendSpan_ringSpan (le_sup_left : A₀ i₁ ≤ _), extendSpan_ringSpan (le_sup_right : A₀ i₂ ≤ _),
          (stable_ringSpan _ _).ringSpan_le]
        intro x hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        have hCsub : ∀ c ∈ CComp i₁ i₂ t, c ∈ k₀ := hC3_k₀ i₁ i₂ t
        have hlist₀ : ∀ (l' : List (K × K)),
            (∀ p ∈ l', p.1 ∈ Subring.closure (algebraMap k K '' (CComp i₁ i₂ t : Set k) ∪ ((S i₁ ∪ S i₂ : Finset K) : Set K)) ∧ p.2 ∈ T i₂) →
            ∃ z₀ ∈ ringSpan (A₀ i₁ ⊔ A₀ i₂) (T₀ i₂ : Set K₀), (z₀ : K) = (l'.map fun p => p.1 * p.2).sum := by
          intro l'
          induction l' with
          | nil => intro _; exact ⟨0, zero_mem _, by simp⟩
          | cons hd tl ih =>
            intro hlt
            obtain ⟨h1, h2⟩ := hlt hd (List.mem_cons_self ..)
            obtain ⟨r₀, hr₀, hr_eq⟩ := hSubring_Sup₀ hCsub h1
            obtain ⟨z_tl, hz_tl, hsum_tl⟩ := ih fun p hp => hlt p (List.mem_cons_of_mem _ hp)
            let u₀ : K₀ := ⟨hd.2, hSall_K₀ hd.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ i₂, h2⟩))⟩
            have hu₀ : u₀ ∈ (T₀ i₂ : Set K₀) := Finset.mem_image.mpr ⟨⟨hd.2, h2⟩, Finset.mem_attach _ _, rfl⟩
            refine ⟨r₀ * u₀ + z_tl, add_mem ((stable_ringSpan _ _).mul_mem hr₀ (mem_ringSpan _ hu₀)) hz_tl, ?_⟩
            simp only [List.map_cons, List.sum_cons, Subfield.coe_add, Subfield.coe_mul, hr_eq, hsum_tl]
            rfl
        obtain ⟨z₀, hz₀, hz_eq⟩ := hlist₀ (lComp i₁ i₂ t) (hlComp i₁ i₂ t)
        have heq : z₀ = ⟨t.1, hSall_K₀ t.1 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ i₁, t.2⟩))⟩ := Subtype.ext (hz_eq.trans (hsumComp i₁ i₂ t))
        exact heq ▸ hz₀
      exact le_antisymm (hdir i j) (by rw [sup_comm]; exact hdir j i)
    · obtain ⟨y0, hy0T, hy0ne⟩ := hT_ne i
      intro h0
      let y₀ : K₀ := ⟨y0, hSall_K₀ y0 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy0T⟩))⟩
      have hy₀_mem : y₀ ∈ b₀ i := mem_ringSpan _ (Finset.mem_image.mpr ⟨⟨y0, hy0T⟩, Finset.mem_attach _ _, rfl⟩)
      rw [h0] at hy₀_mem
      exact hy0ne (congrArg Subtype.val hy₀_mem)
  have hs₀ : ∀ i, Graded.SmoothOff (A₀ i) (b₀ i) := by
    intro i R₀ _ hloc hu
    have h1 : (1 : K₀) ∈ ringSpan R₀ (T₀ i : Set K₀) := by
      rw [← extendSpan_ringSpan hloc.le]; exact hu.one_mem
    obtain ⟨l, hl, hsum⟩ := (mem_ringSpan_iff_list R₀ (T₀ i : Set K₀)).mp h1
    obtain ⟨z, hz, hzu⟩ := exists_unitIn_of_sum_eq_one (l.map fun p => p.1 * p.2) (by
      intro w hw
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
      exact mul_mem (hl p hp).1 (hloc.le (hb₀_le i (mem_ringSpan (A₀ i) (hl p hp).2)))) hsum
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    have hfu : UnitIn R₀ p.2 := by
      have : IsUnit ((⟨p.1, (hl p hp).1⟩ : R₀) * (⟨p.2, hloc.le (hb₀_le i (mem_ringSpan (A₀ i) (hl p hp).2))⟩ : R₀)) :=
        UnitIn.coe_iff.mp hzu
      exact UnitIn.coe_iff.mpr (isUnit_of_mul_isUnit_right this)
    have hf0 : p.2 ≠ 0 := hfu.ne_zero
    have hf_b₀ : p.2 ∈ b₀ i := mem_ringSpan (A₀ i) (hl p hp).2
    have hf_b : (p.2 : K) ∈ b i := hT_mem i p.2 (by rw [← Finset.mem_coe, ← hT₀_img i]; exact ⟨p.2, (hl p hp).2, rfl⟩)
    let Af₀ := localizedSubalgebra (A₀ i) (Submonoid.powers (⟨p.2, hb₀_le i hf_b₀⟩ : A₀ i))
    let Af := localizedSubalgebra (A i) (Submonoid.powers (⟨(p.2 : K), hb.le i hf_b⟩ : A i))
    have h0M₀ : (0 : A₀ i) ∉ Submonoid.powers (⟨p.2, hb₀_le i hf_b₀⟩ : A₀ i) := by
      rintro ⟨n, hn⟩; exact pow_ne_zero n hf0 (congrArg Subtype.val hn)
    have hloc_Af₀ : LocalizationOf (A₀ i) Af₀ := localizationOf_localizedSubalgebra _ h0M₀
    have hAf_eq : Af = Algebra.adjoin k (Subtype.val '' (Af₀ : Set K₀)) := by
      apply le_antisymm
      · rintro x ⟨d, ⟨n, rfl⟩, hdx⟩
        have heq : x = ((p.2 : K)⁻¹) ^ n * ((p.2 : K) ^ n * x) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (fun h => hf0 (Subtype.ext h)), one_pow, one_mul]
        rw [heq]
        have hinv_Af₀ : p.2⁻¹ ∈ Af₀ := ⟨⟨p.2, hb₀_le i hf_b₀⟩, ⟨1, pow_one _⟩, by
          change p.2 * p.2⁻¹ ∈ A₀ i; rw [mul_inv_cancel₀ hf0]; exact one_mem _⟩
        have h1' : (p.2 : K)⁻¹ ∈ Algebra.adjoin k (Subtype.val '' (Af₀ : Set K₀)) :=
          Algebra.subset_adjoin ⟨p.2⁻¹, hinv_Af₀, rfl⟩
        have h2' : (p.2 : K) ^ n * x ∈ Algebra.adjoin k (Subtype.val '' (Af₀ : Set K₀)) := by
          have : (p.2 : K) ^ n * x ∈ A i := hdx
          rw [hA_eq i] at this
          exact Algebra.adjoin_mono (Set.image_mono hloc_Af₀.le) this
        exact mul_mem (pow_mem h1' n) h2'
      · rw [Algebra.adjoin_le_iff]
        rintro _ ⟨x, ⟨d, ⟨n, rfl⟩, hdx⟩, rfl⟩
        refine ⟨⟨(p.2 : K), hb.le i hf_b⟩ ^ n, ⟨n, rfl⟩, ?_⟩
        change (p.2 : K) ^ n * (x : K) ∈ A i
        have : (p.2 ^ n * x : K₀) ∈ A₀ i := hdx
        rw [hA_eq i]
        exact Algebra.subset_adjoin ⟨p.2 ^ n * x, this, rfl⟩
    have := hA.finiteType i
    have hsm_Af : Algebra.FormallySmooth k Af :=
      formallySmooth_away_of_smoothOff (hb.le i) (hs i) hf_b (fun h => hf0 (Subtype.ext h))
    obtain ⟨eAf⟩ := linearDisjoint_tensor_equiv k₀ K₀ hcalg hld Af₀
    have : Algebra.FormallySmooth k (k ⊗[k₀] Af₀) :=
      Algebra.FormallySmooth.of_equiv (hAf_eq ▸ eAf).symm
    have hsm_Af₀ : Algebra.FormallySmooth k₀ Af₀ := formallySmooth_of_baseChange (k := k)
    have hAf₀_le : Af₀ ≤ R₀ := by
      rintro x ⟨d, ⟨n, rfl⟩, hdx⟩
      have hd_u : UnitIn R₀ (p.2 ^ n) := hfu.pow n
      exact (hd_u.mul_mem_iff).mp (hloc.le hdx)
    have hloc_AfR : LocalizationOf Af₀ R₀ := hloc.mono_left hloc_Af₀.le hAf₀_le
    let := inclusionAlgebra hloc_AfR.le
    have := inclusionAlgebra_tower hloc_AfR.le
    have := hloc_AfR.isLocalization
    have : Algebra.FormallySmooth Af₀ R₀ := Algebra.FormallySmooth.of_isLocalization (localizationUnits hloc_AfR.le)
    exact Algebra.FormallySmooth.comp k₀ Af₀ R₀
  -- Step 6: Shrink (k₀, K₀, ι) to Type 0 via opaque Field instances, invoke hRes0, transport back, lift
  obtain ⟨k₂, _, ⟨ek⟩⟩ := exists_small_field_equiv k₀
  obtain ⟨K₂, _, ⟨eK⟩⟩ := exists_small_field_equiv K₀
  let eι0 : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let : Algebra k₂ K₂ :=
    (eK.toRingHom.comp ((algebraMap k₀ K₀).comp ek.symm.toRingHom)).toAlgebra
  have hcomm_sh : ∀ c : k₀, eK (algebraMap k₀ K₀ c) = algebraMap k₂ K₂ (ek c) := by
    intro c
    change eK (algebraMap k₀ K₀ c) = eK (algebraMap k₀ K₀ (ek.symm (ek c)))
    rw [ek.symm_apply_apply]
  have hchar_sh : CharP k₂ p := by
    constructor
    intro n
    have : (n : k₂) = ek (n : k₀) := (map_natCast ek n).symm
    rw [this, map_eq_zero_iff ek ek.injective]
    exact CharP.cast_eq_zero_iff k₀ p n
  have hperf_sh : PerfectField k₂ := by
    have : PerfectRing k₂ p := by
      constructor
      refine ⟨frobenius_inj _ p, fun a => ?_⟩
      obtain ⟨b, hb⟩ := (PerfectRing.bijective_frobenius (R := k₀) (p := p)).surjective (ek.symm a)
      refine ⟨ek b, ?_⟩
      change (ek b) ^ p = a
      rw [← map_pow, show b ^ p = ek.symm a from hb, ek.apply_symm_apply]
    exact PerfectRing.toPerfectField k₂ p
  have hFact_sh : Fact (ringChar k₂).Prime := ⟨(ringChar.eq k₂ p).symm ▸ hp⟩
  have hNE_fin : Nonempty (Fin (Fintype.card ι)) := ⟨eι0 (Classical.arbitrary ι)⟩
  obtain ⟨hTrBir, hTrMk, hTrSm, hTrRes⟩ := resolving_center_transport ek eK eι0 hcomm_sh A₀ b₀
  obtain ⟨m₂, hm₂, hres₂⟩ := hRes0 _ _ (hTrBir hA₀_bir) (hTrMk hmk₀) (hTrSm hs₀)
  obtain ⟨hm₀, hsupp₀, hsm₀⟩ := hTrRes m₂ hm₂ hres₂
  exact ⟨_, lift_resolving_center k₀ K₀ hcalg hld A b A₀ b₀ hA_eq hb_eq hb₀_le _ hm₀ hsupp₀ hsm₀⟩

end MainDescent
end


-- === BRIDGE GLUE (from Principalization + Supported + test_bridge) ===
section BridgeGlue
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData
open OAI.RingTheory OAI.RingTheory.CommonField OAI.RingTheory.LocalAlgebra
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.IdealSheaf
open OAI.AlgebraicGeometry.Resolution OAI.AlgebraicGeometry.Resolution.Atlas
open OAI.AlgebraicGeometry.Blowup

universe u

private structure ResMarks {X : Scheme.{u}} {k K ι : Type u} [Field k] [Field K] [Algebra k K]
    (D : Realization X k K ι) (I : X.IdealSheafData) (m : ι → Submodule k K) : Prop
    extends IsMarking D.coordRing m where
  eq (i) : (I.ideal (D.chart i)).map (D.coordEquiv i) = ideal (D.coordRing i) (m i)

private lemma resMarks_map_stalk {X : Scheme.{u}} {k K ι : Type u} [Field k] [Field K] [Algebra k K]
    {D : Realization X k K ι} {I : X.IdealSheafData} {m : ι → Submodule k K}
    (hm : ResMarks D I m) {x : X} {i} (hx : x ∈ (D.chart i).1)
    {R : Subalgebra k K} (h : D.coordRing i ≤ R) (g : X.presheaf.stalk x →+* R)
    (comm : ∀ f, (g (X.presheaf.germ _ _ hx f) : K) = D.coordEquiv i f) :
    (stalk I x).map g = ideal R (m i) := by
  have heq : (I.ideal (D.chart i)).map (D.coordEquiv i).toRingHom = ideal (D.coordRing i) (m i) := hm.eq i
  have he : g.comp (X.presheaf.germ _ _ hx).hom =
      (Subalgebra.inclusion h).toRingHom.comp (D.coordEquiv i).toRingHom :=
    RingHom.ext fun f => Subtype.ext (comm f)
  rw [stalk_eq I hx, Ideal.map_map, he, ← Ideal.map_map, heq]
  exact map_ideal h (hm.le i)

private lemma resMarks_unit {X : Scheme.{u}} {k K ι : Type u} [Field k] [Field K] [Algebra k K]
    {D : Realization X k K ι} {I : X.IdealSheafData} {m : ι → Submodule k K}
    (hm : ResMarks D I m) {x : X} {i} (hx : x ∈ (D.chart i).1) :
    UnitSpan (D.localRing x) (m i) ↔ x ∉ I.support := by
  have hle : m i ≤ (D.localRing x).toSubmodule :=
    fun _ h => (D.localization hx).le (hm.le i h)
  rw [← ideal_eq_top hle,
    ← resMarks_map_stalk hm hx (D.localization hx).le (D.stalkEquiv x : _ →+* _) (D.map_germ hx),
    Ideal.map_comap_of_equiv, Ideal.comap_eq_top_iff, stalk_eq_top_iff I]

private lemma resMarks_smoothOff {X : Scheme.{u}} {k K ι : Type u} [Field k] [Field K] [Algebra k K]
    {D : Realization X k K ι} {I : X.IdealSheafData} {m : ι → Submodule k K}
    (hm : ResMarks D I m) [PerfectField k]
    (h : ∀ x : X, x ∉ I.support → IsRegularLocalRing (X.presheaf.stalk x)) (i) :
    Graded.SmoothOff (D.coordRing i) (m i) := by
  intro R _ hr hu
  obtain ⟨x, hx, rfl⟩ := D.exists_point hr
  have := h x ((resMarks_unit hm hx).mp hu)
  have := D.finiteType i
  have := hr.essFiniteType
  exact (regular_iff_formallySmooth k (D.localRing x)).mp (.of_ringEquiv (D.stalkEquiv x))

private lemma bridge_res_of_type0
    (hRes0 : ∀ {k K ι : Type} [Field k] [PerfectField k] [Fact (ringChar k).Prime] [Field K] [Algebra k K] [Finite ι] [Nonempty ι] (A : ι → Subalgebra k K) (a : ι → Submodule k K), OAI.AlgebraicGeometry.Resolution.Atlas.IsBirational A → OAI.AlgebraicGeometry.Resolution.Atlas.IsMarking A a → (∀ i, OAI.AlgebraicGeometry.Resolution.Graded.SmoothOff (A i) (a i)) → ∃ I, OAI.AlgebraicGeometry.Resolution.Atlas.IsMarking A I ∧ ∀ i, OAI.AlgebraicGeometry.Resolution.Graded.Resolves (A i) (a i) (I i))
    (k : Type u) [Field k] [PerfectField k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
    [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sX] :
    Scheme.HasResolution sX := by
  have : Fact (ringChar k).Prime := ⟨by rw [ringChar.eq k p]; exact Fact.out⟩
  have : LocallyOfFinitePresentation sX := inferInstance
  have hdense : Dense (sX.smoothLocus : Set X) := sX.dense_smoothLocus_of_perfectField
  let a : X.IdealSheafData := vanishingIdeal sX.smoothLocus.compl
  have ha_supp : a.support = sX.smoothLocus.compl := by
    ext x; simp [a]
  have ha_ne : a ≠ ⊥ := by
    intro hbot
    have htop : a.support = ⊤ := by simpa [support_eq_top_iff] using hbot
    rw [ha_supp] at htop
    obtain ⟨x, hx⟩ := hdense.nonempty
    have : x ∈ (⊤ : TopologicalSpace.Closeds X) := trivial
    rw [← htop] at this
    exact this hx
  have ha_reg : ∀ x : X, x ∉ a.support → IsRegularLocalRing (X.presheaf.stalk x) := by
    intro x hx
    rw [ha_supp] at hx
    exact (OAI.AlgebraicGeometry.Smooth.mem_smoothLocus_iff_regular sX x).mp (not_not.mp hx)
  have := LocallyOfFiniteType.isLocallyNoetherian sX
  obtain ⟨K, ι, _, _, _, _, ⟨D⟩⟩ := Realization.exists_of_separated sX
  obtain ⟨b, hmk, heq⟩ := D.exists_marking a ha_ne
  have hb' : ResMarks D a b := ⟨hmk, heq⟩
  obtain ⟨m, hmk', hsupp, hsm⟩ :=
    resolving_center_of_type0 @hRes0 D.coordRing b ⟨D.finiteType, D.fractionRing, D.overlap⟩ hmk (resMarks_smoothOff hb' ha_reg)
  obtain ⟨I, hI, heq'⟩ := D.exists_idealSheaf hmk'
  have hm : ResMarks D I m := ⟨hmk', heq'⟩
  obtain ⟨Y, f, hf⟩ := exists_blowup I hI
  have hS : I.support = a.support := by
    ext x
    obtain ⟨i, hx⟩ := D.cover x
    change x ∈ I.support ↔ x ∈ a.support
    rw [← not_iff_not, ← resMarks_unit hm hx, ← resMarks_unit hb' hx]
    exact (hsupp i _ (D.localization hx).le).symm
  have hY : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) := by
    intro y
    obtain ⟨i, hy⟩ := D.cover (f y)
    obtain ⟨R, _, e, pt, _⟩ := D.exists_stalkEquiv_of_blowup hf y hy (hm.ne_zero i) (hm.le i) (hm.eq i)
    have := D.finiteType i
    have := Algebra.FiniteType.isNoetherianRing k (D.coordRing i)
    have := pt.essFiniteType (finitelyGenerated_of_le (hm.le i))
    have := (regular_iff_formallySmooth k R).mpr (hsm i R pt)
    exact .of_ringEquiv e.symm
  have := hf.proper
  have := hf.integral
  have hsmooth : Smooth (CategoryStruct.comp f sX) := OAI.AlgebraicGeometry.Smooth.smooth_of_regular _ hY
  have : IsIso (f ∣_ a.support.compl) := by rw [← hS]; exact hf.iso
  refine ⟨Y, f, hf.integral, hf.proper, hsmooth, ?_⟩
  refine ⟨{
    source := f ⁻¹ᵁ a.support.compl
    target := a.support.compl
    dense_source := by rw [← hS]; exact hf.dense_preimage
    dense_target := by rw [← hS]; exact hf.dense
    iso := asIso (f ∣_ a.support.compl)
  }, ?_⟩
  simp [Scheme.PartialIso.IsOver]

end BridgeGlue


namespace OMA.R_AlgebraicGeometry_resolution_of_singularities_R1

def H1 : Prop := ∀ {k K J : Type} [Field k] [PerfectField k] [Fact (ringChar k).Prime] [Field K] [Algebra k K] [Fintype J] (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K] (P : (J → ℕ) → Submodule k K) (a : Submodule k K), OAI.AlgebraicGeometry.Resolution.Graded.IsGrading A P → OAI.AlgebraicGeometry.Resolution.Graded.FiniteHomogeneousSpan A P a → a ≠ 0 → OAI.AlgebraicGeometry.Resolution.Graded.SmoothOff A a → ∃ I : Submodule k K, OAI.AlgebraicGeometry.Resolution.Graded.FiniteHomogeneousSpan A P I ∧ I ≠ 0 ∧ OAI.AlgebraicGeometry.Resolution.Graded.Resolves A a I

def H2 : Prop := (∀ {k K J : Type} [Field k] [PerfectField k] [Fact (ringChar k).Prime] [Field K] [Algebra k K] [Fintype J] (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K] (P : (J → ℕ) → Submodule k K) (a : Submodule k K), OAI.AlgebraicGeometry.Resolution.Graded.IsGrading A P → OAI.AlgebraicGeometry.Resolution.Graded.FiniteHomogeneousSpan A P a → a ≠ 0 → OAI.AlgebraicGeometry.Resolution.Graded.SmoothOff A a → ∃ I : Submodule k K, OAI.AlgebraicGeometry.Resolution.Graded.FiniteHomogeneousSpan A P I ∧ I ≠ 0 ∧ OAI.AlgebraicGeometry.Resolution.Graded.Resolves A a I) → ∀ {k K ι : Type} [Field k] [PerfectField k] [Fact (ringChar k).Prime] [Field K] [Algebra k K] [Finite ι] [Nonempty ι] (A : ι → Subalgebra k K) (a : ι → Submodule k K), OAI.AlgebraicGeometry.Resolution.Atlas.IsBirational A → OAI.AlgebraicGeometry.Resolution.Atlas.IsMarking A a → (∀ i, OAI.AlgebraicGeometry.Resolution.Graded.SmoothOff (A i) (a i)) → ∃ I, OAI.AlgebraicGeometry.Resolution.Atlas.IsMarking A I ∧ ∀ i, OAI.AlgebraicGeometry.Resolution.Graded.Resolves (A i) (a i) (I i)

theorem main : H1 → H2 → type_of% @AlgebraicGeometry.resolution_of_singularities :=
  fun h1 h2 => @bridge_res_of_type0 (h2 h1)

end OMA.R_AlgebraicGeometry_resolution_of_singularities_R1
