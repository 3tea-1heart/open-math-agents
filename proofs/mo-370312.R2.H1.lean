import OMAReductions.R_mo_370312_R2
import Mathlib

/-!
# Tangent images span at a smooth fiber

Credit: @PythonProgrammer77.
Represent a base covector by ds and use formal smoothness to send s
to a uniformizer modulo its square on a power series disc. If ds dies
at every closed point of the fiber, the pulled-back function is in
the square of the maximal ideal at every such point. Properness gives
a specialization from the generic fiber of the disc to the closed one.
Near that specialization the uniformizer is nonzero and cuts out a
smooth scheme, so its linear term cannot vanish. This contradicts
the square containment.
-/


/-!
Classes modulo the maximal ideal of a module, and exact representatives of
cotangent vectors over a rational point.
-/
namespace Joint
open IsLocalRing TensorProduct KaehlerDifferential
open scoped TensorProduct
variable {S M : Type} [CommRing S] [IsLocalRing S] [AddCommGroup M] [Module S M]

lemma tensor_zero (w : M) : (1 : ResidueField S) ⊗ₜ[S] w = 0 ↔
    w ∈ maximalIdeal S • (⊤ : Submodule S M) := by
  let e := TensorProduct.quotTensorEquivQuotSMul M (maximalIdeal S)
  change (1 : S ⧸ maximalIdeal S) ⊗ₜ[S] w = 0 ↔ _
  rw [← e.injective.eq_iff, map_zero,TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  exact Submodule.Quotient.mk_eq_zero _

lemma tensor_congr (x r : S)
    (h : x-r ∈ maximalIdeal S) (w : M) :
    (1 : ResidueField S) ⊗ₜ[S] (x • w) = (1 : ResidueField S) ⊗ₜ[S] (r • w) := by
  rw [← sub_eq_zero,← tmul_sub,← sub_smul,tensor_zero]
  exact Submodule.smul_mem_smul h (Submodule.mem_top)

lemma exact_germ (R : Type) [CommRing R] [Algebra R S]
    (hs : Function.Surjective ((residue S).comp (algebraMap R S)))
    (w : Ω[S⁄R]) :
    ∃ s ∈ maximalIdeal S,
      (1 : ResidueField S) ⊗ₜ[S] w = (1 : ResidueField S) ⊗ₜ[S] (D R S s) := by
  have hw : w ∈ Submodule.span S (Set.range (D R S)) := by
    rw [span_range_derivation]; exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s,rfl⟩ := hx
    obtain ⟨r,hr⟩ := hs (residue S s)
    refine ⟨s - algebraMap R S r,?_,?_⟩
    · rw [← residue_eq_zero_iff,map_sub,sub_eq_zero]
      exact hr.symm
    rw [map_sub,Derivation.map_algebraMap,sub_zero]
  | zero => exact ⟨0,Ideal.zero_mem _,by rw [map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,h1⟩ := hx
    obtain ⟨b,hb,h2⟩ := hy
    exact ⟨a+b,Ideal.add_mem _ ha hb,by rw [map_add,tmul_add,tmul_add,h1,h2]⟩
  | smul x w _ hw =>
    obtain ⟨a,ha,h1⟩ := hw
    obtain ⟨r,hr⟩ := hs (residue S x)
    have h : x - algebraMap R S r ∈ maximalIdeal S := by
      rw [← residue_eq_zero_iff,map_sub,sub_eq_zero]
      exact hr.symm
    refine ⟨algebraMap R S r*a,Ideal.mul_mem_left _ _ ha,?_⟩
    rw [Derivation.leibniz,Derivation.map_algebraMap,smul_zero,add_zero,tensor_congr _ _ h]
    rw [tmul_smul,tmul_smul,h1]
end Joint


namespace Joint
open IsLocalRing TensorProduct KaehlerDifferential
open scoped TensorProduct
variable {L : Type} [CommRing L] [IsLocalRing L]

lemma conormal_mem {I : Ideal L} (hi : I ≤ maximalIdeal L) (a : I)
    (ha : I.toCotangent a ∈ maximalIdeal L • (⊤ : Submodule L I.Cotangent)) :
    a.val ∈ maximalIdeal L * I := by
  have aux (z : I.Cotangent) (hz : z ∈ maximalIdeal L • (⊤ : Submodule L I.Cotangent)) :
      ∃ b : I, b.val ∈ maximalIdeal L * I ∧ I.toCotangent b = z := by
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro r hr m _
      obtain ⟨b,rfl⟩ := I.toCotangent_surjective m
      exact ⟨r • b,Ideal.mul_mem_mul hr b.property,map_smul _ _ _⟩
    · intro x y hx hy
      obtain ⟨b,hb,rfl⟩ := hx
      obtain ⟨c,hc,rfl⟩ := hy
      exact ⟨b+c, Ideal.add_mem _ hb hc,map_add _ _ _⟩
  obtain ⟨b,hb,he⟩ := aux _ ha
  have h : b.val - a.val ∈ I^2 := I.toCotangent_eq.mp he
  rw [pow_two] at h
  have hh : b.val - a.val ∈ maximalIdeal L * I := (mul_le_mul_left hi I) h
  simpa using (maximalIdeal L * I).sub_mem hb hh

lemma conormal_test (R C : Type) [CommRing R] [CommRing C] [Algebra R L]
    [Algebra L C] [Algebra R C] [IsScalarTower R L C]
    [Algebra.FormallySmooth R C] (hs : Function.Surjective (algebraMap L C))
    (hi : RingHom.ker (algebraMap L C) ≤ maximalIdeal L)
    (a : L) (ha : a ∈ RingHom.ker (algebraMap L C))
    (hz : D R L a ∈ maximalIdeal L • (⊤ : Submodule L Ω[L⁄R])) :
    a ∈ maximalIdeal L * RingHom.ker (algebraMap L C) := by
  let f := IsScalarTower.toAlgHom R L C
  have surj : Function.Surjective f.kerSquareLift :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ hs
  have sqz : RingHom.ker f.kerSquareLift.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  obtain ⟨l,hl⟩ := (retractionKerCotangentToTensorEquivSection (R := R) hs).symm
    ⟨_,Algebra.FormallySmooth.comp_liftOfSurjective (AlgHom.id R C)
      f.kerSquareLift surj ⟨2,sqz⟩⟩
  refine conormal_mem hi ⟨a,ha⟩ ?_
  have he := LinearMap.congr_fun hl ((RingHom.ker (algebraMap L C)).toCotangent ⟨a,ha⟩)
  rw [LinearMap.id_apply, LinearMap.comp_apply,kerCotangentToTensor_toCotangent] at he
  rw [← he]
  change l ((1:C) ⊗ₜ[L] D R L a) ∈ _
  generalize D R L a = w at *
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro r hr m _
    rw [tmul_smul,map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro x y hx hy
    rw [tmul_add,map_add]
    exact Submodule.add_mem _ hx hy

lemma generator_not_mem {t : L} (ht : t ≠ 0) :
    t ∉ maximalIdeal L * Ideal.span {t} := by
  rw [Ideal.mem_mul_span_singleton]
  rintro ⟨r,hr,he⟩
  have hu : IsUnit (1-r) := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits r hr
  apply ht
  apply hu.mul_left_cancel
  rw [mul_zero,sub_mul,one_mul,he,sub_self]
end Joint

namespace Joint
open IsLocalRing KaehlerDifferential TensorProduct
open scoped TensorProduct
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [IsLocalRing S] [IsLocalRing T]

lemma differential_square [Algebra R S] {s : S} (hs : s ∈ maximalIdeal S ^ 2) :
    D R S s ∈ maximalIdeal S • (⊤ : Submodule S Ω[S⁄R]) := by
  rw [pow_two] at hs
  refine Submodule.smul_induction_on hs ?_ ?_
  · intro a ha b hb
    rw [smul_eq_mul,Derivation.leibniz]
    exact Submodule.add_mem _ (Submodule.smul_mem_smul ha Submodule.mem_top)
      (Submodule.smul_mem_smul hb Submodule.mem_top)
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

lemma reduce_differential [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [IsLocalHom (algebraMap S T)]
    {w v : Ω[S⁄R]} (he : (1 : ResidueField S) ⊗ₜ[S] w = (1 : ResidueField S) ⊗ₜ[S] v) :
    (1 : ResidueField T) ⊗ₜ[T] KaehlerDifferential.map R R S T w =
    (1 : ResidueField T) ⊗ₜ[T] KaehlerDifferential.map R R S T v := by
  rw [← sub_eq_zero,← tmul_sub,tensor_zero] at he
  rw [← sub_eq_zero,← tmul_sub,← map_sub,tensor_zero]
  generalize w - v = u at *
  refine Submodule.smul_induction_on he ?_ ?_
  · intro r hr m _
    rw [map_smul,← IsScalarTower.algebraMap_smul T r]
    have hmem : algebraMap S T r ∈ maximalIdeal T := by
      rw [mem_maximalIdeal,mem_nonunits_iff,isUnit_map_iff]
      exact hr
    exact Submodule.smul_mem_smul hmem
      Submodule.mem_top
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

lemma square_of_vanishing (R : Type) [CommRing R] [Algebra R S]
    [Algebra.FormallySmooth R (ResidueField S)] {s : S}
    (hs : s ∈ maximalIdeal S)
    (hz : (1 : ResidueField S) ⊗ₜ[S] D R S s = 0) : s ∈ maximalIdeal S ^ 2 := by
  have hk : RingHom.ker (algebraMap S (ResidueField S)) = maximalIdeal S := by
    ext a
    exact (RingHom.mem_ker).trans (residue_eq_zero_iff a)
  have ht := conormal_test R (ResidueField S) IsLocalRing.residue_surjective
    hk.le s (hk.ge hs) ((tensor_zero _).mp hz)
  rwa [hk,← pow_two] at ht

lemma transverse (K : Type) [CommRing K] [Algebra K S] {t : S}
    (ht : t ≠ 0) (hm : t ∈ maximalIdeal S)
    [Algebra.FormallySmooth K (S ⧸ Ideal.span {t})] :
    t ∉ maximalIdeal S ^ 2 := by
  intro hs
  let I := Ideal.span {t}
  have hk : RingHom.ker (algebraMap S (S ⧸ I)) = I := Ideal.mk_ker
  have hi : I ≤ maximalIdeal S := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  have hw := conormal_test K (S ⧸ I) Ideal.Quotient.mk_surjective (hk.le.trans hi)
    t (hk.ge (Ideal.subset_span (Set.mem_singleton _))) (differential_square hs)
  rw [hk] at hw
  exact generator_not_mem ht hw
end Joint

namespace Joint
open IsLocalRing TensorProduct KaehlerDifferential PowerSeries
open scoped TensorProduct
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing S]

lemma direction {s : S} (hs : (1 : ResidueField S) ⊗ₜ[S] D R S s ≠ 0) :
    ∃ v : Ω[S⁄R] →ₗ[S] ResidueField S, v (D R S s) = 1 := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one (ResidueField S) hs
  exact ⟨(l.restrictScalars S).comp (TensorProduct.mk S _ _ 1),hl⟩

noncomputable def taylor_one (v : Ω[S⁄R] →ₗ[S] ResidueField S) :
    S →ₐ[R] ((PowerSeries (ResidueField S)) ⧸ Ideal.span {(X : (PowerSeries (ResidueField S)))^2}) :=
  let I : Ideal (PowerSeries (ResidueField S)) := Ideal.span {X^2}
  let q := Ideal.Quotient.mk I
  let τ := q X
  let c := q.comp C
  let val := c.comp (residue S)
  let coeff := fun x => c (v (D R S x))
  have ht : τ^2 = 0 := by
    rw [show τ = q X from rfl,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  { toFun x := val x + coeff x * τ
    map_zero' := by simp [coeff]
    map_add' := by intro x y; simp only [coeff,map_add]; ring
    map_one' := by simp [coeff]
    map_mul' := by
      intro x y
      have he : coeff (x*y) = val x * coeff y + val y * coeff x := by
        simp only [coeff,Derivation.leibniz,map_add,map_smul,Algebra.smul_def,map_mul]
        rfl
      rw [map_mul,he]
      linear_combination -(coeff x * coeff y)*ht
    commutes' := by
      intro r
      simp only [coeff,Derivation.map_algebraMap,map_zero,zero_mul,add_zero]
      rw [IsScalarTower.algebraMap_apply R (PowerSeries (ResidueField S)) ((PowerSeries (ResidueField S)) ⧸ I) r,PowerSeries.algebraMap_apply]
      rfl }

lemma complete_square {A : Type} [CommRing A] (I : Ideal A) [IsAdicComplete I A] :
    IsAdicComplete (I^2) A where
  haus' x hx := by
    apply IsHausdorff.haus (inferInstance : IsHausdorff I A) x
    intro n
    have h := hx n
    rw [← pow_mul] at h
    exact h.mono (Submodule.smul_mono (Ideal.pow_le_pow_right (by omega)) le_rfl)
  prec' f hf := by
    obtain ⟨y,hy⟩ := IsPrecomplete.prec' (I := I) f (fun {m n} h => by
      have he := hf h
      rw [← pow_mul] at he
      exact he.mono (Submodule.smul_mono (Ideal.pow_le_pow_right (by omega)) le_rfl))
    refine ⟨y,fun n => ?_⟩
    refine (hf (show n ≤ 2*n by omega)).trans ?_
    rw [← pow_mul]
    exact hy (2*n)

lemma formal_arc [Algebra.FormallySmooth R S] {s : S} (hm : s ∈ maximalIdeal S)
    (hs : (1 : ResidueField S) ⊗ₜ[S] D R S s ≠ 0) :
    ∃ g : S →ₐ[R] PowerSeries (ResidueField S),
      (constantCoeff.comp g.toRingHom = residue S) ∧
      g s - X ∈ (maximalIdeal (PowerSeries (ResidueField S)))^2 := by
  obtain ⟨v,hv⟩ := direction hs
  let I : Ideal (PowerSeries (ResidueField S)) := Ideal.span {X}
  let J : Ideal (PowerSeries (ResidueField S)) := Ideal.span {X^2}
  have hj : J = I^2 := (Ideal.span_singleton_pow _ _).symm
  have : IsAdicComplete J (PowerSeries (ResidueField S)) := by
    rw [hj]
    exact complete_square I
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (I := J)
    (taylor_one v)
  have he (x : S) : g x - (C (residue S x) + C (v (D R S x)) * X) ∈ J := by
    apply Ideal.Quotient.eq.mp
    rw [map_add,map_mul]
    exact AlgHom.congr_fun hg x
  refine ⟨g,?_,?_⟩
  · apply RingHom.ext
    intro x
    have hh : g x - (C (residue S x) + C (v (D R S x)) * X) ∈ I :=
      (hj.le.trans (Ideal.pow_le_self (by decide))) (he x)
    rw [Ideal.mem_span_singleton, X_dvd_iff] at hh
    simpa [RingHom.comp_apply, sub_eq_zero] using hh
  have h := he s
  rw [(residue_eq_zero_iff s).mpr hm,hv,map_one,map_zero,one_mul,zero_add,hj] at h
  rw [maximalIdeal_eq_span_X]
  exact h
end Joint

namespace Joint
open IsLocalRing TensorProduct KaehlerDifferential
open scoped TensorProduct
variable {R S T L : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing L]
  [IsLocalRing S] [IsLocalRing T] [IsLocalRing L]

lemma local_square (j : S →+* T) [IsLocalHom j] {s : S}
    (hs : s ∈ maximalIdeal S ^ 2) : j s ∈ maximalIdeal T ^ 2 := by
  have h : (maximalIdeal S ^ 2).map j ≤ maximalIdeal T ^ 2 := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (map_maximalIdeal_le j) _
  exact h (Ideal.mem_map_of_mem j hs)

lemma cotangent_baseChange [Algebra S T] [IsLocalHom (algebraMap S T)]
    {M : Type} [AddCommGroup M] [Module S M] {w : M}
    (h : (1 : ResidueField S) ⊗ₜ[S] w = 0) :
    (1 : ResidueField T) ⊗ₜ[T] ((1 : T) ⊗ₜ[S] w) = 0 := by
  rw [tensor_zero] at h ⊢
  refine Submodule.smul_induction_on h ?_ ?_
  · intro r hr m _
    rw [tmul_smul,← IsScalarTower.algebraMap_smul T r]
    exact Submodule.smul_mem_smul (map_nonunit (algebraMap S T) _ hr) Submodule.mem_top
  · intro x y hx hy
    rw [tmul_add]
    exact Submodule.add_mem _ hx hy

lemma killed_square [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [IsLocalHom (algebraMap S T)] [Algebra.FormallySmooth R (ResidueField T)]
    {w : Ω[S⁄R]} {s : S} (hs : s ∈ maximalIdeal S)
    (he : (1 : ResidueField S) ⊗ₜ[S] w = (1 : ResidueField S) ⊗ₜ[S] D R S s)
    (hz : (1 : ResidueField T) ⊗ₜ[T] KaehlerDifferential.map R R S T w = 0) :
    algebraMap S T s ∈ maximalIdeal T ^ 2 := by
  rw [reduce_differential he, map_D] at hz
  exact square_of_vanishing R (map_nonunit (algebraMap S T) s hs) hz

lemma special_parameter {K : Type} [Field K] [Algebra K L]
    (d : PowerSeries K →+* L) [IsLocalHom d] (ht : d PowerSeries.X ≠ 0)
    [Algebra.FormallySmooth K (L ⧸ Ideal.span {d PowerSeries.X})]
    {s : PowerSeries K} (he : s - PowerSeries.X ∈ maximalIdeal (PowerSeries K)^2) :
    d s ∉ maximalIdeal L ^ 2 := by
  have hh := local_square d he
  rw [map_sub] at hh
  have hx : PowerSeries.X ∈ maximalIdeal (PowerSeries K) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.subset_span (Set.mem_singleton _)
  intro h
  exact transverse K ht (map_nonunit d _ hx) (by simpa using (maximalIdeal L ^ 2).sub_mem h hh)
end Joint

namespace Joint
open IsLocalRing
variable {K B : Type} [Field K] [CommRing B]

lemma smooth_local_fiber [Algebra K B] (M : Submonoid B) (L : Type) [CommRing L]
    [Algebra B L] [Algebra K L] [IsScalarTower K B L]
    [IsLocalization M L] (b : B) [Algebra.FormallySmooth K (B ⧸ Ideal.span {b})] :
    Algebra.FormallySmooth K (L ⧸ Ideal.span {algebraMap B L b}) := by
  let I : Ideal B := Ideal.span {b}
  have eq : Ideal.span {algebraMap B L b} = I.map (algebraMap B L) := by
    simp [I,Ideal.map_span]
  rw [eq]
  let C := B ⧸ I
  let T := L ⧸ I.map (algebraMap B L)
  have : Algebra.FormallySmooth C T :=
    Algebra.FormallySmooth.of_isLocalization (Algebra.algebraMapSubmonoid C M)
  have : IsScalarTower K C T := IsScalarTower.of_algebraMap_eq (fun r => by
    rw [IsScalarTower.algebraMap_apply K B C,IsScalarTower.algebraMap_apply K L T,
      IsScalarTower.algebraMap_apply K B L]
    rfl)
  exact Algebra.FormallySmooth.comp K C T

lemma nonzero_on_localization (b : B) (q m : Ideal B) [q.IsPrime] [m.IsPrime]
    (hqm : q ≤ m) (hb : b ∉ q) :
    algebraMap B (Localization.AtPrime m) b ≠ 0 := by
  intro he
  obtain ⟨r,hr⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ _).mp he
  exact (show (r : B) ∉ m from r.property) (hqm
    ((show q.IsPrime by infer_instance).mem_or_mem (hr ▸ q.zero_mem) |>.resolve_right hb))

lemma transverse_on_chart [Algebra K B] (d : PowerSeries K →+* B)
    (m q : Ideal B) [q.IsPrime] [m.IsPrime] (hqm : q ≤ m)
    (hq : d PowerSeries.X ∉ q) (hm : d PowerSeries.X ∈ m)
    [Algebra.FormallySmooth K (B ⧸ Ideal.span {d PowerSeries.X})]
    {a : PowerSeries K} (ha : a - PowerSeries.X ∈ maximalIdeal (PowerSeries K)^2) :
    algebraMap B (Localization.AtPrime m) (d a) ∉ maximalIdeal (Localization.AtPrime m)^2 := by
  let L := Localization.AtPrime m
  let i := algebraMap B L
  have hl : IsLocalHom (i.comp d) := by
    refine ⟨fun x hx => ?_⟩
    by_contra hn
    have h : x ∈ maximalIdeal (PowerSeries K) := hn
    rw [PowerSeries.maximalIdeal_eq_span_X,Ideal.mem_span_singleton] at h
    obtain ⟨t,rfl⟩ := h
    have h0 : i (d PowerSeries.X) ∈ maximalIdeal L :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff L m _).mpr hm
    exact h0 (isUnit_of_mul_isUnit_left (by rw [← map_mul];exact hx :
      IsUnit ((i.comp d) PowerSeries.X * (i.comp d) t)))
  have := smooth_local_fiber (K := K) m.primeCompl L (d PowerSeries.X)
  exact special_parameter (K := K) (i.comp d) (nonzero_on_localization _ q m hqm hq) ha
end Joint

namespace Joint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing

lemma quotient_push {A B C D : CommRingCat.{0}} (f : A ⟶ B) (g : A ⟶ C)
    (i : B ⟶ D) (j : C ⟶ D) (he : f ≫ i = g ≫ j)
    (hg : Function.Surjective g.hom) (hi : Function.Surjective i.hom)
    (hk : RingHom.ker i.hom ≤ (RingHom.ker g.hom).map f.hom) :
    IsPushout f g i j := by
  refine IsPushout.mk' he ?_ ?_
  · intro T a b h _
    ext x
    obtain ⟨y,rfl⟩ := hi x
    exact ConcreteCategory.congr_hom h y
  intro T a b h
  have hn : RingHom.ker i.hom ≤ RingHom.ker a.hom := by
    refine hk.trans (Ideal.map_le_iff_le_comap.mpr ?_)
    intro x hx
    change a.hom (f.hom x) = 0
    rw [show a.hom (f.hom x) = b.hom (g.hom x) from ConcreteCategory.congr_hom h x,
      RingHom.mem_ker.mp hx,map_zero]
  let l := RingHom.liftOfSurjective i.hom hi ⟨a.hom,hn⟩
  have hl : i ≫ CommRingCat.ofHom l = a := by
    ext x
    exact RingHom.liftOfSurjective_comp_apply _ _ _ _
  refine ⟨CommRingCat.ofHom l,hl,?_⟩
  ext x
  obtain ⟨y,rfl⟩ := hg x
  have h' : g ≫ j ≫ CommRingCat.ofHom l = g ≫ b := by rw [← Category.assoc,← he,Category.assoc,hl,h]
  exact ConcreteCategory.congr_hom h' y

lemma series_square {K B : Type} [Field K] [CommRing B] [Algebra K B]
    (d : PowerSeries K →+* B) (hd : d.comp PowerSeries.C = algebraMap K B) :
    let I := Ideal.span {d PowerSeries.X}
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
      (Spec.map (CommRingCat.ofHom (algebraMap K (B ⧸ I))))
      (Spec.map (CommRingCat.ofHom d)) (Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff)) := by
  intro I
  apply isPullback_SpecMap_of_isPushout
  apply quotient_push
  · ext x
    change Ideal.Quotient.mk I (d x) = algebraMap K (B ⧸ I) (PowerSeries.constantCoeff x)
    rw [IsScalarTower.algebraMap_apply K B (B ⧸ I), ← hd, RingHom.comp_apply]
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    have h : PowerSeries.X ∣ x - PowerSeries.C (PowerSeries.constantCoeff x) :=
      PowerSeries.X_dvd_iff.mpr (by simp)
    exact Ideal.mem_span_singleton.mpr (map_dvd d h)
  · exact fun x => ⟨PowerSeries.C x, by exact PowerSeries.constantCoeff_C _⟩
  · exact Ideal.Quotient.mk_surjective
  · change RingHom.ker (Ideal.Quotient.mk I) ≤
      (RingHom.ker (PowerSeries.constantCoeff (R := K))).map d
    rw [Ideal.mk_ker]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_map_of_mem d (RingHom.mem_ker.mpr PowerSeries.constantCoeff_X)))
end Joint

namespace Joint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
variable {X Y U V D K : Scheme.{0}}

lemma chart_fiber (f : X ⟶ Y) (a : D ⟶ Y) (g : K ⟶ D)
    (u : U ⟶ pullback f a) [IsOpenImmersion u]
    (v : V ⟶ U) (j : V ⟶ K) (h : IsPullback v j (u ≫ pullback.snd f a) g)
    (sm : Smooth (pullback.snd f (g ≫ a))) (ft : LocallyOfFiniteType (g ≫ a)) :
    Smooth j ∧ LocallyOfFiniteType (v ≫ u ≫ pullback.fst f a) := by
  let q := pullback.snd f a
  let e := pullback.lift (v ≫ u) j (show (v ≫ u) ≫ q = j ≫ g by
    rw [Category.assoc];exact h.w)
  have h1 : e ≫ pullback.fst q g = v ≫ u := pullback.lift_fst _ _ _
  have h2 : e ≫ pullback.snd q g = j := pullback.lift_snd _ _ _
  have hh : IsPullback e v (pullback.fst q g) u := by
    apply IsPullback.of_right _ h1 (IsPullback.of_hasPullback q g).flip
    rw [h2]
    exact h.flip
  have : IsOpenImmersion e := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) hh.flip inferInstance
  have he := (IsPullback.of_hasPullback q g).paste_horiz (IsPullback.of_hasPullback f a)
  constructor
  · rw [← h2,← he.isoPullback_hom_snd]
    infer_instance
  · rw [← Category.assoc,← h1,Category.assoc,← he.isoPullback_hom_fst]
    infer_instance

lemma fiber_input (f : X ⟶ Y) (a : D ⟶ Y) (y : Y) (g : Spec (Y.residueField y) ⟶ D)
    (e : g ≫ a = Y.fromSpecResidueField y)
    (u : U ⟶ pullback f a) [IsOpenImmersion u] (v : V ⟶ U)
    (j : V ⟶ Spec (Y.residueField y)) (h : IsPullback v j (u ≫ pullback.snd f a) g)
    (sm : Smooth (f.fiberToSpecResidueField y)) (hy : IsClosed {y}) :
    Smooth j ∧ LocallyOfFiniteType (v ≫ u ≫ pullback.fst f a) := by
  refine chart_fiber f a g u v j h ?_ ?_ <;> rw [e]
  · exact sm
  · have := isClosed_singleton_iff_isClosedImmersion.mp hy
    infer_instance
end Joint

namespace Joint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

lemma reach {P : Scheme.{0}} {D : Type} [CommRing D] [IsDomain D] [IsLocalRing D]
    (g : P ⟶ Spec (.of D)) [UniversallyClosed g] [AlgebraicGeometry.Surjective g]
    (t : D) (ht : t ≠ 0) (hm : t ∈ maximalIdeal D) :
    ∃ (B : CommRingCat.{0}) (i : Spec B ⟶ P) (d : D →+* B) (q m : Ideal B),
      IsOpenImmersion i ∧ i ≫ g = Spec.map (CommRingCat.ofHom d) ∧
      q.IsPrime ∧ m.IsMaximal ∧ q ≤ m ∧ d t ∉ q ∧ d t ∈ m := by
  let η : PrimeSpectrum D := ⟨⊥,Ideal.isPrime_bot⟩
  obtain ⟨x,hx⟩ := g.surjective η
  have h : (closedPoint D : ↥(Spec (.of D))) ∈ closure {g x} := by
    exact specializes_iff_mem_closure.mp (specializes_closedPoint (R := D) (g x))
  obtain ⟨y,hy,hgy⟩ := (specializingMap_iff_closure_singleton_subset.mp
    g.isClosedMap.specializingMap) x h
  rw [← specializes_iff_mem_closure] at hy
  obtain ⟨B,i,hi,p,hp⟩ : ∃ (B : CommRingCat.{0}) (i : Spec B ⟶ P),
      IsOpenImmersion i ∧ ∃ p, i p = y :=
    ⟨_,P.affineCover.f (P.affineCover.idx y),inferInstanceAs (IsOpenImmersion (P.affineCover.f (P.affineCover.idx y))),P.affineCover.covers y⟩
  have hr := i.isOpenEmbedding.isOpen_range
  obtain ⟨r,hrx⟩ := hr.stableUnderGeneralization hy (show y ∈ Set.range i from ⟨p,hp⟩)
  have hsp : r ⤳ p := i.isOpenEmbedding.isEmbedding.isInducing.specializes_iff.mp
    (by rw [hrx,hp];exact hy)
  let d := Spec.preimage (i ≫ g)
  have hd : i ≫ g = Spec.map d := (Spec.map_preimage _).symm
  obtain ⟨m,hM,hle⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  refine ⟨B,i,d.hom,r.asIdeal,m,hi,hd,r.isPrime,hM,
    (show r.asIdeal ≤ p.asIdeal from (PrimeSpectrum.le_iff_specializes r p).mpr hsp).trans hle,?_,hle ?_⟩
  · change t ∉ ((Spec.map d) r).asIdeal
    rw [← hd,Scheme.Hom.comp_apply,hrx,hx]
    exact ht
  · change t ∈ ((Spec.map d) p).asIdeal
    rw [← hd,Scheme.Hom.comp_apply,hp,hgy]
    exact hm
end Joint

namespace Joint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
variable {X Y : Scheme.{0}}

lemma closed_image [JacobsonSpace X] (B : CommRingCat.{0}) (a : Spec B ⟶ X)
    (m : Ideal B) [m.IsMaximal] (I : Ideal B) (hi : I ≤ m)
    (hft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ a)) :
    let L := Localization.AtPrime m
    IsClosed { (Spec.map (CommRingCat.ofHom (algebraMap B L)) ≫ a) (closedPoint L) } := by
  intro L
  let p : PrimeSpectrum B := ⟨m,inferInstance⟩
  have he : Spec.map (CommRingCat.ofHom (algebraMap B L)) (closedPoint L) = p :=
    PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal L m)
  have hr : p ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
    exact hi
  obtain ⟨v,hv⟩ := hr
  have hv' : IsClosed {v} := by
    apply preimage_closedPoints_subset
      (PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective)
      (PrimeSpectrum.continuous_comap (Ideal.Quotient.mk I))
    change IsClosed {PrimeSpectrum.comap (Ideal.Quotient.mk I) v}
    rw [hv]
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mpr (by exact inferInstanceAs m.IsMaximal)
  erw [Scheme.Hom.comp_apply, he,← hv]
  exact (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ a).closePoints_subset_preimage_closedPoints
    (show v ∈ closedPoints _ from hv')

lemma stalk_eq {y z : Y} (h : y = z) (h' : y = z) :
    (Y.presheaf.stalkCongr (show Inseparable y z by rw [h])).hom =
      eqToHom (congrArg Y.presheaf.stalk h') := by
  subst z
  simp

lemma arc_test (f : X ⟶ Y) (y : Y) (s : Y.presheaf.stalk y)
    (kill : ∀ z : X, IsClosed {z} → ∀ h : y = f z,
      (eqToHom (congrArg Y.presheaf.stalk h) ≫ f.stalkMap z).hom s ∈
        maximalIdeal (X.presheaf.stalk z) ^ 2)
    {L : Type} [CommRing L] [IsLocalRing L]
    (u : Spec (.of L) ⟶ X) (hc : IsClosed {u (closedPoint L)})
    (l : Y.presheaf.stalk y ⟶ CommRingCat.of L) [IsLocalHom l.hom]
    (he : u ≫ f = Spec.map l ≫ Y.fromSpecStalk y) :
    l.hom s ∈ maximalIdeal L^2 := by
  let p := SpecToEquivOfLocalRing Y (CommRingCat.of L)
  have hp : (⟨y,l,inferInstance⟩ : Σ y, { f : Y.presheaf.stalk y ⟶ CommRingCat.of L //
      IsLocalHom f.hom }) = p (u ≫ f) := p.symm_apply_eq.mp he.symm
  obtain ⟨h,h'⟩ := SpecToEquivOfLocalRing_eq_iff.mp hp
  let z := u (closedPoint L)
  change y = f z at h
  change l = _ ≫ Scheme.stalkClosedPointTo (u ≫ f) at h'
  erw [Scheme.stalkClosedPointTo_comp,stalk_eq h h,← Category.assoc] at h'
  rw [h']
  exact local_square (Scheme.stalkClosedPointTo u).hom (kill z hc h)
end Joint

namespace Joint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
variable {X Y : Scheme.{0}}

lemma at_parameter {K B : Type} [Field K] [CommRing B] (d : PowerSeries K →+* B)
    (m : Ideal B) [m.IsPrime] (hm : d PowerSeries.X ∈ m) :
    IsLocalHom ((algebraMap B (Localization.AtPrime m)).comp d) := by
  let L := Localization.AtPrime m
  let i := algebraMap B L
  refine ⟨fun x hx => ?_⟩
  by_contra hn
  have h : x ∈ maximalIdeal (PowerSeries K) := hn
  rw [PowerSeries.maximalIdeal_eq_span_X,Ideal.mem_span_singleton] at h
  obtain ⟨t,rfl⟩ := h
  have h0 : i (d PowerSeries.X) ∈ maximalIdeal L :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L m _).mpr hm
  exact h0 (isUnit_of_mul_isUnit_left (by rw [← map_mul];exact hx :
    IsUnit ((i.comp d) PowerSeries.X * (i.comp d) t)))

set_option maxHeartbeats 1600000 in
lemma survives (f : X ⟶ Y) [AlgebraicGeometry.Surjective f] [UniversallyClosed f]
    [JacobsonSpace X] (y : Y) (hy : IsClosed {y}) (sm : Smooth (f.fiberToSpecResidueField y))
    (s : Y.presheaf.stalk y)
    (kill : ∀ z : X, IsClosed {z} → ∀ h : y = f z,
      (eqToHom (congrArg Y.presheaf.stalk h) ≫ f.stalkMap z).hom s ∈
        maximalIdeal (X.presheaf.stalk z) ^ 2)
    (g : Y.presheaf.stalk y →+* PowerSeries (ResidueField (Y.presheaf.stalk y)))
    (hg : PowerSeries.constantCoeff.comp g = residue _)
    (he : g s - PowerSeries.X ∈ maximalIdeal (PowerSeries (ResidueField (Y.presheaf.stalk y)))^2) :
    False := by
  let K := ResidueField (Y.presheaf.stalk y)
  let D := PowerSeries K
  have hl : IsLocalHom g := by
    refine ⟨fun x hx => isUnit_of_map_unit (residue _) x ?_⟩
    rw [← hg]
    exact hx.map PowerSeries.constantCoeff
  let a : Spec (.of D) ⟶ Y := Spec.map (CommRingCat.ofHom g) ≫ Y.fromSpecStalk y
  let c : Spec (Y.residueField y) ⟶ Spec (.of D) :=
    Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := K)))
  have h0 : c ≫ a = Y.fromSpecResidueField y := by
    dsimp only [a,c,Scheme.fromSpecResidueField]
    erw [← Spec.map_comp_assoc]
    exact congrArg (fun t => Spec.map t ≫ Y.fromSpecStalk y) (CommRingCat.hom_ext hg)
  have ht : (PowerSeries.X : D) ∈ maximalIdeal D := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨B,u,d,q,m,hu,hd,hqp,hmm,hqm,hq,hm⟩ :=
    reach (pullback.snd f a) PowerSeries.X PowerSeries.X_ne_zero ht
  let : Algebra K B := (d.comp PowerSeries.C).toAlgebra
  let I := Ideal.span {d PowerSeries.X}
  have sq := series_square d (show d.comp PowerSeries.C = algebraMap K B from rfl)
  dsimp only at sq
  rw [← hd] at sq
  obtain ⟨hsm,hft⟩ := fiber_input f a y c h0 u _ _ sq sm hy
  have hsm' : Algebra.Smooth K (B ⧸ I) :=
    RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hsm)
  let b := u ≫ pullback.fst f a
  have hc := closed_image B b m I (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)) hft
  let L := Localization.AtPrime m
  let i := algebraMap B L
  have hi : IsLocalHom (i.comp d) := at_parameter d m hm
  let l : Y.presheaf.stalk y ⟶ CommRingCat.of L :=
    CommRingCat.ofHom ((i.comp d).comp g)
  have hl' : IsLocalHom l.hom := inferInstanceAs (IsLocalHom ((i.comp d).comp g))
  apply transverse_on_chart d m q hqm hq hm he
  refine arc_test f y s kill (Spec.map (CommRingCat.ofHom i) ≫ b) hc l ?_
  dsimp only [b,a]
  rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc u,hd,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  rfl
end Joint

namespace Joint
open AlgebraicGeometry CategoryTheory OMA.S_mo_370312 MvPolynomial

lemma space_proper (R : CommRingCat.{0}) (n : ℕ) : IsProper (projectiveSpaceToSpec R n) := by
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  let : GradedRing A := MvPolynomial.gradedAlgebra
  let c : R →+* A 0 :=
    { toFun := fun x => ⟨MvPolynomial.C x, MvPolynomial.isHomogeneous_C _ x⟩
      map_one' := Subtype.ext (map_one MvPolynomial.C)
      map_mul' := fun a b => Subtype.ext (map_mul MvPolynomial.C a b)
      map_zero' := Subtype.ext (map_zero MvPolynomial.C)
      map_add' := fun a b => Subtype.ext (map_add MvPolynomial.C a b) }
  have hc : Function.Bijective c := by
    constructor
    · intro x y e
      exact MvPolynomial.C_injective (Fin (n+1)) R (congrArg Subtype.val e)
    · intro p
      refine ⟨coeff 0 p.val,Subtype.ext ?_⟩
      exact (totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous (Fin (n+1))).mpr
        p.property)).symm
  have : IsIso (CommRingCat.ofHom c) :=
    (RingEquiv.ofBijective c hc).toCommRingCatIso.isIso_hom
  have : Algebra.FiniteType (A 0) (MvPolynomial (Fin (n+1)) R) := by
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := c)
    exact (RingHom.finiteType_algebraMap (A := R) (B := MvPolynomial (Fin (n+1)) R)).mpr inferInstance
  change IsProper (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom c))
  infer_instance

lemma projective_proper {X : Scheme.{0}} {R : CommRingCat.{0}} {p : X ⟶ Spec R}
    (h : IsProjectiveOver R p) : IsProper p := by
  obtain ⟨n,i,hi,rfl⟩ := h
  have := space_proper R n
  infer_instance
end Joint

namespace Joint
open AlgebraicGeometry CategoryTheory IsLocalRing KaehlerDifferential
open scoped TensorProduct
variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}}

lemma rational (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (z : X) (hz : IsClosed {z}) :
    Function.Surjective ((residue (X.presheaf.stalk z)).comp (p.stalkMap z).hom) := by
  have : LocallyOfFiniteType (p ≫ 𝟙 _) := by rw [Category.comp_id];infer_instance
  exact OMA.R_mo_370312_R2.residue_surjective p (𝟙 _) z hz

lemma residue_smooth (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (z : X) (hz : IsClosed {z}) :
    ((residue (X.presheaf.stalk z)).comp (p.stalkMap z).hom).FormallySmooth := by
  let q : PrimeSpectrum k := p z
  let K := (Spec.structureSheaf k).presheaf.stalk q
  let e : k ≃ₐ[k] K := IsLocalization.atUnits _ q.asIdeal.primeCompl
      (fun x hx ↦ by aesop (add simp IsUnit.mem_submonoid_iff))
  let : Field K := (e.toRingEquiv.symm.isField (Field.toIsField k)).toField
  have hu : ∀ a : K, a ≠ 0 → IsUnit a := fun _ ha => isUnit_iff_ne_zero.mpr ha
  let g := (residue (X.presheaf.stalk z)).comp (p.stalkMap z).hom
  refine RingHom.FormallySmooth.of_bijective ⟨(injective_iff_map_eq_zero g).mpr ?_,rational p z hz⟩
  intro a ha
  exact by_contradiction fun h => ((hu a h).map g).ne_zero ha

lemma kill_at (f : X ⟶ Y) (p : Y ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType (f ≫ p)] (y : Y) (z : X) (hz : IsClosed {z}) (e : y = f z) :
    let R := (Spec (CommRingCat.of k)).presheaf.stalk (p y)
    let S := Y.presheaf.stalk y
    let U := X.presheaf.stalk z
    let i := (p.stalkMap y).hom
    let l := (eqToHom (congrArg Y.presheaf.stalk e) ≫ f.stalkMap z).hom
    letI := i.toAlgebra
    letI := l.toAlgebra
    letI := (l.comp i).toAlgebra
    letI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (w : Ω[S⁄R]) (s : S), s ∈ maximalIdeal S →
      (1 : ResidueField S) ⊗ₜ[S] w = (1 : ResidueField S) ⊗ₜ[S] D R S s →
      (1 : ResidueField U) ⊗ₜ[U] (KaehlerDifferential.map R R S U w) = 0 →
      l s ∈ maximalIdeal U ^ 2 := by
  subst y
  intro R S U i l w s hs hw hz'
  let := i.toAlgebra
  let := l.toAlgebra
  let := (l.comp i).toAlgebra
  let : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
  have h := residue_smooth (f ≫ p) z hz
  rw [Scheme.Hom.stalkMap_comp] at h
  have : Algebra.FormallySmooth R (ResidueField U) := RingHom.formallySmooth_algebraMap.mp h
  have : IsLocalHom (algebraMap S U) := inferInstanceAs (IsLocalHom (f.stalkMap z).hom)
  exact killed_square (R := R) (T := U) hs hw hz'
end Joint

open AlgebraicGeometry CategoryTheory IsLocalRing KaehlerDifferential Joint
open scoped TensorProduct

set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_mo_370312_R2.H1 := by
  intro k _ _ X Y pX pY f eq _ _ sX sY projX projY surj _ sm x hx
  subst pX
  have := projective_proper projX
  have := projective_proper projY
  have := IsProper.of_comp f pY
  have := LocallyOfFiniteType.jacobsonSpace (f ≫ pY)
  have := LocallyOfFiniteType.jacobsonSpace pY
  let y := f x
  have hy : IsClosed {y} :=
    f.closePoints_subset_preimage_closedPoints (show x ∈ closedPoints _ from hx)
  intro R S i w T j kill
  let := i.toAlgebra
  let := j.toAlgebra
  let := (j.comp i).toAlgebra
  let : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  have : IsLocalHom (algebraMap S T) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Algebra.FormallySmooth R S := by
    apply RingHom.formallySmooth_algebraMap.mp
    have h : y ∈ pY.smoothLocus := by rw [Scheme.Hom.smoothLocus_eq_top]; exact Set.mem_univ _
    exact Scheme.Hom.mem_smoothLocus.mp h
  refine cotangent_baseChange (S := S) (T := T) (w := w) ?_
  obtain ⟨s,hs,hw⟩ := exact_germ R (S := S) (rational pY y hy) w
  rw [hw]
  by_contra hn
  obtain ⟨g,hg,he⟩ := formal_arc (R := R) hs hn
  exact survives f y hy (sm y) s
    (fun z hz e => kill_at f pY y z hz e w s hs hw (kill z hz e)) g.toRingHom hg he
