import OMAReductions.R_mo_370312_R2
import Mathlib

/-!
# From a moving function field embedding to a ruling

Credit: @PythonProgrammer77.
The geometric input asks only for an abstract field embedding into
L(T) with a nonconstant value. The second input concerns converting
an affine presentation of the right dimension to a projective line.

Between these two inputs we prove automatic compatibility with the
field of constants, descent to finitely many coefficients, cutting
the parameter space down to size by Chevalley and a maximal contraction,
and the exact dimension computations by Noether normalization.
All arguments work in arbitrary characteristic.
-/

namespace OMA.R_mo_370312_R2_H2_R1
open AlgebraicGeometry CategoryTheory IsLocalRing KaehlerDifferential
open OMA.S_mo_370312 (IsProjectiveOver IsUniruled)
open scoped TensorProduct

/-- If two tangent images differ on a fiber, some closed fiber has
a function field embedding into a rational function field in one
variable whose image is not contained in the constant field. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k]
    (X Y : Scheme.{0})
    (pX : X ⟶ Spec (CommRingCat.of k))
    (pY : Y ⟶ Spec (CommRingCat.of k)) (f : X ⟶ Y),
    f ≫ pY = pX → ConnectedSpace X → ConnectedSpace Y →
    Smooth pX → Smooth pY →
    IsProjectiveOver (CommRingCat.of k) pX →
    IsProjectiveOver (CommRingCat.of k) pY →
    AlgebraicGeometry.Surjective f →
    (∀ y : Y, ConnectedSpace (f.fiber y)) →
    (∀ y : Y, Smooth (f.fiberToSpecResidueField y)) →
    ∀ x : X, IsClosed {x} →
    let R := (Spec (CommRingCat.of k)).presheaf.stalk (pY (f x))
    let S := Y.presheaf.stalk (f x)
    let i := (pY.stalkMap (f x)).hom
    letI := i.toAlgebra
    ∀ w : Ω[S⁄R],
    let T := X.presheaf.stalk x
    let j := (f.stalkMap x).hom
    letI := j.toAlgebra
    letI := (j.comp i).toAlgebra
    letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
    (1 : ResidueField T) ⊗ₜ[T] (KaehlerDifferential.map R R S T w) = 0 →
    ∀ z : X, IsClosed {z} → ∀ e : f x = f z,
      let U := X.presheaf.stalk z
      let l := (eqToHom (congrArg Y.presheaf.stalk e) ≫ f.stalkMap z).hom
      letI := l.toAlgebra
      letI := (l.comp i).toAlgebra
      letI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
      (1 : ResidueField U) ⊗ₜ[U] (KaehlerDifferential.map R R S U w) ≠ 0 →
      ∃ (y : Y) (_ : IsClosed {y}) (_ : IsIntegral (f.fiber y))
        (L : Type) (_ : Field L) (j : (f.fiber y).functionField →+* RatFunc L)
        (t : (f.fiber y).functionField), ∀ b, j t ≠ algebraMap L (RatFunc L) b

/-- A dominant affine chart parametrized by B[T] in the right
dimension gives a ruling by the specified Proj model of the line. -/
def H2 : Prop :=
  ∀ {K : Type} [Field K] {Z : Scheme.{0}} (p : Z ⟶ Spec (.of K))
    (B C : Type) [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    (d : ℕ) (_hb : topologicalKrullDim (PrimeSpectrum B) = (d : WithBot ℕ∞))
    (_hz : topologicalKrullDim Z = ((d+1 : ℕ) : WithBot ℕ∞))
    (u : Spec (.of C) ⟶ Z) [IsDominant u]
    (_hu : u ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K C)))
    (f : C →ₐ[K] FractionRing (Polynomial B)) (_hf : Function.Injective f),
    IsUniruled p

namespace Ruling
open Algebra
variable {K A B : Type} [CommRing A] [CommRing B]

lemma integral_dim [Algebra A B] [Algebra.IsIntegral A B]
    (h : Function.Injective (algebraMap A B)) : ringKrullDim B = ringKrullDim A := by
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B))
    intro p q hp
    exact Ideal.IsIntegral.comap_lt_comap (R := A) (show p.asIdeal < q.asIdeal from hp)
  · apply sSup_le
    rintro _ ⟨l,rfl⟩
    have le : Ideal.comap (algebraMap A B) ⊥ ≤ l.head.asIdeal := by
      intro x hx
      rw [show x = 0 from h ((show algebraMap A B x = 0 from hx).trans (map_zero _).symm)]
      exact Ideal.zero_mem _
    obtain ⟨P,_,hp,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal ⊥ le
    have : P.LiesOver l.head.asIdeal := ⟨he.symm⟩
    obtain ⟨L,hL,_⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    change (l.length : WithBot ℕ∞) ≤ ringKrullDim B
    rw [← hL]
    exact Order.LTSeries.length_le_krullDim L

lemma affine_dim (K A : Type) [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] :
    ∃ d : ℕ, ringKrullDim A = d ∧ trdeg K A = d := by
  obtain ⟨d,f,hf,hi⟩ := exists_integral_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin d) K
  let : Algebra P A := f.toRingHom.toAlgebra
  have : Algebra.IsIntegral P A := ⟨fun x => hi x⟩
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hf
  have : IsScalarTower K P A := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  refine ⟨d,?_,?_⟩
  · rw [integral_dim (A := P) (B := A) hf]
    simp [P,MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field]
  · rw [← trdeg_add_eq K P,(show trdeg P A = 0 from trdeg_eq_zero),add_zero]
    simp [P,MvPolynomial.trdeg_of_isDomain]
end Ruling

namespace Ruling
open PrimeSpectrum Polynomial Topology
variable {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]

lemma generic_open (s : Set (PrimeSpectrum R)) (hs : IsConstructible s) (h : ⊥ ∈ s) :
    ∃ r : R, r ≠ 0 ∧ (basicOpen r : Set (PrimeSpectrum R)) ⊆ s := by
  have hh : ∀ t : Set (PrimeSpectrum R), IsConstructible t →
      t ∈ 𝓝 (⊥ : PrimeSpectrum R) ∨ tᶜ ∈ 𝓝 (⊥ : PrimeSpectrum R) := by
    intro t ht
    induction ht using IsConstructible.empty_union_induction with
    | open_retrocompact U ho _ =>
      by_cases hu : ⊥ ∈ U
      · exact Or.inl (ho.mem_nhds hu)
      · right
        have he : U = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
          hu (ho.stableUnderGeneralization ((le_iff_specializes _ _).mp bot_le) hx)
        simp [he]
    | union u _ v _ hu hv =>
      rcases hu with hu|hu
      · exact Or.inl (Filter.mem_of_superset hu Set.subset_union_left)
      rcases hv with hv|hv
      · exact Or.inl (Filter.mem_of_superset hv Set.subset_union_right)
      exact Or.inr (by rw [Set.compl_union]; exact Filter.inter_mem hu hv)
    | compl u _ hu =>
      simpa only [compl_compl] using hu.symm
  have hh' := (hh s hs).resolve_right (fun hc => (mem_of_mem_nhds hc) h)
  obtain ⟨_,⟨r,rfl⟩,hr,he⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp hh'
  exact ⟨r,hr,he⟩

lemma image_open (g : R →+* S) (hg : Function.Injective g) (hft : g.FinitePresentation) :
    ∃ r : R, r ≠ 0 ∧ (basicOpen r : Set (PrimeSpectrum R)) ⊆ Set.range (comap g) := by
  apply generic_open _ (isConstructible_range_comap hft)
  refine ⟨⊥,PrimeSpectrum.ext ?_⟩
  ext x
  change g x = 0 ↔ x = 0
  exact map_eq_zero_iff g hg

lemma avoid (K : Type) [Field K] [Infinite K] [Algebra K R]
    (r : Polynomial R) (hr : r ≠ 0) : ∃ a : K, ¬ r.IsRoot (algebraMap K R a) := by
  by_contra! h
  apply hr
  apply r.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective (algebraMap K R).injective).mono
  rintro _ ⟨a,rfl⟩
  exact h a
end Ruling

namespace Ruling
open PrimeSpectrum Polynomial
variable {K R S : Type} [Field K] [Infinite K] [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra K R] [Algebra K S] [Algebra.FiniteType K R] [Algebra.FiniteType K S]

lemma specialize (f : R →ₐ[K] S) (x : S) (h : Function.Injective (eval₂RingHom f.toRingHom x)) :
    ∃ (P : Ideal S) (a : K), P.IsPrime ∧ x - algebraMap K S a ∈ P ∧
      ∀ r : R, f r ∈ P → r = 0 := by
  let g := eval₂RingHom f.toRingHom x
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  have ht : g.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := C.comp (algebraMap K R))
    have e : g.comp (C.comp (algebraMap K R)) = algebraMap K S := by
      ext r
      simp [g]
    rw [e]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨w,hw,he⟩ := image_open g h (RingHom.FinitePresentation.of_finiteType.mp ht)
  obtain ⟨a,ha⟩ := avoid K w hw
  let v := evalRingHom (algebraMap K R a)
  let p : PrimeSpectrum (Polynomial R) := ⟨Ideal.comap v ⊥, Ideal.comap_isPrime v ⊥⟩
  obtain ⟨q,hq⟩ := he (show p ∈ basicOpen w from ha)
  have hm (u : Polynomial R) : g u ∈ q.asIdeal ↔ v u = 0 := by
    change u ∈ (comap g q).asIdeal ↔ _
    rw [hq]
    rfl
  refine ⟨q.asIdeal,a,q.isPrime,?_,?_⟩
  · have := (hm (X - C (algebraMap K R a))).mpr (by simp [v])
    simpa [g] using this
  · intro r hr
    have := (hm (C r)).mp (by simpa [g] using hr)
    simpa [v] using this
end Ruling

namespace Ruling
open Polynomial
variable {K R S B : Type} [Field K] [CommRing R] [CommRing S] [CommRing B]
    [Algebra K R] [Algebra K S] [Algebra K B]

lemma max_hit [IsDomain S] [Algebra.FiniteType K B] (f : R →ₐ[K] S) (i : B →ₐ[K] S) (hf : Function.Injective f) :
    ∃ P : Ideal B, P.IsPrime ∧ (∃ Q : Ideal S, Q.IsPrime ∧ Q.comap i.toRingHom = P ∧ ∀ r, f r ∈ Q → r = 0) ∧ ∀ P' : Ideal B, (∃ Q : Ideal S, Q.IsPrime ∧ Q.comap i.toRingHom = P' ∧ ∀ r, f r ∈ Q → r = 0) → ¬ P < P' := by
  have hb : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have hn : Set.Nonempty {P | (∃ Q : Ideal S, Q.IsPrime ∧ Q.comap i.toRingHom = P ∧ ∀ r, f r ∈ Q → r = 0)} :=
    ⟨_,⊥,Ideal.isPrime_bot,rfl,fun r h => hf ((show f r = 0 from h).trans (map_zero _).symm)⟩
  obtain ⟨P,hp,he⟩ := set_has_maximal_iff_noetherian.mpr hb {P | (∃ Q : Ideal S, Q.IsPrime ∧ Q.comap i.toRingHom = P ∧ ∀ r, f r ∈ Q → r = 0)} hn
  refine ⟨P,?_,hp,he⟩
  obtain ⟨Q,hq,rfl,_⟩ := hp
  exact Ideal.comap_isPrime _ _

lemma has_relation [Infinite K] [IsDomain R] [Algebra.FiniteType K R] [Algebra.FiniteType K S]
    (f : R →ₐ[K] S) (i : B →ₐ[K] S)
    (P : Ideal B) (hm : ∀ P' : Ideal B, (∃ Q : Ideal S, Q.IsPrime ∧ Q.comap i.toRingHom = P' ∧ ∀ r, f r ∈ Q → r = 0) → ¬ P < P')
    {L : Type} [Field L] [Algebra K L] (h : S →ₐ[K] L)
    (hi : RingHom.ker (h.comp i) = P) (b : B) :
    ¬ Function.Injective (eval₂RingHom (h.comp f).toRingHom (h (i b))) := by
  intro hn
  let J := RingHom.ker h
  have : J.IsPrime := RingHom.ker_isPrime h
  let q := Ideal.Quotient.mkₐ K J
  let l := Ideal.Quotient.liftₐ J h (le_refl J)
  have hl (s : S) : l (q s) = h s := rfl
  have e : l.toRingHom.comp (eval₂RingHom (q.comp f).toRingHom (q (i b))) =
      eval₂RingHom (h.comp f).toRingHom (h (i b)) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply,coe_eval₂RingHom,eval₂_C]
      exact hl (f r)
    · simp only [RingHom.comp_apply,coe_eval₂RingHom,eval₂_X]
      exact hl _
  have hin : Function.Injective (eval₂RingHom (q.comp f).toRingHom (q (i b))) := by
    intro s t he
    apply hn
    rw [← e]
    exact congrArg l he
  obtain ⟨Q,a,hq,hu,hr⟩ := specialize (q.comp f) (q (i b)) hin
  let U := Q.comap q.toRingHom
  apply hm (U.comap i.toRingHom) ⟨U,Ideal.comap_isPrime _ _,rfl,hr⟩
  rw [← hi]
  have hl' (x : B) (hx : x ∈ RingHom.ker (h.comp i)) : q (i x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hx
  refine lt_of_le_not_ge ?_ ?_
  · intro x hx
    change q (i x) ∈ Q
    rw [hl' x hx]
    exact Q.zero_mem
  intro he
  have sub : b - algebraMap K B a ∈ U.comap i.toRingHom := by
    change q (i (b - algebraMap K B a)) ∈ Q
    rw [map_sub,i.commutes,map_sub,q.commutes]
    exact hu
  have hh : h (i (b - algebraMap K B a)) = 0 := he sub
  rw [map_sub,i.commutes,map_sub,h.commutes,sub_eq_zero] at hh
  apply (X_sub_C_ne_zero (algebraMap K R a))
  apply hn
  simp [hh]
end Ruling

namespace Ruling
open Polynomial
variable {K B : Type} [Field K] [CommRing B] [Algebra K B]

lemma horizontal (t : Polynomial B) (P : Ideal B) [P.IsPrime]
    (Q : Ideal (Localization.Away t)) [Q.IsPrime]
    (he : Q.comap (algebraMap B (Localization.Away t)) = P) :
    ∃ h : Localization.Away t →ₐ[K] FractionRing (Polynomial (B ⧸ P)),
      RingHom.ker h ≤ Q ∧
      ∀ p : Polynomial B, h (algebraMap (Polynomial B) (Localization.Away t) p) =
        algebraMap (Polynomial (B ⧸ P)) _ (p.map (Ideal.Quotient.mk P)) := by
  let A := Localization.Away t
  let F := FractionRing (Polynomial (B ⧸ P))
  let r := IsScalarTower.toAlgHom K (Polynomial B) A
  let j := (IsScalarTower.toAlgHom K (Polynomial (B ⧸ P)) F).comp
    (mapAlgHom (Ideal.Quotient.mkₐ K P))
  have hj (p : Polynomial B) : j p = 0 → r p ∈ Q := by
    intro hp
    have hc : p ∈ RingHom.ker (mapRingHom (Ideal.Quotient.mk P)) :=
      (IsFractionRing.injective (Polynomial (B ⧸ P)) F)
        (hp.trans (map_zero _).symm)
    rw [ker_mapRingHom,Ideal.mk_ker] at hc
    have hq : P.map (C : B →+* Polynomial B) ≤ Q.comap r.toRingHom := by
      rw [Ideal.map_le_iff_le_comap,← he]
      exact le_rfl
    exact hq hc
  have ht : j t ≠ 0 := fun e => (show Q.IsPrime by infer_instance).ne_top
    (Ideal.eq_top_of_isUnit_mem Q (hj t e) (IsLocalization.Away.algebraMap_isUnit t))
  let h : A →ₐ[K] F := IsLocalization.Away.liftAlgHom t (f := j) (isUnit_iff_ne_zero.mpr ht)
  have hh (x : Polynomial B) : h (r x) = j x := by
    change h (algebraMap (Polynomial B) A x) = _
    simp [h]
  refine ⟨h,?_,hh⟩
  intro x hx
  obtain ⟨⟨a,b⟩,hu⟩ := IsLocalization.surj (Submonoid.powers t) x
  change x * r b = r a at hu
  have ha : r a ∈ Q := by
    apply hj
    rw [← hh,← hu,map_mul,show h x = 0 from hx,zero_mul]
  rw [← hu] at ha
  rw [mul_comm] at ha
  exact (Q.unit_mul_mem_iff_mem (IsLocalization.map_units A b)).mp ha
end Ruling

namespace Ruling
open Polynomial
variable {R B L : Type} [CommRing R] [IsDomain R] [CommRing B] [Field L] [Algebra R L]

lemma varying (j : Polynomial B →+* L) (h : ∀ b, IsAlgebraic R (j (C b)))
    (r : R) (p q : Polynomial B) (he : j p = algebraMap R L r * j q)
    (i l : ℕ) (hn : j (C (p.coeff i * q.coeff l - p.coeff l * q.coeff i)) ≠ 0) :
    IsAlgebraic R (j X) := by
  by_contra ht
  let E := Subalgebra.algebraicClosure R L
  let g : B →+* E := (j.comp C).codRestrict E h
  let a := aeval (R := E) (j X)
  have hi : Function.Injective a :=
    transcendental_iff_injective.mp (Transcendental.subalgebraAlgebraicClosure ht)
  have ha : a.toRingHom.comp (mapRingHom g) = j := by
    apply Polynomial.ringHom_ext
    · intro b
      change a ((C b).map g) = j (C b)
      rw [Polynomial.map_C]
      exact aeval_C _ _
    · change a (X.map g) = _
      rw [map_X]
      exact aeval_X _
  have h' (u : Polynomial B) : a (u.map g) = j u := RingHom.congr_fun ha u
  have hq : p.map g = C (algebraMap R E r) * q.map g := by
    apply hi
    rw [map_mul,h',h']
    unfold a
    rw [aeval_C]
    exact he
  have hc (m : ℕ) : j (C (p.coeff m)) = algebraMap R L r * j (C (q.coeff m)) := by
    have hu := congrArg (fun z => coeff z m) hq
    simp only [coeff_map,coeff_C_mul] at hu
    exact congrArg (fun x : E => (x : L)) hu
  apply hn
  rw [map_sub,map_mul,map_mul,map_sub,map_mul,map_mul,hc,hc,mul_assoc,mul_assoc,
    mul_comm (j (C (q.coeff l))),sub_self]

lemma fraction_alg [IsDomain B] [Algebra (Polynomial B) L] [IsFractionRing (Polynomial B) L]
    (h : ∀ b, IsAlgebraic R (algebraMap (Polynomial B) L (C b)))
    (ht : IsAlgebraic R (algebraMap (Polynomial B) L X)) :
    Algebra.IsAlgebraic R L := by
  have hall (p : Polynomial B) : IsAlgebraic R (algebraMap (Polynomial B) L p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add];exact hp.add hq
    | monomial n x =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
      exact (h x).mul (ht.pow n)
  constructor
  intro x
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial B)) x
  refine IsAlgebraic.of_mul (IsLocalization.map_units L b).mem_nonZeroDivisors (hall b) ?_
  rw [mul_comm,e]
  exact hall a
end Ruling

namespace Ruling
open Polynomial
variable {K R B : Type} [Field K] [Infinite K] [CommRing R] [CommRing B]
    [IsDomain R] [IsDomain B] [Algebra K R] [Algebra K B]
    [Algebra.FiniteType K R] [Algebra.FiniteType K B]

set_option maxHeartbeats 800000 in
lemma slice (t : Polynomial B) (ht : t ≠ 0) (f : R →ₐ[K] Localization.Away t)
    (hf : Function.Injective f)
    (c : R) (p q : Polynomial B)
    (he : algebraMap (Polynomial B) (Localization.Away t) p =
      f c * algebraMap (Polynomial B) (Localization.Away t) q)
    (u v : ℕ)
    (hu : IsUnit (algebraMap B (Localization.Away t)
      (p.coeff u * q.coeff v - p.coeff v * q.coeff u))) :
    ∃ (P : Ideal B) (_ : P.IsPrime)
      (e : R →ₐ[K] FractionRing (Polynomial (B ⧸ P))),
      Function.Injective e ∧ (letI := e.toRingHom.toAlgebra
      Algebra.IsAlgebraic R (FractionRing (Polynomial (B ⧸ P)))) := by
  let S := Localization.Away t
  have : IsDomain S := Localization.Away.isDomain ht
  have : Algebra.FiniteType K S := Algebra.FiniteType.trans (R := K) (S := Polynomial B) (A := S) inferInstance inferInstance
  let i := IsScalarTower.toAlgHom K B S
  obtain ⟨P,hP,⟨Q,hQ,heq,hr⟩,hm⟩ := max_hit f i hf
  obtain ⟨h,hker,hmap⟩ := horizontal (K := K) t P Q heq
  let A := B ⧸ P
  let L := FractionRing (Polynomial A)
  let e := h.comp f
  let j := algebraMap (Polynomial A) L
  let w := Ideal.Quotient.mk P
  have hbase (b : B) : h (i b) = j (C (w b)) := by
    have := hmap (C b)
    rw [Polynomial.map_C] at this
    exact this
  have hki : RingHom.ker (h.comp i) = P := by
    ext b
    change h (i b) = 0 ↔ _
    rw [hbase,map_eq_zero_iff j (IsFractionRing.injective _ _),map_eq_zero_iff C C_injective]
    exact Ideal.Quotient.eq_zero_iff_mem
  have inj : Function.Injective e := by
    apply (injective_iff_map_eq_zero e).mpr
    exact fun x hx => hr x (hker hx)
  refine ⟨P,hP,e,inj,?_⟩
  let := e.toRingHom.toAlgebra
  have hb (b : A) : IsAlgebraic R (j (C b)) := by
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← hbase]
    apply isAlgebraic_iff_not_injective.mpr
    exact has_relation f i P hm h hki b
  apply fraction_alg hb
  apply varying j hb c (p.map w) (q.map w) _ u v
  · simp only [coeff_map,← map_mul,← map_sub]
    rw [← hbase]
    exact (hu.map h).ne_zero
  · have hh := congrArg h he
    rw [map_mul,hmap,hmap] at hh
    exact hh
end Ruling

namespace Ruling
open Algebra
variable {K R A : Type} [Field K] [CommRing R] [CommRing A] [Algebra K R] [Algebra K A]
    [IsDomain R] [IsDomain A] [FiniteType K R] [FiniteType K A]

lemma dimension_count (e : R →ₐ[K] FractionRing (Polynomial A)) (he : Function.Injective e)
    (ha : letI := e.toRingHom.toAlgebra
          Algebra.IsAlgebraic R (FractionRing (Polynomial A))) :
    ∃ d : ℕ, ringKrullDim A = d ∧ ringKrullDim R = ((d+1 : ℕ) : WithBot ℕ∞) := by
  let L := FractionRing (Polynomial A)
  let := e.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic R L := ha
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr he
  have : IsScalarTower K R L := IsScalarTower.of_algebraMap_eq (fun x => (e.commutes x).symm)
  have : Algebra.IsAlgebraic (Polynomial A) L :=
    IsLocalization.isAlgebraic L (nonZeroDivisors (Polynomial A))
  have : IsNoetherianRing A := FiniteType.isNoetherianRing K A
  obtain ⟨d,hd,-⟩ := affine_dim K A
  obtain ⟨r,hr,hr'⟩ := affine_dim K R
  obtain ⟨m,hm,hm'⟩ := affine_dim K (Polynomial A)
  have em : r = m := by
    have hh := (trdeg_add_eq K R (A := L)).trans (trdeg_add_eq K (Polynomial A) (A := L)).symm
    rw [show trdeg R L = 0 from trdeg_eq_zero,
      show trdeg (Polynomial A) L = 0 from trdeg_eq_zero, add_zero,add_zero,hr',hm'] at hh
    exact_mod_cast hh
  rw [Polynomial.ringKrullDim_of_isNoetherianRing,hd] at hm
  refine ⟨d,hd,?_⟩
  rw [hr,em,← hm,Nat.cast_add,Nat.cast_one]
end Ruling

namespace Ruling
open scoped nonZeroDivisors
variable {K C R L : Type} [Field K] [CommRing C] [CommRing R] [IsDomain R] [Field L]
    [Algebra K C] [Algebra K R] [Algebra K L] [Algebra R L] [IsScalarTower K R L]
    [IsFractionRing R L]

lemma spread_preserving [Algebra.FiniteType K C] (f : C →ₐ[K] L) (hf : Function.Injective f)
    (d : R) (hd : d ≠ 0) :
    ∃ t : R, t ≠ 0 ∧ ∃ g : C →ₐ[K] Localization.Away t, Function.Injective g ∧
      IsUnit (algebraMap R (Localization.Away t) d) ∧
      ∀ (c : C) (p q : R), algebraMap R L p = f c * algebraMap R L q →
        algebraMap R (Localization.Away t) p = g c * algebraMap R (Localization.Away t) q := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := K) (A := C)
  obtain ⟨w,hw⟩ := IsLocalization.exist_integer_multiples R⁰ s f
  let t : R⁰ := ⟨d * w,mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hd (nonZeroDivisors.ne_zero w.property))⟩
  have ht (x : C) (hx : x ∈ s) : IsLocalization.IsInteger R ((t : R) • f x) := by
    obtain ⟨y,hy⟩ := hw x hx
    refine ⟨d*y,?_⟩
    rw [map_mul,hy]
    change _ = (d * (w : R)) • f x
    rw [mul_smul,Algebra.smul_def d]
  have tn : (t : R) ≠ 0 := nonZeroDivisors.ne_zero t.property
  let A := Localization.Away (t : R)
  let e := IsScalarTower.toAlgHom K R L
  have ei : Function.Injective e := IsFractionRing.injective R L
  have et : e t ≠ 0 := (map_ne_zero_iff e ei).mpr tn
  let i : A →ₐ[K] L := IsLocalization.Away.liftAlgHom (t : R) (f := e) (isUnit_iff_ne_zero.mpr et)
  have hi (x : R) : i (algebraMap R A x) = e x := by simp [i]
  have ii : Function.Injective i := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (t : R)) i.toRingHom).mpr
    intro x y
    refine ⟨fun h => congrArg i h,?_⟩
    change i (algebraMap R A x) = i (algebraMap R A y) → _
    rw [hi,hi]
    exact fun h => congrArg _ (ei h)
  have le : ⊤ ≤ i.range.comap f := by
    rw [← hs,Algebra.adjoin_le_iff]
    intro x hx
    obtain ⟨a,ha⟩ := ht x hx
    let r := IsLocalization.Away.invSelf (t : R) (S := A)
    refine ⟨algebraMap R A a * r,?_⟩
    change i (algebraMap R A a * r) = f x
    have hr : i (algebraMap R A t) * i r = 1 := by
      rw [← map_mul,IsLocalization.Away.mul_invSelf,map_one]
    rw [map_mul,hi]
    change e a = (t : R) • f x at ha
    rw [ha,Algebra.smul_def, mul_right_comm]
    change e t * i r * f x = _
    rw [← hi,hr,one_mul]
  let j := f.codRestrict i.range fun x => le (show x ∈ (⊤ : Subalgebra K C) from trivial)
  let g := (AlgEquiv.ofInjective i ii).symm.toAlgHom.comp j
  have hfg (c : C) : i (g c) = f c :=
    congrArg Subtype.val ((AlgEquiv.ofInjective i ii).apply_symm_apply (j c))
  refine ⟨t,tn,g,?_,IsLocalization.Away.isUnit_of_dvd _ (dvd_mul_right d (w : R)),?_⟩
  · exact fun x y h => hf ((hfg x).symm.trans ((congrArg i h).trans (hfg y)))
  intro c p q he
  apply ii
  rw [map_mul,hi,hi,hfg]
  exact he
end Ruling

namespace Ruling
open AlgebraicGeometry CategoryTheory Polynomial OMA.S_mo_370312
variable {K R B : Type} [Field K] [Infinite K] [CommRing R] [CommRing B] [IsDomain R] [IsDomain B]
    [Algebra K R] [Algebra K B] [Algebra.FiniteType K R] [Algebra.FiniteType K B]

set_option maxHeartbeats 900000 in
lemma curve_ruling (hline : H2) {Z : Scheme.{0}} (z : Z ⟶ Spec (.of K))
    (a : Spec (.of R) ⟶ Z) [IsDominant a]
    (ha : a ≫ z = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (hz : topologicalKrullDim Z = ringKrullDim R)
    (f : R →ₐ[K] FractionRing (Polynomial B)) (hf : Function.Injective f)
    (c : R) (p q : Polynomial B)
    (he : algebraMap (Polynomial B) _ p = f c * algebraMap (Polynomial B) _ q)
    (u v : ℕ) (hm : p.coeff u * q.coeff v ≠ p.coeff v * q.coeff u) :
    IsUniruled z := by
  let b := p.coeff u * q.coeff v - p.coeff v * q.coeff u
  have hb : C b ≠ 0 := (map_ne_zero_iff C C_injective).mpr (sub_ne_zero.mpr hm)
  obtain ⟨t,ht,g,hg,hu,hc⟩ := spread_preserving f hf (C b) hb
  obtain ⟨P,hP,e,hi,hal⟩ := slice t ht g hg c p q (hc c p q he) u v hu
  obtain ⟨d,hd,hr⟩ := dimension_count e hi hal
  exact hline z (B ⧸ P) R d ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans hd)
    (hz.trans hr) a ha e hi
end Ruling

namespace Ruling
open TopologicalSpace Topology Order

lemma local_bound {X : Type} [TopologicalSpace X] (d : WithBot ℕ∞)
    (h : ∀ x : X, ∃ (Y : Type) (_ : TopologicalSpace Y) (g : Y → X),
      IsOpenEmbedding g ∧ x ∈ Set.range g ∧ topologicalKrullDim Y ≤ d) :
    topologicalKrullDim X ≤ d := by
  unfold topologicalKrullDim
  rw [krullDim_eq_iSup_coheight]
  apply iSup_le
  intro A
  rw [coheight_eq_krullDim_Ici]
  obtain ⟨x,hx⟩ := A.isIrreducible'.nonempty
  obtain ⟨Y,t,g,hg,⟨y,rfl⟩,hd⟩ := h x
  have hy (U : Set.Ici A) : g y ∈ U.val := (show A ≤ U.val from U.property) hx
  let f : Set.Ici A → IrreducibleCloseds Y := fun U =>
    ⟨g ⁻¹' (U.val : Set X), U.val.isIrreducible'.preimage hg ⟨g y,hy U,y,rfl⟩,
      U.val.isClosed'.preimage hg.continuous⟩
  have he (U : Set.Ici A) : closure (g '' (f U : Set Y)) = (U.val : Set X) :=
    closure_image_preimage_of_isPreirreducible g hg.isOpenMap _ ⟨y,hy U⟩
      U.val.isIrreducible'.isPreirreducible U.val.isClosed'
  refine (krullDim_le_of_strictMono f ?_).trans hd
  intro U V huv
  apply lt_of_le_not_ge
  · exact fun _ hu => (show (U.val : Set X) ⊆ V.val from huv.le) hu
  intro hv
  apply huv.not_ge
  change (V.val : Set X) ⊆ U.val
  rw [← he V,← he U]
  exact closure_mono (Set.image_mono hv)
end Ruling

namespace Ruling
open AlgebraicGeometry CategoryTheory PrimeSpectrum Topology Algebra

lemma dim_away (K : Type) [Field K] {B : Type} [CommRing B] [IsDomain B]
    [Algebra K B] [Algebra.FiniteType K B] (t : B) (ht : t ≠ 0) :
    ringKrullDim (Localization.Away t) = ringKrullDim B := by
  let A := Localization.Away t
  have : IsDomain A := Localization.Away.isDomain ht
  have : Algebra.FiniteType K A := Algebra.FiniteType.trans (R := K) (S := B) (A := A)
    inferInstance inferInstance
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr
    (IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors ht))
  have : Algebra.IsAlgebraic B A := IsLocalization.isAlgebraic A (Submonoid.powers t)
  obtain ⟨d,hd,h⟩ := affine_dim K B
  obtain ⟨e,he,u⟩ := affine_dim K A
  rw [← trdeg_add_eq K B,show Algebra.trdeg B A = 0 from trdeg_eq_zero,
    add_zero,h] at u
  exact he.trans ((congrArg (Nat.cast : ℕ → WithBot ℕ∞) (show e = d by exact_mod_cast u.symm)).trans hd.symm)

set_option maxHeartbeats 900000 in
lemma chart_dim {K : Type} [Field K] {Z : Scheme.{0}} [IsIntegral Z] (p : Z ⟶ Spec (.of K))
    [LocallyOfFiniteType p] {R : Type} [CommRing R] [IsDomain R] (a : Spec (.of R) ⟶ Z)
    [IsOpenImmersion a] : topologicalKrullDim Z = ringKrullDim R := by
  rw [← topologicalKrullDim_eq_ringKrullDim]
  refine le_antisymm (local_bound _ ?_) a.isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  intro x
  obtain ⟨B,i,hi,b,hb⟩ : ∃ (B : CommRingCat.{0}) (i : Spec B ⟶ Z),
      IsOpenImmersion i ∧ ∃ b, i b = x := ⟨_, Z.affineCover.f (Z.affineCover.idx x),
        inferInstanceAs (IsOpenImmersion (Z.affineCover.f (Z.affineCover.idx x))),
        Z.affineCover.covers x⟩
  refine ⟨Spec B,inferInstance,i,i.isOpenEmbedding,⟨b,hb⟩,?_⟩
  have : Nonempty (Spec B) := ⟨b⟩
  have : IsDomain B := (affine_isIntegral_iff B).mp (isIntegral_of_isOpenImmersion i)
  let g := Spec.preimage (i ≫ p)
  let := g.hom.toAlgebra
  have hft : LocallyOfFiniteType (Spec.map g) := by
    rw [Spec.map_preimage]
    infer_instance
  have : Algebra.FiniteType K B := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp hft)
  obtain ⟨_,⟨c,rfl⟩,hc⟩ := nonempty_preirreducible_inter i.isOpenEmbedding.isOpen_range
    a.isOpenEmbedding.isOpen_range (Set.range_nonempty i) (Set.range_nonempty a)
  have hn : i ⁻¹' Set.range a ∈ 𝓝 c := (a.isOpenEmbedding.isOpen_range.preimage i.continuous).mem_nhds hc
  obtain ⟨_,⟨t,rfl⟩,ht,he⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp hn
  have ht' : t ≠ 0 := fun h => ht (h.symm ▸ c.asIdeal.zero_mem)
  let A := Localization.Away t
  let l := Spec.map (CommRingCat.ofHom (algebraMap B A))
  have hl : Set.range (l ≫ i) ⊆ Set.range a := by
    rintro _ ⟨d,rfl⟩
    apply he
    change l d ∈ (basicOpen t : Set (PrimeSpectrum B))
    rw [← localization_away_comap_range A t]
    exact ⟨d,rfl⟩
  let u := IsOpenImmersion.lift a (l ≫ i) hl
  have hu : IsInducing u := by
    apply IsInducing.of_comp u.continuous a.continuous
    change IsInducing (u ≫ a)
    rw [IsOpenImmersion.lift_fac]
    exact (l ≫ i).isOpenEmbedding.isEmbedding.isInducing
  change topologicalKrullDim (PrimeSpectrum B) ≤ _
  rw [topologicalKrullDim_eq_ringKrullDim,← dim_away K t ht',
    ← topologicalKrullDim_eq_ringKrullDim]
  exact hu.topologicalKrullDim_le
end Ruling

namespace Ruling
open Polynomial
variable {B : Type} [CommRing B] [IsDomain B]
lemma minor (x : FractionRing (Polynomial B))
    (hx : ∀ b d : B, d ≠ 0 → x * algebraMap (Polynomial B) _ (C d) ≠
      algebraMap (Polynomial B) _ (C b)) :
    ∃ p q : Polynomial B, algebraMap (Polynomial B) _ p = x * algebraMap (Polynomial B) _ q ∧
      ∃ u v, p.coeff u * q.coeff v ≠ p.coeff v * q.coeff u := by
  obtain ⟨⟨p,q⟩,he⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial B)) x
  refine ⟨p,q,he.symm,?_⟩
  have hq := nonZeroDivisors.ne_zero q.property
  obtain ⟨v,hv⟩ : ∃ v, (q : Polynomial B).coeff v ≠ 0 := by
    by_contra! h
    apply hq
    ext i
    rw [h,coeff_zero]
  by_contra! h
  apply hx _ _ hv
  let j := algebraMap (Polynomial B) (FractionRing (Polynomial B))
  have hn : j q ≠ 0 := (map_ne_zero_iff j (IsFractionRing.injective _ _)).mpr hq
  have hh : p * C ((q : Polynomial B).coeff v) = C (p.coeff v) * q.val := by
    ext u
    rw [coeff_mul_C,coeff_C_mul]
    exact h u v
  apply mul_right_cancel₀ hn
  change x * j _ * j q = j _ * j q
  rw [mul_right_comm,show x * j q = j p from he,← map_mul,← map_mul,hh]
end Ruling

namespace Ruling
open Polynomial
variable {K R L : Type} [Field K] [CommRing R] [Field L]
    [Algebra K R] [Algebra K L] [Algebra.FiniteType K R]

lemma coeff_ring (K : Type) [Field K] [Algebra K L] (I : Type) [Finite I]
    (p : I → Polynomial L) :
    ∃ A : Subalgebra K L, Algebra.FiniteType K A ∧
      ∀ i, ∃ q : Polynomial A, q.map A.val.toRingHom = p i := by
  let S := ⋃ i, ((p i).coeff '' ((p i).support : Set ℕ))
  have hs : S.Finite := Set.finite_iUnion fun i => (p i).support.finite_toSet.image _
  let A := Algebra.adjoin K S
  refine ⟨A,A.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr ⟨S,hs,rfl⟩),?_⟩
  intro i
  apply (lifts_iff_coeff_lifts (f := A.val.toRingHom) _).mpr
  intro n
  by_cases hn : (p i).coeff n = 0
  · exact ⟨0,(map_zero A.val.toRingHom).trans hn.symm⟩
  have hc : (p i).coeff n ∈ S :=
    Set.mem_iUnion.mpr ⟨i,n,Finset.mem_coe.mpr (mem_support_iff.mpr hn),rfl⟩
  exact ⟨⟨_,Algebra.subset_adjoin hc⟩,rfl⟩

set_option maxHeartbeats 750000 in
lemma compress (f : R →ₐ[K] FractionRing (Polynomial L)) (hf : Function.Injective f)
    (c : R) (hc : ∀ b : L, f c ≠ algebraMap (Polynomial L) _ (C b)) :
    ∃ A : Subalgebra K L, Algebra.FiniteType K A ∧
      ∃ g : R →ₐ[K] FractionRing (Polynomial A), Function.Injective g ∧
        ∀ b d : A, d ≠ 0 → g c * algebraMap (Polynomial A) _ (C d) ≠
          algebraMap (Polynomial A) _ (C b) := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := K) (A := R)
  let F := FractionRing (Polynomial L)
  let e := IsScalarTower.toAlgHom K (Polynomial L) F
  choose pq he using fun r : s => IsLocalization.surj (nonZeroDivisors (Polynomial L)) (f r)
  obtain ⟨A,hA,hq⟩ := coeff_ring K (↥s ⊕ ↥s) (Sum.elim (fun x => (pq x).1)
    fun x => (pq x).2.val)
  let j := e.comp (mapAlgHom A.val)
  have hj : Function.Injective j := (IsFractionRing.injective (Polynomial L) F).comp
    (Polynomial.map_injective A.val.toRingHom Subtype.val_injective)
  let G := FractionRing (Polynomial A)
  let i : G →ₐ[K] F := IsFractionRing.liftAlgHom hj
  have hi (p : Polynomial A) : i (algebraMap (Polynomial A) G p) = e (p.map A.val.toRingHom) :=
    IsFractionRing.lift_algebraMap hj p
  have le : ⊤ ≤ i.range.comap f := by
    rw [← hs,Algebra.adjoin_le_iff]
    intro x hx
    let r : s := ⟨x,hx⟩
    obtain ⟨p,hp⟩ := hq (Sum.inl r)
    obtain ⟨q,hq'⟩ := hq (Sum.inr r)
    refine ⟨algebraMap _ G p / algebraMap _ G q,?_⟩
    change i (_ / _) = f x
    rw [map_div₀,hi,hi,hp,hq']
    have hn : e (pq r).2 ≠ 0 := (map_ne_zero_iff e (IsFractionRing.injective _ _)).mpr
      (nonZeroDivisors.ne_zero (pq r).2.property)
    exact (div_eq_iff hn).mpr (he r).symm
  let g := (AlgEquiv.ofInjective i i.injective).symm.toAlgHom.comp
    (f.codRestrict i.range fun x => le (show x ∈ (⊤ : Subalgebra K R) from trivial))
  have hg (x : R) : i (g x) = f x := congrArg Subtype.val
    ((AlgEquiv.ofInjective i i.injective).apply_symm_apply
      ⟨f x, le (show x ∈ (⊤ : Subalgebra K R) from trivial)⟩)
  refine ⟨A,hA,g,fun x y h => hf ((hg x).symm.trans ((congrArg i h).trans (hg y))),?_⟩
  intro b d hd h
  have h' := congrArg i h
  rw [map_mul,hg,hi,hi,map_C,map_C] at h'
  have hd' : e (C (d : L)) ≠ 0 := (map_ne_zero_iff e (IsFractionRing.injective _ _)).mpr
    ((map_ne_zero_iff C C_injective).mpr ((map_ne_zero_iff A.val Subtype.val_injective).mpr hd))
  apply hc ((b : L) / (d : L))
  change f c = e _
  apply mul_right_cancel₀ hd'
  rw [← map_mul,← map_mul,div_mul_cancel₀ _ (show (d : L) ≠ 0 from (map_ne_zero_iff A.val Subtype.val_injective).mpr hd)]
  exact h'
end Ruling

namespace Ruling
open AlgebraicGeometry CategoryTheory Polynomial OMA.S_mo_370312

set_option maxHeartbeats 900000 in
lemma generic_curve (hline : H2) {K : Type} [Field K] [Infinite K] {Z : Scheme.{0}} [IsIntegral Z]
    (z : Z ⟶ Spec (.of K)) [LocallyOfFiniteType z]
    {R : Type} [CommRing R] [IsDomain R] [Algebra K R] [Algebra.FiniteType K R]
    (a : Spec (.of R) ⟶ Z) [IsOpenImmersion a]
    (ha : a ≫ z = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    {L : Type} [Field L] [Algebra K L] (f : R →ₐ[K] FractionRing (Polynomial L))
    (hf : Function.Injective f) (c : R)
    (hc : ∀ b : L, f c ≠ algebraMap (Polynomial L) _ (C b)) :
    IsUniruled z := by
  obtain ⟨A,hA,g,hg,hv⟩ := compress f hf c hc
  obtain ⟨p,q,he,u,v,hm⟩ := minor (g c) hv
  have : IsDominant a := ⟨a.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty a)⟩
  exact curve_ruling hline z a ha (chart_dim z a) g hg c p q he u v hm
end Ruling

namespace Ruling
open Polynomial
variable {K L : Type} [Field K] [Field L]

lemma degree_zero {p q : Polynomial L} {n : ℕ} (hp : p ≠ 0)
    (hn : p.natDegree < n) (h : q^n ∣ p) : q.natDegree = 0 := by
  by_contra! hq
  have he := natDegree_le_of_dvd h hp
  rw [natDegree_pow] at he
  exact hn.not_ge ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hq)).trans he)

lemma constant_of_divisible (x : RatFunc L) (h : ∀ n : ℕ, 0 < n → ∃ y, y^n = x) :
    ∃ b : L, algebraMap L (RatFunc L) b = x := by
  by_cases hx : x = 0
  · exact ⟨0,(map_zero _).trans hx.symm⟩
  let n := x.num.natDegree + x.denom.natDegree + 1
  obtain ⟨y,hy⟩ := h n (Nat.succ_pos _)
  let e := algebraMap (Polynomial L) (RatFunc L)
  have hi := IsFractionRing.injective (Polynomial L) (RatFunc L)
  have hs (z : RatFunc L) : e z.denom ≠ 0 :=
    (map_ne_zero_iff e hi).mpr z.denom_ne_zero
  have hu : y.num^n * x.denom = x.num * y.denom^n := by
    apply hi
    rw [map_mul,map_mul,map_pow,map_pow]
    apply (div_eq_div_iff (pow_ne_zero _ (hs y)) (hs x)).mp
    rw [← div_pow,y.num_div_denom,x.num_div_denom,hy]
  have hc : IsCoprime (y.num^n) (y.denom^n) := y.isCoprime_num_denom.pow
  have hn := degree_zero (RatFunc.num_ne_zero hx) (show x.num.natDegree < n by unfold n;omega)
    (hc.dvd_of_dvd_mul_right (hu ▸ dvd_mul_right (y.num^n) x.denom))
  have hd := degree_zero x.denom_ne_zero (show x.denom.natDegree < n by unfold n;omega)
    (hc.symm.dvd_of_dvd_mul_left (hu.symm ▸ dvd_mul_left (y.denom^n) x.num))
  refine ⟨(y.num.coeff 0 / y.denom.coeff 0)^n,?_⟩
  rw [map_pow,map_div₀,← hy]
  congr 1
  change e (C (y.num.coeff 0)) / e (C (y.denom.coeff 0)) = y
  rw [← eq_C_of_natDegree_eq_zero hn,← eq_C_of_natDegree_eq_zero hd]
  exact RatFunc.num_div_denom y

lemma scalar_lift (u : K →+* RatFunc L)
    (h : ∀ x : K, ∀ n : ℕ, 0 < n → ∃ y, y^n = x) :
    ∃ v : K →+* L, ∀ x, algebraMap L (RatFunc L) (v x) = u x := by
  let i := algebraMap L (RatFunc L)
  have ht (x : K) : u x ∈ i.range := by
    apply constant_of_divisible
    intro n hn
    obtain ⟨y,hy⟩ := h x n hn
    exact ⟨u y,by rw [← map_pow,hy]⟩
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun i.injective)
  refine ⟨e.symm.toRingHom.comp (u.codRestrict i.range ht),?_⟩
  exact fun x => congrArg Subtype.val (e.apply_symm_apply ⟨_,ht x⟩)
end Ruling

namespace Ruling
open AlgebraicGeometry CategoryTheory Polynomial OMA.S_mo_370312

lemma regular_moving {A F L : Type} [CommRing A] [IsDomain A] [Field F] [Field L]
    [Algebra A F] [IsFractionRing A F] (h : F →+* RatFunc L)
    (x : F) (hx : ∀ b, h x ≠ algebraMap L (RatFunc L) b) :
    ∃ c : A, ∀ b, h (algebraMap A F c) ≠ algebraMap L (RatFunc L) b := by
  by_contra! he
  obtain ⟨⟨p,q⟩,hp⟩ := IsLocalization.surj (nonZeroDivisors A) x
  obtain ⟨a,ha⟩ := he p
  obtain ⟨b,hb⟩ := he q
  have hq : h (algebraMap A F q) ≠ 0 := (map_ne_zero_iff h h.injective).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero q.property))
  apply hx (a / b)
  rw [map_div₀,← ha,← hb,eq_div_iff hq,← map_mul,hp]

lemma field_restrict {K A F L : Type} [Field K] [CommRing A] [IsDomain A] [Field F] [Field L]
    [Algebra K A] [Algebra A F] [IsFractionRing A F]
    (div : ∀ x : K, ∀ n : ℕ, 0 < n → ∃ y, y^n = x)
    (h : F →+* RatFunc L) (x : F) (hx : ∀ b, h x ≠ algebraMap L (RatFunc L) b) :
    ∃ (_ : Algebra K L) (g : A →ₐ[K] FractionRing (Polynomial L)), Function.Injective g ∧
      ∃ c : A, ∀ b : L, g c ≠ algebraMap (Polynomial L) _ (C b) := by
  let u := h.comp (algebraMap A F)
  obtain ⟨v,hv⟩ := scalar_lift (u.comp (algebraMap K A)) div
  let := v.toAlgebra
  let T := FractionRing (Polynomial L)
  have hi := IsFractionRing.injective (Polynomial L) T
  let e : RatFunc L →+* T := IsFractionRing.lift hi
  have he (b : L) : e (algebraMap L (RatFunc L) b) = algebraMap (Polynomial L) T (C b) :=
    IsFractionRing.lift_algebraMap hi (C b)
  let g : A →ₐ[K] T := { e.comp u with
    commutes' := by
      intro a
      change e (u.comp (algebraMap K A) a) = _
      rw [← hv,he]
      rfl }
  obtain ⟨c,hc⟩ := regular_moving (A := A) h x hx
  refine ⟨inferInstance,g,e.injective.comp (h.injective.comp (IsFractionRing.injective A F)),
    c,fun b heq => hc b (e.injective ?_)⟩
  rw [he]
  exact heq

set_option maxHeartbeats 1000000 in
lemma field_curve (hline : H2) {K L : Type} [Field K] [Infinite K] [Field L]
    {Z : Scheme.{0}} [IsIntegral Z] (z : Z ⟶ Spec (.of K)) [LocallyOfFiniteType z]
    (div : ∀ x : K, ∀ n : ℕ, 0 < n → ∃ y, y^n = x)
    (h : Z.functionField →+* RatFunc L) (x : Z.functionField)
    (hx : ∀ b, h x ≠ algebraMap L (RatFunc L) b) : IsUniruled z := by
  let U : Z.Opens := (Z.affineCover.f (Z.affineCover.idx (genericPoint Z))).opensRange
  have hu : IsAffineOpen U := isAffineOpen_opensRange (Z.affineCover.f _)
  have : Nonempty U := ⟨⟨genericPoint Z,Z.affineCover.covers _⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen Z U hu
  let a := hu.isoSpec.inv ≫ U.ι
  let i := Spec.preimage (a ≫ z)
  let := i.hom.toAlgebra
  have ha : a ≫ z = Spec.map i := (Spec.map_preimage _).symm
  have hft : LocallyOfFiniteType (Spec.map i) := by rw [← ha];infer_instance
  have : Algebra.FiniteType K Γ(Z,U) := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp hft)
  obtain ⟨_,g,hg,c,hc⟩ := field_restrict (A := Γ(Z,U)) div h x hx
  exact generic_curve hline z a ha g hg c hc
end Ruling

namespace Ruling
open AlgebraicGeometry CategoryTheory Polynomial OMA.S_mo_370312
set_option maxHeartbeats 800000 in
lemma closed_ruling (hline : H2) {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] (f : X ⟶ Y) (y : Y) (hy : IsClosed {y})
    [IsIntegral (f.fiber y)] [LocallyOfFiniteType (f.fiberToSpecResidueField y)]
    {L : Type} [Field L] (h : (f.fiber y).functionField →+* RatFunc L)
    (x : (f.fiber y).functionField) (hx : ∀ b, h x ≠ algebraMap L (RatFunc L) b) :
    IsUniruled (f.fiberToSpecResidueField y) := by
  let e := residueFieldIsoBase p y hy
  have : Infinite (Y.residueField y) :=
    Infinite.of_injective (e.inv.hom : k → _) e.inv.hom.injective
  apply field_curve hline (K := Y.residueField y) (f.fiberToSpecResidueField y) _ h x hx
  intro a n hn
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (e.hom a : k) hn
  refine ⟨e.inv b,?_⟩
  change e.inv.hom b ^ n = a
  rw [← map_pow,hb]
  change (e.hom ≫ e.inv) a = _
  rw [e.hom_inv_id]
  rfl
end Ruling

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_mo_370312_R2.H2 := by
  intro h1 h2 k _ _ X Y pX pY f he hX hY sX sY projX projY surj conn sm nu x hx _ _ _ w _ _ hw z hz e _ _
  by_contra hn
  obtain ⟨y,hy,hi,L,hl,j,t,ht⟩ :=
    h1 k X Y pX pY f he hX hY sX sY projX projY surj conn sm x hx w hw z hz e hn
  have := sm y
  exact nu y (Ruling.closed_ruling h2 pY f y hy j t ht)

end OMA.R_mo_370312_R2_H2_R1
