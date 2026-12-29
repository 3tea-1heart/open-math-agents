import OMAStatements.S_mo_430668_c2

namespace OMA.P_mo_430668_c2
open OMA.S_mo_430668_c2
open HomogeneousLocalization
open AlgebraicGeometry CategoryTheory
theorem icl_of_dvd {D E : Type*} [CommRing D] [CommRing E] [IsDomain D] [IsDomain E] [IsIntegrallyClosed E]
    (i : D →+* E) (hi : Function.Injective i)
    (h : ∀ p q : D, q ≠ 0 → i q ∣ i p → q ∣ p) : IsIntegrallyClosed D := by
  rw [isIntegrallyClosed_iff (FractionRing D)]
  intro z hz
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := D) z
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hj : Function.Injective ((algebraMap E (FractionRing E)).comp i) :=
    (IsFractionRing.injective E (FractionRing E)).comp hi
  let φ : FractionRing D →+* FractionRing E := IsFractionRing.lift hj
  have h1 : IsIntegral E (φ (algebraMap D (FractionRing D) p / algebraMap D (FractionRing D) q)) := by
    obtain ⟨P, hP, hP0⟩ := hz
    refine ⟨P.map i, hP.map i, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap E (FractionRing E)).comp i = φ.comp (algebraMap D (FractionRing D)) := by
      ext x; simp [φ]
    rw [this, ← Polynomial.hom_eval₂, hP0, map_zero]
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff (FractionRing E)).mp inferInstance h1
  have h2 : i q ∣ i p := by
    refine ⟨y, IsFractionRing.injective E (FractionRing E) ?_⟩
    have hq' : (algebraMap E (FractionRing E)) (i q) ≠ 0 := by
      intro h0; exact hq0 (hj (by simpa using h0))
    rw [map_mul, hy]
    simp only [map_div₀, φ, IsFractionRing.lift_algebraMap, RingHom.comp_apply]
    field_simp
  obtain ⟨r, rfl⟩ := h p q hq0 h2
  refine ⟨r, ?_⟩
  have : algebraMap D (FractionRing D) q ≠ 0 := by simpa using hq0
  rw [map_mul]; field_simp

theorem away {A σ : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (f : A) (hf : f ∈ 𝒜 1) (hf0 : f ≠ 0) :
    IsDomain (Away 𝒜 f) ∧ IsIntegrallyClosed (Away 𝒜 f) := by
  have hle : Submonoid.powers f ≤ nonZeroDivisors A := powers_le_nonZeroDivisors_of_noZeroDivisors hf0
  have : IsDomain (Localization.Away f) := IsLocalization.isDomain_localization hle
  have : IsIntegrallyClosed (Localization.Away f) :=
    isIntegrallyClosed_of_isLocalization _ (Submonoid.powers f) hle
  let i : Away 𝒜 f →+* Localization.Away f := algebraMap (Away 𝒜 f) (Localization.Away f)
  have hi : Function.Injective i := HomogeneousLocalization.val_injective _
  have : IsDomain (Away 𝒜 f) := hi.isDomain i
  refine ⟨inferInstance, icl_of_dvd i hi ?_⟩
  intro p q hq hpq
  obtain ⟨n, P, hP, rfl⟩ := Away.mk_surjective 𝒜 hf p
  obtain ⟨m, Q, hQ, rfl⟩ := Away.mk_surjective 𝒜 hf q
  obtain ⟨w, hw⟩ := hpq
  obtain ⟨r, ⟨_, k, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers f) w
  have hw' : P * f ^ (m + k) = Q * r * f ^ n := by
    have : Localization.mk P (⟨f ^ n, n, rfl⟩ : Submonoid.powers f) = Localization.mk Q (⟨f ^ m, m, rfl⟩ : Submonoid.powers f) * Localization.mk r (⟨f ^ k, k, rfl⟩ : Submonoid.powers f) := by
      have := hw
      rw [← Localization.mk_eq_mk'] at this
      exact this
    rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at this
    obtain ⟨⟨_, c, rfl⟩, hc⟩ := this
    have := mul_left_cancel₀ (pow_ne_zero c hf0) hc
    simp only [Submonoid.coe_mul] at this
    rw [pow_add]; linear_combination this
  simp only [smul_eq_mul, mul_one] at hP hQ
  have hf' : ∀ k, f ^ k ∈ 𝒜 k := fun k => by simpa using SetLike.pow_mem_graded k hf
  have h3 : P * f ^ (m + k) = Q * f ^ n * (DirectSum.decompose 𝒜 r k : A) := by
    have h4 : P * f ^ (m + k) ∈ 𝒜 (m + n + k) := by
      have := SetLike.mul_mem_graded hP (hf' (m + k))
      convert this using 2; ring
    have h5 : Q * f ^ n ∈ 𝒜 (m + n) := SetLike.mul_mem_graded hQ (hf' n)
    have h6 := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 h5 (b := r) (j := k)
    rw [← h6, show Q * f ^ n * r = P * f ^ (m + k) by rw [hw']; ring,
      DirectSum.decompose_of_mem_same _ h4]
  refine ⟨Away.mk 𝒜 hf k (DirectSum.decompose 𝒜 r k : A) (by simp), hi ?_⟩
  rw [map_mul]
  have hv : ∀ z, i z = HomogeneousLocalization.val z := fun _ => rfl
  simp only [hv]
  rw [Away.val_mk, Away.val_mk, Away.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_mul, Submonoid.coe_one, one_mul]
  linear_combination h3
theorem transfer {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) (h : IsDomain A ∧ IsIntegrallyClosed A) :
    IsDomain B ∧ IsIntegrallyClosed B := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨e.symm.toMulEquiv.isDomain A, IsIntegrallyClosed.of_equiv e⟩

theorem normal_of_openImm {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f] (h : IsNormal Y) : IsNormal X :=
  fun x => transfer (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv (h (f x))

theorem normal_at {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f] (h : IsNormal X) (x : X) :
    IsDomain (Y.presheaf.stalk (f x)) ∧ IsIntegrallyClosed (Y.presheaf.stalk (f x)) :=
  transfer (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.symm (h x)

theorem normal_spec (D : Type) [CommRing D] [IsDomain D] [IsIntegrallyClosed D] :
    IsNormal (Spec (CommRingCat.of D)) := by
  intro x
  let y : PrimeSpectrum D := x
  have : IsDomain (Localization.AtPrime y.asIdeal) := inferInstance
  have : IsIntegrallyClosed (Localization.AtPrime y.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ y.asIdeal.primeCompl y.asIdeal.primeCompl_le_nonZeroDivisors
  exact transfer (Spec.stalkIso (CommRingCat.of D) y).commRingCatIsoToRingEquiv.symm ⟨inferInstance, inferInstance⟩

theorem spec_normal (D : Type) [CommRing D] (h : IsNormal (Spec (CommRingCat.of D))) (P : Ideal D) [hP : P.IsPrime] :
    IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P) := by
  let y : PrimeSpectrum D := ⟨P, hP⟩
  exact transfer (Spec.stalkIso (CommRingCat.of D) y).commRingCatIsoToRingEquiv (h y)

instance mapOpen {S T : Scheme} (f : S ⟶ T) [IsOpenImmersion f] : IsOpenImmersion (AffineSpace.map Unit f) :=
  MorphismProperty.of_isPullback (AffineSpace.isPullback_map f).flip inferInstance

theorem normal_A1 {S : Scheme} (𝒰 : S.AffineOpenCover)
    (h : ∀ i, IsDomain (𝒰.X i) ∧ IsIntegrallyClosed (𝒰.X i)) : IsNormal (AffineSpace Unit S) := by
  intro y
  obtain ⟨i, s, hs⟩ : ∃ i, ∃ s, 𝒰.f i s = (AffineSpace Unit S ↘ S) y := ⟨_, 𝒰.covers _⟩
  have := (h i).1
  have := (h i).2
  obtain ⟨z, -, rfl⟩ := Scheme.exists_preimage_of_isPullback (AffineSpace.isPullback_map (n := Unit) (𝒰.f i)).flip _ _ hs
  have h1 : IsNormal (AffineSpace Unit (Spec (𝒰.X i))) := by
    have : IsIntegrallyClosed (MvPolynomial Unit (𝒰.X i)) :=
      IsIntegrallyClosed.of_equiv (MvPolynomial.uniqueAlgEquiv (𝒰.X i) Unit).toRingEquiv.symm
    exact normal_of_openImm (AffineSpace.SpecIso Unit (𝒰.X i)).hom (normal_spec _)
  exact normal_at _ h1 z

theorem normal_total {L S : Scheme} (hS : IsNormal (AffineSpace Unit S)) (p : L ⟶ S) {ι : Type}
    (U : ι → S.Opens) (hU : (⨆ i, U i) = ⊤) (e : ∀ i, (p ⁻¹ᵁ U i).toScheme ⟶ AffineSpace Unit (U i).toScheme)
    [∀ i, IsIso (e i)] : IsNormal L := by
  intro x
  have : p x ∈ ⨆ i, U i := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp this
  have h1 : IsNormal (p ⁻¹ᵁ U i).toScheme :=
    normal_of_openImm (e i ≫ AffineSpace.map Unit (U i).ι) hS
  exact normal_at (p ⁻¹ᵁ U i).ι h1 ⟨x, hi⟩

section gen
variable {Q : Type} [CommRing Q] {a b c d : Q} {J : Ideal Q} (hJ : J = Ideal.span {a, d})
  (φ : Q →+* Polynomial (Polynomial ℂ)) (φa : φ a = Polynomial.X)
  (φb : φ b = Polynomial.C Polynomial.X * Polynomial.X)
  (φd : φ d = Polynomial.C (Polynomial.X ^ 3) * Polynomial.X)
  (φ0 : ∀ r : Q, ∃ z : ℂ, (φ r).coeff 0 = Polynomial.C z)
  (ac : a * c = b ^ 2) (ad : a * d = b * c)
include hJ φa φd φ0 in
open Polynomial in
/-- elements of `Iⁿ` have leading part in `ℂ[u³]` -/
theorem lead (n : ℕ) : ∀ r ∈ J ^ n, ∃ g : (ℂ[X])[X], φ r = X ^ n * g ∧ ∃ h : ℂ[X], g.coeff 0 = expand ℂ 3 h := by
  induction n with
  | zero =>
    intro r _
    obtain ⟨z, hz⟩ := φ0 r
    exact ⟨φ r, by simp, C z, by simp [hz]⟩
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro x hx y hy
      obtain ⟨g, hg, h, hh⟩ := ih x hx
      rw [hJ] at hy
      obtain ⟨s, t, rfl⟩ := Ideal.mem_span_pair.mp hy
      obtain ⟨z, hz⟩ := φ0 s
      obtain ⟨w, hw⟩ := φ0 t
      refine ⟨g * (φ s + φ t * C (X ^ 3)), ?_, h * (C z + C w * X), ?_⟩
      · rw [map_mul, map_add, map_mul, map_mul, φa, φd, hg]; ring
      · rw [Polynomial.mul_coeff_zero, Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, hh, hz, hw]; simp
    · rintro x y ⟨g, hg, h, hh⟩ ⟨g', hg', h', hh'⟩
      exact ⟨g + g', by rw [map_add, hg, hg']; ring, h + h', by simp [hh, hh']⟩

include hJ φa φb φd φ0 in
open Polynomial in
theorem noDvd (n k : ℕ) (r : Q) (hr : r ∈ J ^ n) (h : a ^ k * (b * a ^ n) = a ^ k * (a * r)) : False := by
  obtain ⟨g, hg, h', hh⟩ := lead hJ φ φa φd φ0 n r hr
  have h1 := congrArg φ h
  simp only [map_mul, map_pow, φa, φb, hg] at h1
  have h2 : (X : (ℂ[X])[X]) ^ (k + 1 + n) * C X = X ^ (k + 1 + n) * g := by linear_combination h1
  have h3 := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h2
  rw [← h3] at hh
  have h4 := congrArg (fun q => Polynomial.coeff q 1) hh
  simp [Polynomial.coeff_expand] at h4


theorem aT_mem (ha : a ∈ J) : (⟨Polynomial.monomial 1 a, reesAlgebra.monomial_mem.mpr (by rwa [pow_one])⟩ : reesAlgebra J) ∈ reesGrading J 1 := ⟨a, rfl⟩

include hJ φ φa φb φd φ0 ac ad in
theorem bad (ha : a ∈ J) (hd : d ∈ J) (h : ∀ (P : Ideal (Away (reesGrading J) (⟨Polynomial.monomial 1 a, reesAlgebra.monomial_mem.mpr (by rwa [pow_one])⟩ : reesAlgebra J))) [P.IsPrime],
    IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P)) : False := by
  have hf := aT_mem ha
  set f : reesAlgebra J := ⟨Polynomial.monomial 1 a, _⟩ with hfdef
  let e0 : Q → Away (reesGrading J) f := fun r =>
    Away.mk _ hf 0 ⟨Polynomial.monomial 0 r, reesAlgebra.monomial_mem.mpr (by simp)⟩ ⟨r, by simp⟩
  let e : Away (reesGrading J) f :=
    Away.mk _ hf 1 ⟨Polynomial.monomial 1 d, reesAlgebra.monomial_mem.mpr (by rwa [pow_one])⟩ ⟨d, by simp⟩
  have hinj := HomogeneousLocalization.val_injective (𝒜 := reesGrading J) (Submonoid.powers f)
  have v0 : ∀ r, HomogeneousLocalization.val (e0 r) = Localization.mk
      (⟨Polynomial.monomial 0 r, reesAlgebra.monomial_mem.mpr (by simp)⟩ : reesAlgebra J)
      (⟨f ^ 0, 0, rfl⟩ : Submonoid.powers f) := fun r => Away.val_mk _ _ _ _ _
  have v1 : HomogeneousLocalization.val e = Localization.mk
      (⟨Polynomial.monomial 1 d, reesAlgebra.monomial_mem.mpr (by rwa [pow_one])⟩ : reesAlgebra J)
      (⟨f ^ 1, 1, rfl⟩ : Submonoid.powers f) := Away.val_mk _ _ _ _ _
  have h1 : e0 b ^ 3 = e0 a ^ 3 * e := by
    apply hinj
    rw [val_mul, val_pow, val_pow, v0, v0, v1, Localization.mk_pow, Localization.mk_pow, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, Subtype.ext ?_⟩
    simp only [hfdef, Submonoid.coe_mul, Submonoid.coe_one, one_mul, pow_zero, SubmonoidClass.mk_pow, Subalgebra.coe_mul,
      Subalgebra.coe_pow, Subalgebra.coe_one, one_pow, pow_one, Polynomial.monomial_pow,
      Polynomial.monomial_mul_monomial, mul_one]
    congr 1
    grind
  have h2 : e0 b ∈ Ideal.span {e0 a} := by
    refine Ideal.mem_of_localization_maximal fun P hP => ?_
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    obtain ⟨h3, h4⟩ := h P
    rw [← IsIntegrallyClosed.pow_dvd_pow_iff (n := 3) (by norm_num), ← map_pow, ← map_pow, h1, map_mul]
    exact dvd_mul_right _ _
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp h2
  obtain ⟨n, s, hs, rfl⟩ := Away.mk_surjective _ hf w
  have h3 := congrArg HomogeneousLocalization.val hw
  rw [val_mul, v0, v0, Away.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h3
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := h3
  obtain ⟨r, hr⟩ := hs
  obtain ⟨s, hs'⟩ := s
  have hr' : s = Polynomial.monomial n r := by simpa using hr.symm
  subst hr'
  have hk' := congrArg (fun z : reesAlgebra J => (z : Polynomial Q).coeff (k + n)) hk
  simp only [hfdef, Submonoid.coe_mul, Submonoid.coe_one, one_mul, pow_zero, SubmonoidClass.mk_pow, Subalgebra.coe_mul,
      Subalgebra.coe_pow, Subalgebra.coe_one, one_pow, pow_one, Polynomial.monomial_pow,
      Polynomial.monomial_mul_monomial, mul_one] at hk'
  simp [Polynomial.coeff_monomial] at hk'
  exact noDvd hJ φ φa φb φd φ0 n k r (reesAlgebra.monomial_mem.mp hs') (by linear_combination -hk')

end gen
open Polynomial in
noncomputable def ψ : MvPolynomial (Fin 4) ℂ →+* (ℂ[X])[X] :=
  MvPolynomial.eval₂Hom (C.comp C) ![X, C X * X, C (X ^ 2) * X, C (X ^ 3) * X]

open Polynomial in
theorem ψ0 : ψ (MvPolynomial.X 0) = X := by simp [ψ]
open Polynomial in
theorem ψ1 : ψ (MvPolynomial.X 1) = C X * X := by simp [ψ]
open Polynomial in
theorem ψ2 : ψ (MvPolynomial.X 2) = C (X ^ 2) * X := by simp [ψ]
open Polynomial in
theorem ψ3 : ψ (MvPolynomial.X 3) = C (X ^ 3) * X := by simp [ψ]
open Polynomial in
theorem ψC (z : ℂ) : ψ (MvPolynomial.C z) = C (C z) := by simp [ψ]

theorem ψker : ∀ p ∈ (Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2,
    MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 2 ^ 2,
    MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2} :
      Ideal (MvPolynomial (Fin 4) ℂ)), ψ p = 0 := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl <;>
      simp only [map_sub, map_mul, map_pow, ψ0, ψ1, ψ2, ψ3] <;> ring
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]

open Polynomial in
noncomputable def φ : R →+* (ℂ[X])[X] := Ideal.Quotient.lift _ ψ ψker

theorem φmk (p : MvPolynomial (Fin 4) ℂ) : φ (Ideal.Quotient.mk _ p) = ψ p := Ideal.Quotient.lift_mk _ _ _

noncomputable def a : R := Ideal.Quotient.mk _ (MvPolynomial.X 0)
noncomputable def b : R := Ideal.Quotient.mk _ (MvPolynomial.X 1)
noncomputable def c : R := Ideal.Quotient.mk _ (MvPolynomial.X 2)
noncomputable def d : R := Ideal.Quotient.mk _ (MvPolynomial.X 3)

theorem ac : a * c = b ^ 2 := by
  rw [← sub_eq_zero]; unfold a b c
  rw [← map_mul, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)
theorem ad : a * d = b * c := by
  rw [← sub_eq_zero]; unfold a b c d
  rw [← map_mul, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

open Polynomial in
theorem φa : φ a = X := (φmk _).trans ψ0
open Polynomial in
theorem φb : φ b = C X * X := (φmk _).trans ψ1
open Polynomial in
theorem φd : φ d = C (X ^ 3) * X := (φmk _).trans ψ3

open Polynomial in
theorem φ0 (r : R) : ∃ z : ℂ, (φ r).coeff 0 = C z := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction p using MvPolynomial.induction_on with
  | C z => exact ⟨z, by rw [φmk, ψC, Polynomial.coeff_C_zero]⟩
  | add p q hp hq =>
    obtain ⟨z, hz⟩ := hp
    obtain ⟨w, hw⟩ := hq
    exact ⟨z + w, by rw [map_add, map_add, Polynomial.coeff_add, hz, hw, map_add]⟩
  | mul_X p i hp =>
    refine ⟨0, ?_⟩
    rw [map_mul, map_mul, Polynomial.mul_coeff_zero]
    have : (φ (Ideal.Quotient.mk _ (MvPolynomial.X i))).coeff 0 = 0 := by
      rw [φmk]
      fin_cases i
      · exact (congrArg (fun q => Polynomial.coeff q 0) ψ0).trans (by simp)
      · exact (congrArg (fun q => Polynomial.coeff q 0) ψ1).trans (by simp)
      · exact (congrArg (fun q => Polynomial.coeff q 0) ψ2).trans (by simp)
      · exact (congrArg (fun q => Polynomial.coeff q 0) ψ3).trans (by simp)
    rw [this, mul_zero, map_zero]

theorem irr : (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)).toIdeal ≤
    Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℂ)) := by
  intro p hp
  rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
  intro m hm
  by_contra hcon
  push Not at hcon
  have hm0 : m = 0 := by ext i; simpa using hcon i trivial
  subst hm0
  replace hp := (HomogeneousIdeal.mem_irrelevant_iff _ _).mp hp
  rw [GradedRing.proj_apply] at hp
  have h1 := MvPolynomial.decomposition.decompose'_apply p 0
  have h2 : MvPolynomial.homogeneousComponent 0 p = 0 := h1.symm.trans hp
  rw [MvPolynomial.homogeneousComponent_zero, MvPolynomial.C_eq_zero] at h2
  exact MvPolynomial.mem_support_iff.mp hm h2


theorem normal_P1A : IsNormal (AffineSpace Unit P1) := by
  refine normal_A1 (Proj.affineOpenCoverOfIrrelevantLESpan (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)
    (MvPolynomial.X : Fin 2 → _) (m := fun _ => 1) (fun i => MvPolynomial.isHomogeneous_X _ i)
    (fun _ => one_pos) irr) fun i => ?_
  exact away _ _ (MvPolynomial.isHomogeneous_X _ i) (MvPolynomial.X_ne_zero i)

theorem not_normal : ¬ IsNormal (blowUp I) := by
  intro h
  have ha : a ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hd : d ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  refine bad (J := I) rfl φ φa φb φd φ0 ac ad ha hd ?_
  exact fun P hP => @spec_normal _ _ (normal_of_openImm (Proj.awayι (reesGrading I) _ (aT_mem ha) one_pos) h) P hP

theorem sol : ¬ IsNormal (blowUp I) ∧ ¬ ∃ p : blowUp I ⟶ P1, IsLineBundle p := by
  refine ⟨not_normal, ?_⟩
  rintro ⟨p, ι, U, t, hU, h, -⟩
  exact not_normal (@normal_total _ _ normal_P1A p _ U hU _ h)

end OMA.P_mo_430668_c2

theorem OMA.solution : type_of% @OMA.S_mo_430668_c2.main := by
  exact OMA.P_mo_430668_c2.sol
