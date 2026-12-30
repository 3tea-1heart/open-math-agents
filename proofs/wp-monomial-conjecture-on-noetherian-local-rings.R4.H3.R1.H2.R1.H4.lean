import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H3_R1_H2_R1
import Mathlib

-- 改编自 lefttosolve2/open-math-agents (Apache-2.0)
-- proofs/SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R2.H3.R1.H2.R1.H4.lean
/-!
部分引理移植自 Google DeepMind Formal Papers 的 PaperLib 和 Tau Ceti，已按当前 Mathlib 版本改写。
Copyright (c) 2026 The PaperLib contributors and the Tau Ceti contributors.
Apache License 2.0. Sources
https://github.com/google-deepmind/formal-papers/tree/e40841e338ca701766205118b02a9f4339ceef94/PaperLib
https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti
-/

private theorem wittPSchar (p : ℕ) [Fact p.Prime] (m : ℕ) (k : Type*) [Field k] [CharP k p]
    [PerfectRing k p] : CharZero (MvPowerSeries (Fin m) (WittVector p k)) := by
  let W := WittVector p k
  have hW : CharZero W := by
    obtain ⟨q,hq⟩ := CharP.exists W
    rcases CharP.char_is_prime_or_zero W q with hq' | rfl
    · have he : (q : W) = 0 := CharP.cast_eq_zero W q
      have h : (q : k) = 0 := by
        rw [← map_natCast (WittVector.constantCoeff (p := p) (R := k)), he, map_zero]
      have hdiv := (CharP.cast_eq_zero_iff k p q).mp h
      have eq := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq').mp hdiv
      exact ((WittVector.irreducible (k := k) p).ne_zero ((congrArg (fun n : ℕ ↦ (n : W)) eq).trans he)).elim
    · exact CharP.charP_to_charZero _
  exact charZero_of_injective_ringHom
    (f := MvPowerSeries.C (σ := Fin m) (R := W)) MvPowerSeries.C_injective

instance mvDom {σ R : Type*} [CommRing R] [IsDomain R] :
    IsDomain (MvPowerSeries σ R) := NoZeroDivisors.to_isDomain _
section
open scoped PowerSeries nonZeroDivisors
open PowerSeries
variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma coeff_in_base (x : K⟦X⟧) (h : ∃ c : R⟦X⟧, c ≠ 0 ∧
    ∀ m : ℕ, ∃ y : R⟦X⟧, map (algebraMap R K) y = map (algebraMap R K) c * x ^ m)
    (n : ℕ) : ∃ r, algebraMap R K r = coeff n x := by
  classical
  let f := algebraMap R K
  let F := PowerSeries.map f
  let _ := F.toAlgebra
  have hi : IsAlmostIntegral R⟦X⟧ x := by
    obtain ⟨c,hc,H⟩ := h
    refine ⟨c, mem_nonZeroDivisors_iff_ne_zero.mpr hc, fun m ↦ ?_⟩
    rw [Algebra.smul_def]
    exact H m
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let a := PowerSeries.mk (fun i ↦ if hi : i < n then (ih i hi).choose else 0)
    have hh : X ^ n ∣ x - F a := by
      rw [X_pow_dvd_iff]
      intro m hm
      rw [map_sub, sub_eq_zero]
      exact (show coeff m (F a) = coeff m x by
        rw [show F = PowerSeries.map f from rfl, coeff_map]
        simp only [a, coeff_mk, dif_pos hm]
        exact (ih m hm).choose_spec).symm
    obtain ⟨z, hz⟩ := hh
    have hz0 : constantCoeff z = coeff n x := by
      have he := congrArg (coeff n) hz
      rw [map_sub, show F = PowerSeries.map f from rfl, coeff_map, show coeff n a = 0 by simp [a],
        map_zero, sub_zero] at he
      rw [he, ← coeff_zero_eq_constantCoeff_apply]
      simpa using (coeff_X_pow_mul z n 0).symm
    have ht : IsAlmostIntegral R⟦X⟧ (x - F a) :=
      (completeIntegralClosure R⟦X⟧ K⟦X⟧).sub_mem hi
        ((completeIntegralClosure R⟦X⟧ K⟦X⟧).algebraMap_mem a)
    obtain ⟨b, hb, hm⟩ := ht
    have hc : IsAlmostIntegral R (constantCoeff z) := by
      refine ⟨constantCoeff (divXPowOrder b), mem_nonZeroDivisors_iff_ne_zero.mpr
        (mt constantCoeff_divXPowOrder_eq_zero_iff.mp (mem_nonZeroDivisors_iff_ne_zero.mp hb)), ?_⟩
      intro m
      obtain ⟨y, hy⟩ := hm m
      rw [Algebra.smul_def, hz, mul_pow] at hy
      change F y = F b * ((X ^ n) ^ m * z ^ m) at hy
      have hprod : F y = X ^ (b.order.toNat + n * m) * (F (divXPowOrder b) * z ^ m) := by
        have hb' := congrArg F (X_pow_order_mul_divXPowOrder (f := b))
        rw [map_mul, map_pow, show F X = X from PowerSeries.map_X _] at hb'
        rw [hy, ← hb', pow_add, pow_mul]
        ring
      refine ⟨coeff (0 + (b.order.toNat + n*m)) y, ?_⟩
      rw [← coeff_map, hprod, coeff_X_pow_mul, coeff_zero_eq_constantCoeff_apply,
        map_mul, map_pow, Algebra.smul_def]
      rw [← coeff_zero_eq_constantCoeff_apply, show F = PowerSeries.map f from rfl, coeff_map,
        coeff_zero_eq_constantCoeff_apply]
    rw [← hz0]
    exact (isIntegrallyClosed_iff K).mp inferInstance hc.isIntegral

private theorem powerSeries_normal (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] : IsIntegrallyClosed R⟦X⟧ := by
  let K := FractionRing R
  let L := FractionRing K⟦X⟧
  let F := PowerSeries.map (algebraMap R K)
  let G := algebraMap K⟦X⟧ L
  have hi := (IsFractionRing.injective K⟦X⟧ L).comp
    (PowerSeries.map_injective _ (IsFractionRing.injective R K))
  let i : FractionRing R⟦X⟧ →+* L := IsFractionRing.lift (g := G.comp F) hi
  have hi' (a : R⟦X⟧) : i (algebraMap R⟦X⟧ _ a) = G (F a) := IsFractionRing.lift_algebraMap ..
  apply (isIntegrallyClosed_iff (FractionRing R⟦X⟧)).mpr
  intro x hx
  obtain ⟨c, hc, hn⟩ := hx.isAlmostIntegral
  have hc0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
  have h (n : ℕ) : ∃ a, G (F a) = G (F c) * i x ^ n := by
    obtain ⟨a, ha⟩ := hn n
    rw [Algebra.smul_def] at ha
    exact ⟨a, by rw [← hi', ha, map_mul, map_pow, hi']⟩
  have ht : IsAlmostIntegral K⟦X⟧ (i x) := by
    refine ⟨F c, mem_nonZeroDivisors_iff_ne_zero.mpr ?_, ?_⟩
    · exact fun hz ↦ hc0 ((PowerSeries.map_injective _ (IsFractionRing.injective R K)) (hz.trans (map_zero F).symm))
    · intro n
      obtain ⟨a,ha⟩ := h n
      rw [Algebra.smul_def]
      exact ⟨F a, ha⟩
  obtain ⟨y,hy⟩ := (isIntegrallyClosed_iff L).mp inferInstance ht.isIntegral
  have hy' : ∀ n : ℕ, ∃ a, F a = F c * y ^ n := by
    intro n
    obtain ⟨a,ha⟩ := h n
    exact ⟨a, (IsFractionRing.injective K⟦X⟧ L) (by rw [map_mul, map_pow, hy]; exact ha)⟩
  choose b hb using coeff_in_base y (R := R) ⟨c,hc0,hy'⟩
  refine ⟨PowerSeries.mk b, i.injective ?_⟩
  rw [hi', ← hy]
  apply congrArg G
  ext n
  rw [show F = PowerSeries.map (algebraMap R K) from rfl, coeff_map, coeff_mk, hb]

theorem mv_normal (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] (d : ℕ) : IsIntegrallyClosed (MvPowerSeries (Fin d) R) := by
  induction d with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPowerSeries.isEmptyEquiv (Fin 0) R).toRingEquiv.symm
  | succ d ih =>
    have := powerSeries_normal (MvPowerSeries (Fin d) R)
    exact IsIntegrallyClosed.of_equiv (MvPowerSeries.finSuccEquiv R d).toRingEquiv.symm
end

section
-- conductor
open Ideal IsLocalRing
open scoped nonZeroDivisors TensorProduct
universe u
namespace Primitive
noncomputable def mvPowerSeriesModPEquiv (W : Type u) [CommRing W] (d p : ℕ) :
    (MvPowerSeries (Fin d) W ⧸ Ideal.span {(p : MvPowerSeries (Fin d) W)}) ≃+*
      MvPowerSeries (Fin d) (W ⧸ Ideal.span {(p : W)}) := by
  let π : W →+* (W ⧸ Ideal.span {(p : W)}) := Ideal.Quotient.mk _
  let φ : MvPowerSeries (Fin d) W →+* MvPowerSeries (Fin d) (W ⧸ Ideal.span {(p : W)}) :=
    MvPowerSeries.map π
  have hφ_surj : Function.Surjective φ := fun g ↦ by
    choose f hf using fun α ↦ Ideal.Quotient.mk_surjective (MvPowerSeries.coeff α g)
    refine ⟨f, MvPowerSeries.ext fun α ↦ ?_⟩
    exact hf α
  have hker : RingHom.ker φ = Ideal.span {(p : MvPowerSeries (Fin d) W)} := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hf
      have hdiv : ∀ α : Fin d →₀ ℕ, ∃ c : W, MvPowerSeries.coeff α f = (p : W) * c :=
        fun α ↦ by
        have hc0 : π (MvPowerSeries.coeff α f) = 0 := by
          have h := congrArg (MvPowerSeries.coeff α) hf
          simpa [φ] using h
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hc0
        exact hc0
      choose c hc using hdiv
      let c' : MvPowerSeries (Fin d) W := c
      refine ⟨c', MvPowerSeries.ext fun α ↦ ?_⟩
      have hnat : (p : MvPowerSeries (Fin d) W) = MvPowerSeries.C (p : W) :=
        (map_natCast (MvPowerSeries.C (σ := Fin d) (R := W)) p).symm
      rw [hnat, MvPowerSeries.coeff_C_mul]
      exact hc α
    · rintro ⟨g, rfl⟩
      ext α
      dsimp only [φ]
      rw [MvPowerSeries.coeff_zero, MvPowerSeries.coeff_map,
        ← map_natCast (MvPowerSeries.C (σ := Fin d) (R := W)) p,
        MvPowerSeries.coeff_C_mul, map_mul]
      have hp0 : π (p : W) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (p : W)))
      rw [hp0, zero_mul]
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
set_option maxHeartbeats 2500000 in
private theorem conductor_over_fields {R S : Type u} [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [CharZero R] (p : ℕ) [Fact p.Prime] [IsDomain (R ⧸ Ideal.span {(p : R)})]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (K L : Type u) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [FaithfulSMul R S] [FaithfulSMul R L] [Algebra K L] [IsScalarTower R K L]
    (hinj : Function.Injective (algebraMap R S)) :
    ∃ (θ : S) (g : R) (a : ℕ),
      (minpoly R θ).Monic ∧
      1 ≤ (minpoly R θ).natDegree ∧
      RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial R →+* S) =
        Ideal.span {minpoly R θ} ∧
      IsSMulRegular (R ⧸ Ideal.span {(p : R)}) g ∧
      g ≠ 0 ∧
      ∀ s : S, algebraMap R S ((p : R) ^ a * g) * s ∈ Algebra.adjoin R ({θ} : Set S) := by
  classical

  have hK_char0 : CharZero K :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have hRS_int : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S

  have hclear_L : ∀ x : L, ∃ (s : S) (r : R), r ≠ 0 ∧
      x = algebraMap S L s / algebraMap R L r := by
    intro x
    obtain ⟨s, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := S) x
    have ht_int : IsIntegral R t := hRS_int.isIntegral t
    let q := minpoly R t
    have hq_ne : q ≠ 0 := minpoly.ne_zero ht_int
    have hq_c0 : q.coeff 0 ≠ 0 := by
      intro h0
      have hdvd : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr h0
      obtain ⟨q', hq'⟩ := hdvd
      have hq'_ne : q' ≠ 0 := fun h ↦ hq_ne (by rw [hq', h, mul_zero])
      have heval : t * Polynomial.aeval t q' = 0 := by
        have h1 : Polynomial.aeval t q = 0 := minpoly.aeval R t
        rw [hq', map_mul, Polynomial.aeval_X] at h1
        exact h1
      have hq'_zero : Polynomial.aeval t q' = 0 :=
        (mul_eq_zero.mp heval).resolve_left (nonZeroDivisors.ne_zero ht)
      have hq_dvd : q ∣ q' := (minpoly.isIntegrallyClosed_dvd_iff ht_int q').mp hq'_zero
      have hdeg_le : q.natDegree ≤ q'.natDegree := Polynomial.natDegree_le_of_dvd hq_dvd hq'_ne
      have hdeg_eq : q.natDegree = q'.natDegree + 1 := by
        rw [hq', Polynomial.natDegree_X_mul hq'_ne]
      omega
    obtain ⟨q', hq'⟩ :
        ∃ q' : Polynomial R, q = Polynomial.C (q.coeff 0) + Polynomial.X * q' := by
      refine ⟨q.divX, ?_⟩
      simpa only [add_comm] using (Polynomial.X_mul_divX_add q).symm
    have hmul_eq : t * (-Polynomial.aeval t q') = algebraMap R S (q.coeff 0) := by
      have h1 : Polynomial.aeval t q = 0 := minpoly.aeval R t
      rw [hq', map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h1
      linear_combination -h1
    refine ⟨s * (-Polynomial.aeval t q'), q.coeff 0, hq_c0, ?_⟩
    have htL : algebraMap S L t ≠ 0 :=
      fun h ↦ nonZeroDivisors.ne_zero ht (IsFractionRing.injective S L (by rw [h, map_zero]))
    have hrL : algebraMap R L (q.coeff 0) ≠ 0 :=
      fun h ↦ hq_c0 (FaithfulSMul.algebraMap_injective R L (by rw [h, map_zero]))
    rw [div_eq_div_iff htL hrL, ← map_mul, mul_assoc, mul_comm (-Polynomial.aeval t q') t,
      hmul_eq, IsScalarTower.algebraMap_apply R S L, map_mul]

  have hKL_fin : Module.Finite K L := by
    obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R) (M := S)
    have hs_L : ∀ s : S,
        algebraMap S L s ∈ Submodule.span K (G.image (algebraMap S L) : Set L) := by
      intro s
      have hs_mem : s ∈ Submodule.span R (G : Set S) := hG ▸ Submodule.mem_top
      induction hs_mem using Submodule.span_induction with
      | mem g hg =>
        exact Submodule.subset_span (by rw [Finset.coe_image]; exact ⟨g, hg, rfl⟩)
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha =>
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R S L,
          IsScalarTower.algebraMap_apply R K L, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ ha
    refine Module.Finite.of_fg_top ⟨G.image (algebraMap S L), eq_top_iff.mpr fun x _ ↦ ?_⟩
    obtain ⟨s, r, hr, rfl⟩ := hclear_L x
    rw [div_eq_mul_inv, mul_comm, IsScalarTower.algebraMap_apply R K L, ← map_inv₀,
      ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hs_L s)
  have hKL_int : Algebra.IsIntegral K L := Algebra.IsIntegral.of_finite K L
  have hKL_sep : Algebra.IsSeparable K L := Algebra.IsSeparable.of_integral K L

  obtain ⟨θ₀, hθ₀⟩ := Field.exists_primitive_element K L
  obtain ⟨θ, r₀, hr₀, hθ₀_eq⟩ := hclear_L θ₀
  have hθ_gen : IntermediateField.adjoin K ({algebraMap S L θ} : Set L) = ⊤ := by
    rw [eq_top_iff, ← hθ₀, IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy, hθ₀_eq, div_eq_mul_inv, mul_comm,
      IsScalarTower.algebraMap_apply R K L, ← map_inv₀, ← Algebra.smul_def]
    exact IntermediateField.smul_mem
      (IntermediateField.adjoin K ({algebraMap S L θ} : Set L))
      (x := (algebraMap R K r₀)⁻¹)
      (IntermediateField.subset_adjoin K ({algebraMap S L θ} : Set L)
        (Set.mem_singleton (algebraMap S L θ)))
  have hθ_int : IsIntegral R θ := hRS_int.isIntegral θ
  have hF_monic : (minpoly R θ).Monic := minpoly.monic hθ_int
  have hF_deg : 1 ≤ (minpoly R θ).natDegree := by
    by_contra hlt
    have h0 : (minpoly R θ).natDegree = 0 := by omega
    have h1 : minpoly R θ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF_monic h0
    have hzero := minpoly.aeval R θ
    rw [h1, map_one] at hzero
    exact one_ne_zero hzero
  have hF_ker : RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial R →+* S) =
      Ideal.span {minpoly R θ} := minpoly.ker_eval hθ_int

  have hmult_adjoin : ∀ s : S, ∃ d : R, d ≠ 0 ∧
      algebraMap R S d * s ∈ Algebra.adjoin R ({θ} : Set S) := by
    intro s
    have hmem : algebraMap S L s ∈ Algebra.adjoin K ({algebraMap S L θ} : Set L) := by
      have h1 : algebraMap S L s ∈
          (IntermediateField.adjoin K ({algebraMap S L θ} : Set L)).toSubalgebra := by
        rw [hθ_gen]; trivial
      rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        fun _ _ ↦ (hKL_int.isIntegral _).isAlgebraic] at h1
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨Q, hQ⟩ := hmem
    have hcoeff : ∀ i : ℕ, ∃ (a b : R), b ≠ 0 ∧
        Q.coeff i = algebraMap R K a / algebraMap R K b := fun i ↦ by
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) (Q.coeff i)
      exact ⟨a, b, nonZeroDivisors.ne_zero hb, hab.symm⟩
    choose a b hb hQb using hcoeff
    let d : R := ∏ i ∈ Finset.range (Q.natDegree + 1), b i
    have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb i
    have hclear_i : ∀ i ∈ Finset.range (Q.natDegree + 1),
        ∃ c : R, algebraMap R K d * Q.coeff i = algebraMap R K c := fun i hi ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem b hi
      refine ⟨q * a i, ?_⟩
      have hbi : algebraMap R K (b i) ≠ 0 :=
        fun h ↦ hb i (IsFractionRing.injective R K (by rw [h, map_zero]))
      dsimp only [d]
      rw [hq, map_mul, hQb i, map_mul]
      have hcancel : algebraMap R K (b i) * algebraMap R K q *
          (algebraMap R K (a i) / algebraMap R K (b i)) =
          algebraMap R K q *
            (algebraMap R K (a i) / algebraMap R K (b i) * algebraMap R K (b i)) := by ring
      rw [hcancel, div_mul_cancel₀ _ hbi]
    choose c hc using fun i : Fin (Q.natDegree + 1) ↦ hclear_i i.val (Finset.mem_range.mpr i.isLt)
    let rhs : S := ∑ i : Fin (Q.natDegree + 1), algebraMap R S (c i) * θ ^ (i : ℕ)
    refine ⟨d, hd_ne, ?_⟩
    have heq : algebraMap R S d * s = rhs := by
      apply IsFractionRing.injective S L
      have hQ' : Polynomial.aeval (algebraMap S L θ) Q = algebraMap S L s := hQ
      rw [map_mul, ← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L,
        ← hQ', Polynomial.aeval_eq_sum_range, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range,
        map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, hc i, map_mul, map_pow,
        ← IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply R S L]
    rw [heq]
    let T := Algebra.adjoin R ({θ} : Set S)
    have hθT : θ ∈ T := Algebra.subset_adjoin (Set.mem_singleton θ)
    exact T.sum_mem fun i _ ↦ T.mul_mem (T.algebraMap_mem (c i)) (T.pow_mem hθT (i : ℕ))

  let I_c : Ideal R :=
    { carrier := { r : R | ∀ s : S, algebraMap R S r * s ∈ Algebra.adjoin R ({θ} : Set S) }
      add_mem' := fun {r₁ r₂} h₁ h₂ s ↦ by
        rw [map_add, add_mul]; exact Subalgebra.add_mem _ (h₁ s) (h₂ s)
      zero_mem' := fun s ↦ by rw [map_zero, zero_mul]; exact Subalgebra.zero_mem _
      smul_mem' := fun c {r} hr s ↦ by
        rw [smul_eq_mul, map_mul, mul_assoc]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) (hr s) }
  have hIc_nonzero : ∃ h₀ ∈ I_c, h₀ ≠ 0 := by
    obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R) (M := S)
    choose d hd_ne hd_mem using hmult_adjoin
    refine ⟨∏ g ∈ G, d g, fun s ↦ ?_, Finset.prod_ne_zero_iff.mpr fun g _ ↦ hd_ne g⟩
    have hs : s ∈ Submodule.span R (G : Set S) := hG ▸ Submodule.mem_top
    induction hs using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem d hg
      rw [hq, map_mul, mul_comm (algebraMap R S (d g)), mul_assoc]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ q) (hd_mem g)
    | zero => rw [mul_zero]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Subalgebra.add_mem _ hx hy
    | smul c x _ hx =>
      rw [Algebra.smul_def, mul_left_comm]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) hx
  obtain ⟨h₀, hh₀_mem, hh₀_ne⟩ := hIc_nonzero
  have hp : ¬ IsUnit (p : R) := by
    intro h
    have h0 : Ideal.Quotient.mk (Ideal.span {(p : R)}) (p : R) = 0 :=
      Ideal.Quotient.mk_singleton_self _
    exact (h.map (Ideal.Quotient.mk (Ideal.span {(p : R)}))).ne_zero h0
  obtain ⟨g,he,hg⟩ := (FiniteMultiplicity.of_not_isUnit hp hh₀_ne).exists_eq_pow_mul_and_not_dvd
  have hg0 : Ideal.Quotient.mk (Ideal.span {(p : R)}) g ≠ 0 := by
    rwa [Ne,Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨θ,g,multiplicity (p : R) h₀,hF_monic,hF_deg,hF_ker,?_,?_,?_⟩
  · intro x y h
    exact mul_left_cancel₀ hg0 h
  · exact fun h ↦ hg (by rw [h]; exact dvd_zero _)
  · rw [← he]
    exact hh₀_mem
theorem exists_primitive_minpoly_conductor {R S : Type u} [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [CharZero R] (p : ℕ) [Fact p.Prime] [IsDomain (R ⧸ Ideal.span {(p : R)})]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S)) :
    ∃ (θ : S) (g : R) (a : ℕ),
      (minpoly R θ).Monic ∧
      1 ≤ (minpoly R θ).natDegree ∧
      RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial R →+* S) =
        Ideal.span {minpoly R θ} ∧
      IsSMulRegular (R ⧸ Ideal.span {(p : R)}) g ∧
      g ≠ 0 ∧
      ∀ s : S, algebraMap R S ((p : R) ^ a * g) * s ∈ Algebra.adjoin R ({θ} : Set S) := by
  classical

  have : FaithfulSMul R S :=
    ⟨fun h ↦ hinj (by simpa only [Algebra.smul_def, mul_one] using h 1)⟩
  let K := FractionRing R
  let L := FractionRing S
  have : FaithfulSMul R L := inferInstance
  let _ : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  exact conductor_over_fields (R := R) (S := S) p K L hinj

theorem specialize : ∀ (p m : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    (S : Type) [CommRing S] [IsDomain S]
    [Algebra (MvPowerSeries (Fin m) (WittVector p k)) S]
    [Module.Finite (MvPowerSeries (Fin m) (WittVector p k)) S],
    let R := MvPowerSeries (Fin m) (WittVector p k)
    Function.Injective (algebraMap R S) → 
    ∃ (θ : S) (g : R) (a : ℕ),
      (minpoly R θ).Monic ∧
      1 ≤ (minpoly R θ).natDegree ∧
      RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial R →+* S) =
        Ideal.span {minpoly R θ} ∧
      IsSMulRegular (R ⧸ Ideal.span {(p : R)}) g ∧
      g ≠ 0 ∧
      ∀ s : S, algebraMap R S ((p : R) ^ a * g) * s ∈ Algebra.adjoin R ({θ} : Set S) := by
  intro p m _ k _ _ _ S _ _ _ _ R hinj
  let W := WittVector p k
  have hq : IsDomain (W ⧸ Ideal.span {(p : W)}) :=
    (WittVector.quotientPEquiv (k := k) (p := p)).injective.isDomain
      (WittVector.quotientPEquiv (k := k) (p := p)).toRingHom
  have hd : IsDomain (R ⧸ Ideal.span {(p : R)}) :=
    (mvPowerSeriesModPEquiv W m p).injective.isDomain (mvPowerSeriesModPEquiv W m p).toRingHom
  have : CharZero R := wittPSchar p m k
  have hn : IsIntegrallyClosed R := mv_normal W m
  exact exists_primitive_minpoly_conductor p hinj
end Primitive
end

theorem OMA.solution : OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H3_R1_H2_R1.H4 := Primitive.specialize
