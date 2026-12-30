import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H3_R1_H2_R1
import Mathlib

-- 改编自 lefttosolve2/open-math-agents (Apache-2.0)
-- proofs/SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R2.H3.R1.H2.R1.H1.lean
/-!
部分引理移植自 Google DeepMind Formal Papers 的 PaperLib 和 Tau Ceti，已按当前 Mathlib 版本改写。
Copyright (c) 2026 The PaperLib contributors and the Tau Ceti contributors.
Apache License 2.0. Sources
https://github.com/google-deepmind/formal-papers/tree/e40841e338ca701766205118b02a9f4339ceef94/PaperLib
https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti
-/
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

theorem bcm_mem_jacobson {A : Type*} [CommRing A] {x : A} :
    x ∈ Ring.jacobson A ↔ ∀ y : A, IsUnit (x * y + 1) := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot]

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


section
-- units
namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]


theorem sub_coeff_zero (x y : WittVector p R) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
  map_sub (constantCoeff (p := p) (R := R)) x y

end WittVector
end

section
-- tilt
namespace PreTilt

variable {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]


theorem ext {f g : PreTilt O p} (h : ∀ n, coeff n f = coeff n g) : f = g :=
  Perfection.ext h
end PreTilt
namespace PreTilt

variable {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]

@[simp]
theorem isUnit_iff_coeff_zero {x : PreTilt O p} : IsUnit x ↔ IsUnit (PreTilt.coeff 0 x) := by
  refine ⟨fun hx ↦ hx.map (PreTilt.coeff 0), fun hx ↦ ?_⟩
  have hunit (n : ℕ) : IsUnit (PreTilt.coeff n x) :=
    (isUnit_pow_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).mp
      (Perfection.coeffMonoidHom_pow_p_pow_self x n ▸ hx)
  let y : PreTilt O p :=
    ⟨fun n ↦ ↑(hunit n).unit⁻¹, fun n ↦ (hunit n).mul_right_inj.mp <| by
      rw [← coeff_pow_p x n, ← mul_pow, (hunit (n + 1)).mul_val_inv, one_pow, coeff_pow_p,
        (hunit n).mul_val_inv]⟩
  have hy (n : ℕ) : PreTilt.coeff n y = ↑(hunit n).unit⁻¹ := rfl
  exact isUnit_iff_exists_inv.mpr ⟨y, ext fun n ↦ by
    rw [map_mul, map_one, hy, (hunit n).mul_val_inv]⟩

end PreTilt
end

section
-- AdicCompletion.Pow
variable {R : Type*} [CommRing R] {I J : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]

theorem IsHausdorff.of_pow_le [IsHausdorff I M] {k : ℕ} (hJI : J ^ k ≤ I) : IsHausdorff J M where
  haus' x hx := IsHausdorff.haus' (I := I) x fun m ↦
    (hx (k * m)).mono (Submodule.smul_mono_left ((pow_mul J k m).le.trans
      (Ideal.pow_right_mono hJI m)))

theorem IsHausdorff.of_le [IsHausdorff I M] (h : J ≤ I) : IsHausdorff J M :=
  .of_pow_le (I := I) ((pow_one J).trans_le h)

theorem IsPrecomplete.of_pow_le_of_pow_le [IsPrecomplete I M] {k l : ℕ} (hJI : J ^ k ≤ I)
    (hIJ : I ^ l ≤ J) : IsPrecomplete J M := by
  have pow_mul_le {A B : Ideal R} {a : ℕ} (h : A ^ a ≤ B) (m : ℕ) : A ^ ((a + 1) * m) ≤ B ^ m :=
    (pow_mul A (a + 1) m).le.trans
      (Ideal.pow_right_mono ((Ideal.pow_le_pow_right a.le_succ).trans h) m)
  refine ⟨fun f hf ↦ ?_⟩

  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun m ↦ f ((k + 1) * m)) fun {m n} hmn ↦
    (hf (Nat.mul_le_mul_left _ hmn)).mono (Submodule.smul_mono_left (pow_mul_le hJI m))
  exact ⟨L, fun m ↦ (hf ((Nat.le_mul_of_pos_left m l.succ_pos).trans
    (Nat.le_mul_of_pos_left _ k.succ_pos))).trans
    ((hL ((l + 1) * m)).mono (Submodule.smul_mono_left (pow_mul_le hIJ m)))⟩

theorem IsAdicComplete.of_pow_le_of_pow_le [IsAdicComplete I M] {k l : ℕ} (hJI : J ^ k ≤ I)
    (hIJ : I ^ l ≤ J) : IsAdicComplete J M where
  toIsHausdorff := .of_pow_le hJI
  toIsPrecomplete := .of_pow_le_of_pow_le hJI hIJ

theorem IsHausdorff.pow [IsHausdorff I M] {n : ℕ} (hn : n ≠ 0) : IsHausdorff (I ^ n) M :=
  .of_le (Ideal.pow_le_self hn)

theorem IsPrecomplete.pow [IsPrecomplete I M] (n : ℕ) : IsPrecomplete (I ^ n) M := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero, Ideal.one_eq_top]
    exact IsPrecomplete.top M
  exact .of_pow_le_of_pow_le (I := I) ((pow_one _).trans_le (Ideal.pow_le_self hn)) le_rfl

theorem IsAdicComplete.pow [IsAdicComplete I M] {n : ℕ} (hn : n ≠ 0) :
    IsAdicComplete (I ^ n) M where
  toIsHausdorff := .pow hn
  toIsPrecomplete := .pow n
end

section
-- AdicCompletion.Principal
open AdicCompletion Finset

variable {R : Type*} [CommRing R] {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]

theorem IsAdicComplete.exists_smodEq_sum_range [IsAdicComplete I M] {r : R} (hr : r ∈ I)
    (c : ℕ → M) : ∃ L : M, ∀ n,
      (∑ j ∈ range n, r ^ j • c j) ≡ L [SMOD (Ideal.span {r} ^ n • ⊤ : Submodule R M)] := by
  let s (k n : ℕ) : M := ∑ j ∈ range n, r ^ j • c (k + j)
  have hc (k : ℕ) : IsAdicCauchy I M (s k) := by
    rw [isAdicCauchy_iff]
    intro n
    rw [SModEq.sub_mem]
    simp only [s, sum_range_succ, sub_add_cancel_left]
    exact Submodule.neg_mem _ (Submodule.smul_mem_smul (Ideal.pow_mem_pow hr n) trivial)

  choose L hL using fun k ↦ IsPrecomplete.prec' (I := I) (s k) (hc k)
  have hsplit (n m : ℕ) : s 0 (n + m) = s 0 n + r ^ n • s n m := by
    simp only [s, sum_range_add, smul_sum, zero_add, pow_add, mul_smul]

  have htail (n : ℕ) : L 0 = s 0 n + r ^ n • L n := by
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro m
    have h := (hL 0 (n + m)).mono
      (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_left m n)))
    rw [hsplit] at h
    exact h.symm.trans ((SModEq.refl (s 0 n)).add ((hL n m).smul (r ^ n)))
  refine ⟨L 0, fun n ↦ ?_⟩
  rw [htail n, SModEq.sub_mem]
  simp only [s, zero_add, sub_add_cancel_left]
  exact Submodule.neg_mem _ (Submodule.smul_mem_smul
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self r) n) trivial)

theorem IsAdicComplete.span_singleton_of_mem [IsAdicComplete I M] {r : R} (hr : r ∈ I) :
    IsAdicComplete (Ideal.span {r}) M where
  toIsHausdorff := IsHausdorff.of_le (I.span_singleton_le_iff_mem.mpr hr)
  toIsPrecomplete := by
    classical
    refine ⟨fun f hf ↦ ?_⟩
    have hd (n : ℕ) : ∃ c : M, r ^ n • c = f (n + 1) - f n := by
      have h := SModEq.sub_mem.mp (hf (Nat.le_succ n)).symm
      simpa only [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and] using h
    choose c hc using hd
    obtain ⟨L, hL⟩ := IsAdicComplete.exists_smodEq_sum_range hr c
    have htel (n : ℕ) : ∑ j ∈ range n, r ^ j • c j = f n - f 0 := by
      simp only [hc]
      exact sum_range_sub f n
    refine ⟨L + f 0, fun n ↦ ?_⟩
    have h := (hL n).add (SModEq.refl (f 0))
    simpa only [htel, sub_add_cancel] using h

theorem IsAdicComplete.span_singleton_of_dvd {π r : R}
    [IsAdicComplete (Ideal.span {π}) M] (h : π ∣ r) :
    IsAdicComplete (Ideal.span {r}) M :=
  .span_singleton_of_mem (Ideal.mem_span_singleton.mpr h)

instance IsAdicComplete.span_singleton_zero : IsAdicComplete (Ideal.span {(0 : R)}) M := by
  rw [Ideal.span_singleton_eq_bot.mpr rfl]
  infer_instance

theorem IsAdicComplete.not_isUnit_of_mem [Nontrivial R] [IsAdicComplete I R] {x : R}
    (hx : x ∈ I) : ¬IsUnit x := fun h ↦
  bot_ne_top <| Ideal.jacobson_eq_top_iff.mp <|
    Ideal.eq_top_of_isUnit_mem _ (by
      simpa only [Ideal.jacobson_bot] using IsAdicComplete.le_jacobson_bot I hx) h
end

section
-- Perfectoid
open Ideal
open scoped nonZeroDivisors

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

class IsIntegralPerfectoid : Prop where

  exists_adic_element : ∃ π : A, π ^ p ∣ (p : A) ∧ IsAdicComplete (span {π}) A

  frobenius_surjective : Function.Surjective fun x : ModP A p ↦ x ^ p

  theta_kernel_principal : ∀ (hp : ¬IsUnit (p : A)) (hc : IsAdicComplete (span {(p : A)}) A),
    letI : Fact (¬IsUnit (p : A)) := ⟨hp⟩
    letI := hc
    (RingHom.ker (WittVector.fontaineTheta A p)).IsPrincipal

namespace IsIntegralPerfectoid

section Basic

variable {p A} [IsIntegralPerfectoid p A]

instance isAdicComplete_span_natCast : IsAdicComplete (span {(p : A)}) A := by
  obtain ⟨π, hπ, hc⟩ := exists_adic_element (p := p) (A := A)
  exact .span_singleton_of_dvd ((dvd_pow_self π (Fact.out : p.Prime).ne_zero).trans hπ)

theorem not_isUnit_natCast [Nontrivial A] : ¬IsUnit (p : A) :=
  IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self (p : A))

theorem isPrincipal_ker_fontaineTheta [Fact ¬IsUnit (p : A)] :
    (RingHom.ker (WittVector.fontaineTheta A p)).IsPrincipal :=
  theta_kernel_principal Fact.out inferInstance

theorem exists_natCast_dvd_sub_pow (x : A) : ∃ y, (p : A) ∣ x - y ^ p := by
  obtain ⟨y, hy⟩ := frobenius_surjective (p := p) (Ideal.Quotient.mk (span {(p : A)}) x)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨y, mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
  rw [map_pow]
  exact hy.symm

theorem surjective_fontaineTheta [Fact ¬IsUnit (p : A)] :
    Function.Surjective (WittVector.fontaineTheta A p) :=
  _root_.surjective_fontaineTheta (frobenius_surjective (p := p) (A := A))

end Basic
end IsIntegralPerfectoid
end TauCeti.Perfectoid
end

section
-- completion
namespace AdicCompletion

variable {R : Type*} [CommRing R] {I : Ideal R}

theorem ker_evalₐ_eq_map_pow (fg : I.FG) (n : ℕ) :
    RingHom.ker (evalₐ I n) = (I ^ n).map (algebraMap R (AdicCompletion I R)) := by
  ext x
  trans x ∈ (eval I R n).ker
  · have eq : (I ^ n • ⊤ : Ideal R) = I ^ n := by simp
    rw [RingHom.mem_ker, ← factor_eval_eq_evalₐ I x eq.le, LinearMap.mem_ker]

    exact map_eq_zero_iff _ (Ideal.quotientEquivAlgOfEq R eq).injective
  · simp [← pow_smul_top_eq_ker_eval fg, Ideal.smul_top_eq_map]

noncomputable def quotientMapPowAlgEquiv (fg : I.FG) (n : ℕ) :
    (AdicCompletion I R ⧸ (I ^ n).map (algebraMap R (AdicCompletion I R))) ≃ₐ[R] R ⧸ I ^ n :=
  (Ideal.quotientEquivAlgOfEq R (ker_evalₐ_eq_map_pow fg n).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (surjective_evalₐ I n))

@[simp]
theorem quotientMapPowAlgEquiv_mk (fg : I.FG) (n : ℕ) (x : AdicCompletion I R) :
    quotientMapPowAlgEquiv fg n (Ideal.Quotient.mk _ x) = evalₐ I n x := by
  simp [quotientMapPowAlgEquiv]

@[simp]
theorem algebraMap_mem_map_pow_iff (n : ℕ) {x : R} :
    algebraMap R (AdicCompletion I R) x ∈ (I ^ n).map (algebraMap R (AdicCompletion I R)) ↔
      x ∈ I ^ n := by
  refine ⟨fun h ↦ ?_, Ideal.mem_map_of_mem _⟩
  have hker : (I ^ n).map (algebraMap R (AdicCompletion I R)) ≤ RingHom.ker (evalₐ I n) := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    simp [algebraMap_apply, Ideal.Quotient.eq_zero_iff_mem, hy]
  simpa [algebraMap_apply, Ideal.Quotient.eq_zero_iff_mem] using hker h

theorem exists_sub_algebraMap_mem_map_pow (fg : I.FG) (n : ℕ) (x : AdicCompletion I R) :
    ∃ y : R, x - algebraMap R (AdicCompletion I R) y ∈
      (I ^ n).map (algebraMap R (AdicCompletion I R)) := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
  refine ⟨y, ?_⟩
  rw [← ker_evalₐ_eq_map_pow fg, RingHom.mem_ker, map_sub, ← hy]
  exact sub_eq_zero.mpr (evalₐ_of I n y).symm

end AdicCompletion
end

section
-- direct limit
open IsLocalRing Polynomial MvPolynomial

universe u v w

namespace DirectSummand

section DirectLimitFlat

variable {R : Type u} [CommRing R]
variable {ι : Type w} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
variable (G : ι → Type v) [∀ i, CommRing (G i)] [∀ i, Algebra R (G i)]
variable (f : ∀ i j, i ≤ j → G i →ₐ[R] G j) [DirectedSystem G (fun i j h ↦ f i j h)]

noncomputable abbrev ringDirectLimitAlgebra :
    Algebra R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) :=
  ((Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) (Classical.arbitrary ι)).comp
    (algebraMap R (G (Classical.arbitrary ι)))).toAlgebra

omit [DirectedSystem G fun i j h ↦ ⇑(f i j h)] in
lemma ringDirectLimit_of_algebraMap (i : ι) (r : R) :
    let _ := ringDirectLimitAlgebra G f
    Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (algebraMap R (G i) r) =
      algebraMap R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) r := by
  let _ := ringDirectLimitAlgebra G f
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨k, hik, hi₀k⟩ := directed_of (· ≤ ·) i i₀
  calc Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (algebraMap R (G i) r)
      = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) k
          ((f i k hik) (algebraMap R (G i) r)) :=
        (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) hik _).symm
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) k (algebraMap R (G k) r) := by
        rw [(f i k hik).commutes]
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) k
          ((f i₀ k hi₀k) (algebraMap R (G i₀) r)) := by
        rw [(f i₀ k hi₀k).commutes]
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i₀ (algebraMap R (G i₀) r) :=
        Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) hi₀k _
    _ = algebraMap R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) r := rfl

omit [DirectedSystem G fun i j h ↦ ⇑(f i j h)] in
lemma ringDirectLimit_of_smul (i : ι) (r : R) (x : G i) :
    let _ := ringDirectLimitAlgebra G f
    Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (r • x) =
      r • Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i x := by
  let _ := ringDirectLimitAlgebra G f
  dsimp only
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ringDirectLimit_of_algebraMap G f i r]

omit [DirectedSystem G fun i j h ↦ ⇑(f i j h)] in

lemma ringDirectLimit_exists_common_stage :
    ∀ {l : ℕ} (x : Fin l → Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)),
      ∃ (i : ι) (y : Fin l → G i),
        ∀ a : Fin l, Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (y a) = x a
  | 0, _ => ⟨Classical.arbitrary ι, Fin.elim0, fun a ↦ Fin.elim0 a⟩
  | l + 1, x => by
    obtain ⟨i₁, y₁, hy₁⟩ :=
      ringDirectLimit_exists_common_stage (fun a : Fin l ↦ x a.castSucc)
    obtain ⟨i₂, y₂, hy₂⟩ := Ring.DirectLimit.exists_of (x (Fin.last l))
    obtain ⟨k, h₁k, h₂k⟩ := directed_of (· ≤ ·) i₁ i₂
    refine ⟨k, Fin.snoc (fun a ↦ f i₁ k h₁k (y₁ a)) (f i₂ k h₂k y₂), fun a ↦ ?_⟩
    refine Fin.lastCases ?_ (fun b ↦ ?_) a
    · simp only [Fin.snoc_last]
      exact (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom)
        h₂k y₂).trans hy₂
    · simp only [Fin.snoc_castSucc]
      exact (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) h₁k
        (y₁ b)).trans (hy₁ b)

theorem flat_ringDirectLimit [∀ i, Module.Flat R (G i)] :
    let _ := ringDirectLimitAlgebra G f
    Module.Flat R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) := by
  let _ := ringDirectLimitAlgebra G f
  refine Module.Flat.of_forall_isTrivialRelation fun {l} r x hrx ↦ ?_
  obtain ⟨i, y, hy⟩ := ringDirectLimit_exists_common_stage G f x
  have hzero : Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i
      (∑ a : Fin l, r a • y a) = 0 := by
    rw [map_sum]
    simpa only [ringDirectLimit_of_smul G f i, hy] using hrx
  obtain ⟨j, hij, hj⟩ := Ring.DirectLimit.of.zero_exact hzero
  have hj' : ∑ a : Fin l, r a • (f i j hij (y a)) = 0 := by
    have hj1 : f i j hij (∑ a : Fin l, r a • y a) = 0 := hj
    simpa only [map_sum, map_smul] using hj1
  obtain ⟨m, c, z, hz, hrc⟩ :=
    Module.Flat.iff_forall_isTrivialRelation.mp (inferInstance : Module.Flat R (G j)) hj'
  refine ⟨m, c, fun b ↦ Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (z b),
    fun a ↦ ?_, hrc⟩
  calc x a = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (y a) := (hy a).symm
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (f i j hij (y a)) :=
        (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) hij _).symm
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (∑ b, c a b • z b) := by
        rw [show f i j hij (y a) = ∑ b, c a b • z b from hz a]
    _ = ∑ b, c a b • Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (z b) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ringDirectLimit_of_smul G f j (c a b) (z b)

end DirectLimitFlat

end DirectSummand
end

section
-- Jacobson.Associated
namespace TauCeti

theorem associated_of_mul_dvd_sub_of_mem_jacobson {R : Type*} [CommRing R] {x y z : R}
    (hz : z ∈ Ideal.jacobson (⊥ : Ideal R)) (h : x * z ∣ y - x) : Associated x y := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(bcm_mem_jacobson.mp (by simpa only [Ideal.jacobson_bot] using hz) c).unit, ?_⟩
  rw [IsUnit.unit_spec, mul_add_one, ← mul_assoc, ← hc, sub_add_cancel]

end TauCeti
end

section
-- mod
namespace Nat

theorem not_dvd_mul_add_sub {p m a b : ℕ} (ha : a < p) (hb : b < p) (hab : a ≠ b)
    (hle : b ≤ p * m + a) : ¬ p ∣ p * m + a - b := by
  intro h
  have h' : b ≡ p * m + a [MOD p] := (modEq_iff_dvd' hle).mpr h
  have h'' : b ≡ a [MOD p] := h'.trans (by simp [ModEq])
  exact hab (ModEq.eq_of_lt_of_lt h''.symm ha hb)

theorem eq_of_dvd_sub_one_mul_add {p a b : ℕ} (ha : a < p) (hb : b < p)
    (h : p ∣ (p - 1) * a + b) : b = a := by
  obtain ⟨q, hq⟩ := h
  have hab : p * a + b = p * q + a := by
    rw [← hq, add_right_comm, ← add_one_mul, Nat.sub_add_cancel (by omega)]
  have := congrArg (· % p) hab
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

end Nat

namespace TauCeti

theorem sq_sub_one_eq_four_mul_of_mod_four_eq_three {q : ℕ} (hq : q % 4 = 3) :
    q ^ 2 - 1 = (4 * (q - 1)) * ((q + 1) / 4) := by
  rw [← Nat.one_pow 2, Nat.sq_sub_sq, Nat.one_pow]
  have h4 : 4 ∣ q + 1 := by omega
  calc
    (q + 1) * (q - 1) = (4 * ((q + 1) / 4)) * (q - 1) := by
      rw [Nat.mul_div_cancel' h4]
    _ = (4 * (q - 1)) * ((q + 1) / 4) := by ring

end TauCeti
end

section
-- MvPowerSeries.Dvd
namespace MvPowerSeries

variable {σ R : Type*} [Semiring R]

theorem C_dvd_iff_dvd_coeff (r : R) (f : MvPowerSeries σ R) :
    C r ∣ f ↔ ∀ d, r ∣ coeff d f := by
  constructor
  · rintro ⟨g, rfl⟩ d
    rw [coeff_C_mul]
    exact dvd_mul_right r _
  · intro h
    choose c hc using h

    let g : MvPowerSeries σ R := c
    exact ⟨g, ext fun d ↦ by rw [coeff_C_mul, hc, coeff_apply]⟩

end MvPowerSeries
end

section
-- expand
namespace MvPowerSeries

open Filter

variable {σ : Type*} (p : ℕ)
variable (hp : p ≠ 0)
theorem coeff_sum_monomial_mul_expand {R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (g : (σ → Fin p) → MvPowerSeries σ R) (μ : σ →₀ ℕ) (ν : σ → Fin p) :
    coeff (p • μ + Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν))
        (∑ ν', monomial (Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν')) 1 *
          expand p hp (g ν')) = coeff μ (g ν) := by
  classical
  rw [map_sum, Finset.sum_eq_single ν]
  · simp [coeff_monomial_mul]
  · intro ν' _ hν'
    rw [coeff_monomial_mul]
    split_ifs with hle
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hν'
      rw [one_mul]
      refine coeff_expand_of_not_dvd p hp (g ν') (i := i) ?_
      have hle' := hle i
      simp only [Finsupp.coe_tsub, Finsupp.coe_add, Finsupp.coe_smul,
        Finsupp.coe_equivFunOnFinite_symm, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        Function.comp_apply, smul_eq_mul] at hle' ⊢
      exact Nat.not_dvd_mul_add_sub (ν i).isLt (ν' i).isLt (fun h ↦ hi (Fin.ext h.symm)) hle'
    · rfl
  · simp

theorem natCast_dvd_pow_sub_expand_map {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] (i : ℕ)
    {φ : A →+* A} (hφ : ∀ a, (p : A) ∣ φ a - a ^ p ^ i) (ψ : MvPowerSeries σ A) :
    (p : MvPowerSeries σ A) ∣ ψ ^ p ^ i - expand (p ^ i) (NeZero.ne _) (map φ ψ) := by
  set I := Ideal.span {(p : A)}
  rw [← map_natCast (C (σ := σ) (R := A)), C_dvd_iff_dvd_coeff]
  intro d

  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, map_sub, map_pow,
    map_expand, map_map]
  refine (congrArg (coeff d) (sub_eq_zero.mpr ?_)).trans (map_zero _)
  by_cases hI : (p : A) ∈ nonunits A
  · have : CharP (A ⧸ I) p := CharP.quotient A p hI
    have hc : (Ideal.Quotient.mk I).comp φ =
        (iterateFrobenius (A ⧸ I) p i).comp (Ideal.Quotient.mk I) := by
      ext a
      simp only [RingHom.comp_apply, iterateFrobenius_def, ← map_pow]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact hφ a
    rw [hc, ← map_map, ← map_expand, map_iterateFrobenius_expand _ (NeZero.ne p)]
  · have : Subsingleton (A ⧸ I) := by
      rw [Ideal.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top]
      simpa [nonunits] using hI
    exact ext fun _ ↦ Subsingleton.elim _ _

end MvPowerSeries
end

section
-- tower
universe u

open IsLocalRing Ideal
open scoped TensorProduct

namespace DirectSummand

section FaithfulFlatHelpers

lemma faithfullyFlat_baseChange {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.FaithfullyFlat R M] :
    Module.FaithfullyFlat S (S ⊗[R] M) := by
  have hflat : Module.Flat S (S ⊗[R] M) := inferInstance
  refine ⟨fun 𝔪 h𝔪 htop ↦ ?_⟩
  have hnt_quot : Nontrivial (S ⧸ 𝔪) := Ideal.Quotient.nontrivial_iff.mpr h𝔪.ne_top
  have : Nontrivial ((S ⧸ 𝔪) ⊗[R] M) := Module.FaithfullyFlat.rTensor_nontrivial R M _
  let e1 : (S ⧸ 𝔪) ⊗[R] M ≃ₗ[S] (S ⧸ 𝔪) ⊗[S] (S ⊗[R] M) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S (S ⧸ 𝔪) M).symm
  let e2 : (S ⧸ 𝔪) ⊗[S] (S ⊗[R] M) ≃ₗ[S] (S ⊗[R] M) ⧸ (𝔪 • (⊤ : Submodule S (S ⊗[R] M))) :=
    TensorProduct.quotTensorEquivQuotSMul (S ⊗[R] M) 𝔪
  have hnt_smul : Nontrivial ((S ⊗[R] M) ⧸ (𝔪 • (⊤ : Submodule S (S ⊗[R] M)))) :=
    (e1.trans e2).symm.toEquiv.nontrivial
  have : Subsingleton ((S ⊗[R] M) ⧸ (𝔪 • (⊤ : Submodule S (S ⊗[R] M)))) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  obtain ⟨a, b, hab⟩ := hnt_smul.exists_pair_ne
  exact hab (Subsingleton.elim a b)

lemma faithfullyFlat_quotient_map {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Module.FaithfullyFlat R B] (I : Ideal R) :
    Module.FaithfullyFlat (R ⧸ I) (B ⧸ I.map (algebraMap R B)) := by
  have : Module.FaithfullyFlat (R ⧸ I) ((R ⧸ I) ⊗[R] B) := faithfullyFlat_baseChange
  exact Module.FaithfullyFlat.of_linearEquiv (R ⧸ I) ((R ⧸ I) ⊗[R] B)
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toLinearEquiv

end FaithfulFlatHelpers

section BMSLemma310

variable {p : ℕ} [hp : Fact p.Prime] {A : Type u} [CommRing A]

lemma PreTilt.coeff_frobeniusEquiv_symm [Fact ¬IsUnit (p : A)] (x : PreTilt A p) (n : ℕ) :
    PreTilt.coeff n ((frobeniusEquiv (PreTilt A p) p).symm x) = PreTilt.coeff (n + 1) x := by
  let sx : PreTilt A p := ⟨fun k ↦ PreTilt.coeff (k + 1) x, fun k ↦ PreTilt.coeff_pow_p x (k + 1)⟩
  have hsx : frobeniusEquiv (PreTilt A p) p sx = x := by
    apply PreTilt.ext
    intro k
    change PreTilt.coeff k (sx ^ p) = PreTilt.coeff k x
    rw [map_pow]
    exact PreTilt.coeff_pow_p x k
  have heq : (frobeniusEquiv (PreTilt A p) p).symm x = sx :=
    (frobeniusEquiv (PreTilt A p) p).injective (by rw [RingEquiv.apply_symm_apply, hsx])
  rw [heq]
  rfl

lemma PreTilt.coeff_zero_iterate_frobeniusEquiv_symm [Fact ¬IsUnit (p : A)] (x : PreTilt A p)
    (k : ℕ) :
    PreTilt.coeff 0 ((frobeniusEquiv (PreTilt A p) p).symm^[k] x) = PreTilt.coeff k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, PreTilt.coeff_frobeniusEquiv_symm]

theorem isIntegralPerfectoid_of_frobenius_bijective [Nontrivial A]
    [IsAdicComplete (Ideal.span {(p : A)}) A]
    (hp_reg : ∀ x : A, (p : A) * x = 0 → x = 0)
    (π : A) (u : Aˣ) (hπp : π ^ p = (u : A) * (p : A))
    (hFrob_surj : ∀ x : A, ∃ y : A, (p : A) ∣ x - y ^ p)
    (hFrob_inj : ∀ y : A, (p : A) ∣ y ^ p → π ∣ y) :
    TauCeti.Perfectoid.IsIntegralPerfectoid p A ∧
      ∃ (_ : Fact ¬IsUnit (p : A)),
        ∃ (w : PreTilt A p) (u' : Aˣ), w.untilt ^ p = (u' : A) * (p : A) := by
  have hnu_p : ¬IsUnit (p : A) :=
    IsAdicComplete.not_isUnit_of_mem (Ideal.mem_span_singleton_self (p : A))
  let hFact : Fact ¬IsUnit (p : A) := ⟨hnu_p⟩
  have hspan_πp : Ideal.span {π} ^ p = Ideal.span {(p : A)} := by
    rw [Ideal.span_singleton_pow, hπp, mul_comm, Ideal.span_singleton_mul_right_unit u.isUnit]
  have hcomp_π : IsAdicComplete (Ideal.span {π}) A :=
    IsAdicComplete.of_pow_le_of_pow_le (I := Ideal.span {(p : A)}) (J := Ideal.span {π})
      (k := p) (l := 1)
      (by rw [hspan_πp])
      (by rw [pow_one, ← hspan_πp]; exact Ideal.pow_le_self hp.out.ne_zero)
  have hπ_dvd : π ^ p ∣ (p : A) := ⟨(u⁻¹ : Aˣ), by
    rw [hπp, mul_comm (u : A) (p : A), mul_assoc, Units.mul_inv, mul_one]⟩
  have hFrob_modP : Function.Surjective (fun x : ModP A p ↦ x ^ p) := by
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y, hy⟩ := hFrob_surj x
    refine ⟨Ideal.Quotient.mk _ y, ?_⟩
    dsimp only
    rw [← map_pow, eq_comm, Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.mpr hy
  have hFrob_ring : Function.Surjective (frobenius (ModP A p) p) := by
    intro z
    obtain ⟨y, hy⟩ := hFrob_modP z
    exact ⟨y, by simpa [frobenius_def] using hy⟩

  obtain ⟨w, hw0⟩ : ∃ w : PreTilt A p,
      PreTilt.coeff 0 w = Ideal.Quotient.mk (Ideal.span {(p : A)}) π :=
    Perfection.coeff_surjective hFrob_ring 0 (Ideal.Quotient.mk (Ideal.span {(p : A)}) π)

  have hassoc : Associated π w.untilt := by
    have hp_dvd : (p : A) ∣ w.untilt - π := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq,
        PreTilt.mk_untilt_eq_coeff_zero, hw0]
    have hmul_dvd : π * (π ^ (p - 1) * (u⁻¹ : Aˣ)) ∣ w.untilt - π := by
      have heq : π * (π ^ (p - 1) * (u⁻¹ : Aˣ)) = (p : A) := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.out.one_le, hπp, mul_comm (u : A),
          mul_assoc, Units.mul_inv, mul_one]
      rwa [heq]
    have hjac : π ^ (p - 1) * (u⁻¹ : Aˣ) ∈ Ideal.jacobson (⊥ : Ideal A) := by
      have hπ_jac : π ∈ Ideal.jacobson (⊥ : Ideal A) := by
        simpa only [Ideal.jacobson_bot] using
          IsAdicComplete.le_jacobson_bot (Ideal.span {π}) (Ideal.mem_span_singleton_self π)
      have hpow_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ_jac _ hpow_pos)
    exact TauCeti.associated_of_mul_dvd_sub_of_mem_jacobson hjac hmul_dvd
  obtain ⟨v, hv⟩ := hassoc
  let u' : Aˣ := v ^ p * u
  set ϖ : A := w.untilt
  have hϖp : ϖ ^ p = (u' : A) * (p : A) := by
    calc ϖ ^ p = (π * (v : A)) ^ p := by rw [← hv]
      _ = π ^ p * (v : A) ^ p := mul_pow _ _ _
      _ = (u : A) * (p : A) * (v : A) ^ p := by rw [hπp]
      _ = (u' : A) * (p : A) := by simp [u']; ring
  have hFrob_inj' : ∀ y : A, (p : A) ∣ y ^ p → ϖ ∣ y := by
    intro y hy
    obtain ⟨c, hc⟩ := hFrob_inj y hy
    exact ⟨(v⁻¹ : Aˣ) * c, by
      rw [← hv, mul_assoc, ← mul_assoc (v : A), Units.mul_inv, one_mul, hc]⟩
  have hϖ_reg : ∀ x : A, ϖ * x = 0 → x = 0 := fun x hx ↦ by
    apply hp_reg
    have h1 : (u' : A) * ((p : A) * x) = 0 := by
      rw [← mul_assoc, ← hϖp, ← Nat.sub_add_cancel hp.out.one_le, pow_succ, mul_assoc, hx, mul_zero]
    calc (p : A) * x = (u'⁻¹ : Aˣ) * ((u' : A) * ((p : A) * x)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = 0 := by rw [h1, mul_zero]

  let wk : ℕ → A := fun k ↦ ((frobeniusEquiv (PreTilt A p) p).symm^[k] w).untilt
  have hwk_zero : wk 0 = ϖ := rfl
  have hwk_pow (k : ℕ) : wk k ^ (p ^ k) = ϖ := PreTilt.untilt_iterate_frobeniusEquiv_symm_pow w k
  have hwk_succ (k : ℕ) : wk (k + 1) ^ p = wk k := by
    change (((frobeniusEquiv (PreTilt A p) p).symm^[k + 1] w).untilt) ^ p =
      ((frobeniusEquiv (PreTilt A p) p).symm^[k] w).untilt
    rw [← map_pow, Function.iterate_succ_apply']
    congr 1
    exact frobeniusEquiv_symm_pow_p (PreTilt A p) p _
  have hwk_reg (k : ℕ) : ∀ x : A, wk k * x = 0 → x = 0 := fun x hx ↦ by
    apply hϖ_reg
    rw [← hwk_pow k]
    have hpos : 0 < p ^ k := pow_pos hp.out.pos k
    rw [← Nat.sub_add_cancel hpos, pow_succ, mul_assoc, hx, mul_zero]
  have hwk_pow_reg (k m : ℕ) : ∀ x : A, wk k ^ m * x = 0 → x = 0 := by
    induction m with
    | zero => intro x hx; simpa using hx
    | succ m ih =>
      intro x hx
      apply ih
      apply hwk_reg k
      rwa [pow_succ', mul_assoc] at hx

  have hw_pow_dvd : ∀ s : PreTilt A p, PreTilt.coeff 0 s = 0 → w ^ p ∣ s := by
    intro s hs0
    let sk : ℕ → A := fun k ↦ ((frobeniusEquiv (PreTilt A p) p).symm^[k] s).untilt
    have hsk_succ (k : ℕ) : sk (k + 1) ^ p = sk k := by
      change (((frobeniusEquiv (PreTilt A p) p).symm^[k + 1] s).untilt) ^ p =
        ((frobeniusEquiv (PreTilt A p) p).symm^[k] s).untilt
      rw [← map_pow, Function.iterate_succ_apply']
      congr 1
      exact frobeniusEquiv_symm_pow_p (PreTilt A p) p _
    have hdvd_k : ∀ k : ℕ, wk k ^ p ∣ sk k := by
      intro k
      induction k with
      | zero =>
        have hp_s0 : (p : A) ∣ sk 0 := by
          rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
          change Ideal.Quotient.mk (Ideal.span {(p : A)}) s.untilt = 0
          rw [PreTilt.mk_untilt_eq_coeff_zero, hs0]
        obtain ⟨c, hc⟩ := hp_s0
        exact ⟨(u'⁻¹ : Aˣ) * c, by
          rw [hwk_zero, hϖp, hc, mul_comm (u' : A), mul_assoc, ← mul_assoc (u' : A),
            Units.mul_inv, one_mul]⟩
      | succ k ih =>
        obtain ⟨c, hc⟩ := ih
        set m : ℕ := p ^ (k + 1) - p
        have hmp : m + p = p ^ (k + 1) :=
          Nat.sub_add_cancel (by
            calc p = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.out.pos
                (Nat.succ_le_succ (Nat.zero_le k)))
        have hp_dvd_pow : (p : A) ∣ (wk (k + 1) ^ m * sk (k + 1)) ^ p := by
          have h1 : (wk (k + 1) ^ m * sk (k + 1)) ^ p = ϖ ^ p * c := by
            calc (wk (k + 1) ^ m * sk (k + 1)) ^ p
                = wk (k + 1) ^ (m * p) * sk (k + 1) ^ p := by rw [mul_pow, ← pow_mul]
              _ = wk (k + 1) ^ (m * p) * (wk k ^ p * c) := by rw [hsk_succ, hc]
              _ = wk (k + 1) ^ (m * p) * (wk (k + 1) ^ (p * p) * c) := by
                rw [← hwk_succ k, ← pow_mul]
              _ = wk (k + 1) ^ ((m + p) * p) * c := by
                rw [← mul_assoc, ← pow_add, add_mul]
              _ = (wk (k + 1) ^ (p ^ (k + 1))) ^ p * c := by rw [hmp, pow_mul]
              _ = ϖ ^ p * c := by rw [hwk_pow]
          rw [h1, hϖp]
          exact ⟨(u' : A) * c, by ring⟩
        obtain ⟨t, ht⟩ := hFrob_inj' _ hp_dvd_pow
        refine ⟨t, ?_⟩
        have hmul : wk (k + 1) ^ m * (sk (k + 1) - wk (k + 1) ^ p * t) = 0 := by
          have hϖ_split : ϖ = wk (k + 1) ^ m * wk (k + 1) ^ p := by
            rw [← pow_add, hmp, hwk_pow]
          rw [mul_sub, ht, hϖ_split, mul_assoc, sub_self]
        exact sub_eq_zero.mp (hwk_pow_reg (k + 1) m _ hmul)
    choose tk htk using hdvd_k
    have htk_pow (k : ℕ) : tk (k + 1) ^ p = tk k := by
      have hmul : wk k ^ p * (tk (k + 1) ^ p - tk k) = 0 := by
        rw [mul_sub, ← htk k, ← hsk_succ k, htk (k + 1), mul_pow, ← pow_mul, pow_mul, hwk_succ k,
          sub_self]
      exact sub_eq_zero.mp (hwk_pow_reg k p _ hmul)
    let t : PreTilt A p :=
      ⟨fun k ↦ Ideal.Quotient.mk (Ideal.span {(p : A)}) (tk k),
        fun k ↦ by rw [← map_pow, htk_pow k]⟩
    refine ⟨t, PreTilt.ext fun k ↦ ?_⟩
    rw [map_mul, map_pow]
    have hcoeff_w : PreTilt.coeff k w = Ideal.Quotient.mk (Ideal.span {(p : A)}) (wk k) := by
      rw [← PreTilt.coeff_zero_iterate_frobeniusEquiv_symm w k, ← PreTilt.mk_untilt_eq_coeff_zero]
    have hcoeff_s : PreTilt.coeff k s = Ideal.Quotient.mk (Ideal.span {(p : A)}) (sk k) := by
      rw [← PreTilt.coeff_zero_iterate_frobeniusEquiv_symm s k, ← PreTilt.mk_untilt_eq_coeff_zero]
    have hcoeff_t : PreTilt.coeff k t = Ideal.Quotient.mk (Ideal.span {(p : A)}) (tk k) := rfl
    rw [hcoeff_w, hcoeff_s, hcoeff_t, ← map_pow, ← map_mul, ← htk k]

  have hker_princ : (RingHom.ker (WittVector.fontaineTheta A p)).IsPrincipal := by
    obtain ⟨γ, hγ⟩ := _root_.surjective_fontaineTheta (R := A) (p := p) hFrob_ring (u'⁻¹ : Aˣ)
    have hγ0_unit : IsUnit (γ.coeff 0) := by
      rw [PreTilt.isUnit_iff_coeff_zero, ← WittVector.mk_fontaineTheta, hγ]
      exact (u'⁻¹ : Aˣ).isUnit.map (Ideal.Quotient.mk (Ideal.span {(p : A)}))
    let u₀ : (PreTilt A p)ˣ := hγ0_unit.unit
    have hu₀ : (u₀ : PreTilt A p) = γ.coeff 0 := hγ0_unit.unit_spec
    let ξ : WittVector p (PreTilt A p) :=
      (p : WittVector p (PreTilt A p)) - WittVector.teichmuller p (w ^ p) * γ
    have hθξ : WittVector.fontaineTheta A p ξ = 0 := by
      simp only [ξ, map_sub, map_natCast, map_mul, WittVector.fontaineTheta_teichmuller, hγ,
        map_pow]
      change (p : A) - ϖ ^ p * (u'⁻¹ : Aˣ) = 0
      rw [hϖp, mul_comm (u' : A), mul_assoc, Units.mul_inv, mul_one, sub_self]
    have hξ_coeff0 : ξ.coeff 0 = -(w ^ p * (u₀ : PreTilt A p)) := by
      simp only [ξ, WittVector.sub_coeff_zero, WittVector.coeff_p_zero, WittVector.mul_coeff_zero,
        WittVector.teichmuller_coeff_zero, hu₀, zero_sub]

    have hstep : ∀ x : WittVector p (PreTilt A p), WittVector.fontaineTheta A p x = 0 →
        ∃ (a x' : WittVector p (PreTilt A p)),
          WittVector.fontaineTheta A p x' = 0 ∧
            x = a * ξ + (p : WittVector p (PreTilt A p)) * x' := by
      intro x hx
      have hx0 : PreTilt.coeff 0 (x.coeff 0) = 0 := by
        rw [← WittVector.mk_fontaineTheta, hx, map_zero]
      obtain ⟨t, ht⟩ := hw_pow_dvd (x.coeff 0) hx0
      let a : WittVector p (PreTilt A p) :=
        WittVector.teichmuller p (-(t * (u₀⁻¹ : (PreTilt A p)ˣ)))
      have hdiff0 : (x - a * ξ).coeff 0 = 0 := by
        rw [WittVector.sub_coeff_zero, WittVector.mul_coeff_zero]
        dsimp only [a]
        rw [WittVector.teichmuller_coeff_zero, hξ_coeff0, ht]
        calc w ^ p * t - -(t * (u₀⁻¹ : (PreTilt A p)ˣ)) * -(w ^ p * (u₀ : PreTilt A p))
            = w ^ p * t - w ^ p * t * ((u₀⁻¹ : (PreTilt A p)ˣ) * (u₀ : PreTilt A p)) := by ring
          _ = 0 := by rw [Units.inv_mul, mul_one, sub_self]
      have hdvd_p : x - a * ξ ∈ Ideal.span {(p : WittVector p (PreTilt A p))} :=
        (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr hdiff0
      obtain ⟨x', hx'⟩ := Ideal.mem_span_singleton.mp hdvd_p
      have hθx' : WittVector.fontaineTheta A p x' = 0 := by
        apply hp_reg
        rw [← map_natCast (WittVector.fontaineTheta A p), ← map_mul, ← hx', map_sub, map_mul, hx,
          hθξ, mul_zero, sub_self]
      exact ⟨a, x', hθx', by linear_combination hx'⟩
    refine ⟨⟨ξ, le_antisymm (fun x hx ↦ ?_) ?_⟩⟩
    ·
      let K : Type u := {y : WittVector p (PreTilt A p) // WittVector.fontaineTheta A p y = 0}
      let nextStep : K → WittVector p (PreTilt A p) × K := fun y ↦
        let h := hstep y.1 y.2
        (h.choose, ⟨h.choose_spec.choose, h.choose_spec.choose_spec.1⟩)
      have hnext_eq (y : K) :
          y.1 = (nextStep y).1 * ξ + (p : WittVector p (PreTilt A p)) * (nextStep y).2.1 :=
        (hstep y.1 y.2).choose_spec.choose_spec.2
      let r : ℕ → K := fun n ↦ Nat.rec ⟨x, RingHom.mem_ker.mp hx⟩ (fun _ y ↦ (nextStep y).2) n
      let a : ℕ → WittVector p (PreTilt A p) := fun n ↦ (nextStep (r n)).1
      have hpartial : ∀ N : ℕ,
          x = (∑ j ∈ Finset.range N, (p : WittVector p (PreTilt A p)) ^ j * a j) * ξ +
            (p : WittVector p (PreTilt A p)) ^ N * (r N).1 := by
        intro N
        induction N with
        | zero => simp [r]
        | succ N ih =>
          rw [Finset.sum_range_succ, add_mul, ih]
          have hstepN : (r N).1 = a N * ξ + (p : WittVector p (PreTilt A p)) * (r (N + 1)).1 :=
            hnext_eq (r N)
          rw [hstepN, pow_succ]
          ring
      obtain ⟨L, hL⟩ := IsAdicComplete.exists_smodEq_sum_range
        (I := Ideal.span {(p : WittVector p (PreTilt A p))})
        (Ideal.mem_span_singleton_self (p : WittVector p (PreTilt A p))) a
      have hx_eq : x = L * ξ := by
        refine (IsHausdorff.eq_iff_smodEq
          (I := Ideal.span {(p : WittVector p (PreTilt A p))})).mpr fun N ↦ ?_
        have h1 : (∑ j ∈ Finset.range N, (p : WittVector p (PreTilt A p)) ^ j * a j) * ξ ≡
            L * ξ [SMOD (Ideal.span {(p : WittVector p (PreTilt A p))} ^ N • ⊤ :
              Submodule (WittVector p (PreTilt A p)) (WittVector p (PreTilt A p)))] := by
          have hLN := hL N
          rw [SModEq.sub_mem] at hLN ⊢
          have hmul : ((∑ j ∈ Finset.range N, (p : WittVector p (PreTilt A p)) ^ j * a j) - L) *
              ξ ∈ (Ideal.span {(p : WittVector p (PreTilt A p))} ^ N • ⊤ :
                Submodule (WittVector p (PreTilt A p)) (WittVector p (PreTilt A p))) := by
            rw [mul_comm, ← smul_eq_mul]
            exact Submodule.smul_mem _ ξ hLN
          simpa only [sub_mul, smul_eq_mul] using hmul
        have h2 : (∑ j ∈ Finset.range N, (p : WittVector p (PreTilt A p)) ^ j * a j) * ξ ≡
            x [SMOD (Ideal.span {(p : WittVector p (PreTilt A p))} ^ N • ⊤ :
              Submodule (WittVector p (PreTilt A p)) (WittVector p (PreTilt A p)))] := by
          rw [SModEq.sub_mem, hpartial N, sub_add_cancel_left]
          refine Submodule.neg_mem _ ?_
          rw [Ideal.span_singleton_pow, Ideal.smul_top_eq_map, Algebra.algebraMap_self,
            Ideal.map_id]
          exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
        exact h2.symm.trans h1
      exact Ideal.mem_span_singleton.mpr ⟨L, by rw [hx_eq, mul_comm]⟩
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact hθξ
  refine ⟨⟨⟨π, hπ_dvd, hcomp_π⟩, hFrob_modP, fun hp' hc' ↦ ?_⟩, hFact, w, u', hϖp⟩
  convert hker_princ

end BMSLemma310
section ExpansionFreeness

noncomputable def mvPowerSeriesExpandEquiv {Q' : Type u} [CommRing Q'] (B : Type u) [CommRing B]
    (d q : ℕ) (hq : q ≠ 0) [Algebra Q' (MvPowerSeries (Fin d) B)]
    (e : Q' ≃+* MvPowerSeries (Fin d) B)
    (he : ∀ f : Q', algebraMap Q' (MvPowerSeries (Fin d) B) f = MvPowerSeries.expand q hq (e f)) :
    ((Fin d → Fin q) → Q') ≃ₗ[Q'] MvPowerSeries (Fin d) B := by
  have hpos : 0 < q := Nat.pos_of_ne_zero hq
  let fwd : ((Fin d → Fin q) → Q') →ₗ[Q'] MvPowerSeries (Fin d) B :=
    { toFun := fun c ↦ ∑ ν : Fin d → Fin q,
        MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν)) 1 *
          MvPowerSeries.expand q hq (e (c ν))
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun h c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def, he]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        ring }
  let bwd : MvPowerSeries (Fin d) B → ((Fin d → Fin q) → Q') :=
    fun f ν ↦ e.symm ((fun μ ↦
      MvPowerSeries.coeff (q • μ + Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν)) f :
        MvPowerSeries (Fin d) B))
  have hleft : Function.LeftInverse bwd fwd := fun c ↦ by
    funext ν
    apply e.injective
    let g : MvPowerSeries (Fin d) B := fun μ ↦
      MvPowerSeries.coeff (q • μ + Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν)) (fwd c)
    change e (e.symm g) = e (c ν)
    rw [e.apply_symm_apply]
    ext μ
    change MvPowerSeries.coeff (q • μ + Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν))
        (∑ ν' : Fin d → Fin q,
          MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν')) 1 *
            MvPowerSeries.expand q hq (e (c ν'))) = MvPowerSeries.coeff μ (e (c ν))
    exact MvPowerSeries.coeff_sum_monomial_mul_expand q hq (fun ν' ↦ e (c ν')) μ ν
  have hright : Function.RightInverse bwd fwd := fun f ↦ by
    ext α
    let μ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ α i / q)
    let ν : Fin d → Fin q := fun i ↦ ⟨α i % q, Nat.mod_lt (α i) hpos⟩
    have hα : α = q • μ + Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν) := by
      ext i
      simp only [μ, ν, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.equivFunOnFinite_symm_apply_apply, Function.comp_apply]
      exact (Nat.div_add_mod (α i) q).symm
    conv_lhs => rw [hα]
    change MvPowerSeries.coeff (q • μ + Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν))
        (∑ ν' : Fin d → Fin q,
          MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν')) 1 *
            MvPowerSeries.expand q hq (e (bwd f ν'))) = MvPowerSeries.coeff α f
    rw [MvPowerSeries.coeff_sum_monomial_mul_expand q hq (fun ν' ↦ e (bwd f ν')) μ ν]
    have hbe : e (bwd f ν) =
        ((fun μ' ↦ MvPowerSeries.coeff (q • μ' + Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν)) f :
          MvPowerSeries (Fin d) B)) :=
      e.apply_symm_apply _
    rw [hbe]
    change MvPowerSeries.coeff (q • μ + Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν)) f =
      MvPowerSeries.coeff α f
    rw [← hα]
  exact LinearEquiv.ofBijective fwd ⟨hleft.injective, hright.surjective⟩

lemma quotient_free_of_linearEquiv_pi {A B ι : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Finite ι] (e : (ι → A) ≃ₗ[A] B) (I : Ideal A) :
    Module.Free (A ⧸ I) (B ⧸ I.map (algebraMap A B)) := by
  classical
  have := Fintype.ofFinite ι
  let e1 : (B ⧸ I.map (algebraMap A B)) ≃ₗ[A ⧸ I] (A ⧸ I) ⊗[A] B :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toLinearEquiv
  let e2 : (A ⧸ I) ⊗[A] B ≃ₗ[A ⧸ I] (A ⧸ I) ⊗[A] (ι → A) :=
    LinearEquiv.baseChange A (A ⧸ I) B (ι → A) e.symm
  let e3 : (A ⧸ I) ⊗[A] (ι → A) ≃ₗ[A ⧸ I] (ι → (A ⧸ I)) :=
    TensorProduct.piScalarRight A (A ⧸ I) (A ⧸ I) ι
  exact Module.Free.of_equiv (e1.trans (e2.trans e3)).symm

private lemma mvPowerSeries_expand_congr {B : Type*} [CommRing B] {σ : Type*} {a b : ℕ}
    (hab : a = b) (ha : a ≠ 0) (hb : b ≠ 0) (f : MvPowerSeries σ B) :
    MvPowerSeries.expand a ha f = MvPowerSeries.expand b hb f := by
  subst hab
  rfl

end ExpansionFreeness

section PerfectoidTowerConstructions

variable {k : Type u} [Field k] (p : ℕ) [hp : Fact p.Prime]
variable {d : ℕ} (g : MvPowerSeries (Fin d) (WittVector p k))

noncomputable def towerIdeal (n : ℕ) : Ideal (MvPowerSeries (Fin d) (WittVector p k)) :=
  Ideal.span {(p : MvPowerSeries (Fin d) (WittVector p k)) -
    MvPowerSeries.expand (p ^ n) (pow_ne_zero n hp.out.ne_zero) g}

abbrev TowerRing (n : ℕ) : Type u :=
  MvPowerSeries (Fin d) (WittVector p k) ⧸ towerIdeal p g n

noncomputable def towerMap {m n : ℕ} (h : m ≤ n) :
    TowerRing p g m →+* TowerRing p g n :=
  Ideal.quotientMap (towerIdeal p g n)
    (MvPowerSeries.expand (p ^ (n - m)) (pow_ne_zero (n - m) hp.out.ne_zero)).toRingHom
    (by
      rw [towerIdeal, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      change MvPowerSeries.expand (p ^ (n - m)) _
        ((p : MvPowerSeries (Fin d) (WittVector p k)) -
          MvPowerSeries.expand (p ^ m) _ g) ∈ towerIdeal p g n
      rw [map_sub, map_natCast, ← MvPowerSeries.expand_mul,
        mvPowerSeries_expand_congr (by rw [← pow_add, Nat.sub_add_cancel h]) _
          (pow_ne_zero n hp.out.ne_zero)]
      exact Ideal.mem_span_singleton_self _)

@[simp]
lemma towerMap_mk {m n : ℕ} (h : m ≤ n) (f : MvPowerSeries (Fin d) (WittVector p k)) :
    towerMap p g h (Ideal.Quotient.mk (towerIdeal p g m) f) =
      Ideal.Quotient.mk (towerIdeal p g n)
        (MvPowerSeries.expand (p ^ (n - m)) (pow_ne_zero (n - m) hp.out.ne_zero) f) := by
  unfold towerMap
  exact Ideal.quotientMap_mk

set_option maxHeartbeats 1000000 in
lemma towerMap_directedSystem :
    DirectedSystem (TowerRing p g) (fun _ _ h ↦ towerMap p g h) where
  map_self n x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [towerMap_mk]
    congr 1
    rw [mvPowerSeries_expand_congr (by rw [Nat.sub_self, pow_zero]) _ one_ne_zero,
      MvPowerSeries.expand_one]
    rfl
  map_map k₁ k₂ k₃ h₁₂ h₂₃ x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [towerMap_mk]
    congr 1
    rw [← MvPowerSeries.expand_mul]
    exact mvPowerSeries_expand_congr (by rw [← pow_add]; congr 1; omega) _ _ f

private structure ExpandBase (B : Type u) (d : ℕ) where
  val : MvPowerSeries (Fin d) B

private noncomputable def expandBaseEquiv (B : Type u) (d : ℕ) :
    ExpandBase B d ≃ MvPowerSeries (Fin d) B where
  toFun := ExpandBase.val
  invFun := ExpandBase.mk
  left_inv _ := rfl
  right_inv _ := rfl

lemma towerRing_free_zero (n : ℕ) :
    let _ : Algebra (TowerRing p g 0) (TowerRing p g n) :=
      (towerMap p g (Nat.zero_le n)).toAlgebra
    Module.Free (TowerRing p g 0) (TowerRing p g n) := by
  let Q := MvPowerSeries (Fin d) (WittVector p k)
  let hpn : p ^ n ≠ 0 := pow_ne_zero n hp.out.ne_zero
  let Q₀ := ExpandBase (WittVector p k) d
  let _ : CommRing Q₀ := (expandBaseEquiv (WittVector p k) d).commRing
  let eQ : Q₀ ≃+* Q :=
    { toEquiv := expandBaseEquiv (WittVector p k) d
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let _ : Algebra Q₀ Q :=
    ((MvPowerSeries.expand (p ^ n) hpn).toRingHom.comp eQ.toRingHom).toAlgebra
  have hfreeQ : ((Fin d → Fin (p ^ n)) → Q₀) ≃ₗ[Q₀] Q :=
    mvPowerSeriesExpandEquiv (WittVector p k) d (p ^ n) hpn eQ fun _ ↦ rfl
  let I₀ : Ideal Q₀ := (towerIdeal p g 0).comap eQ.toRingHom
  have hmap_I₀ : I₀.map (algebraMap Q₀ Q) = towerIdeal p g n := by
    have hI0_eq : I₀ = Ideal.span {eQ.symm ((p : Q) - g)} := by
      ext x
      simp only [I₀, Ideal.mem_comap, towerIdeal, pow_zero, MvPowerSeries.expand_one,
        AlgHom.id_apply, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨eQ.symm c, eQ.injective ?_⟩
        simpa [map_mul, eQ.apply_symm_apply] using hc
      · rintro ⟨c, hc⟩
        refine ⟨eQ c, ?_⟩
        have h1 := congrArg eQ hc
        simpa [map_mul, eQ.apply_symm_apply] using h1
    rw [hI0_eq, Ideal.map_span, Set.image_singleton]
    change Ideal.span {MvPowerSeries.expand (p ^ n) hpn (eQ (eQ.symm ((p : Q) - g)))} = _
    rw [eQ.apply_symm_apply, map_sub, map_natCast]
    rfl
  have hfree_quot : Module.Free (Q₀ ⧸ I₀) (Q ⧸ I₀.map (algebraMap Q₀ Q)) :=
    quotient_free_of_linearEquiv_pi hfreeQ I₀

  let eBase : Q₀ ⧸ I₀ ≃+* TowerRing p g 0 :=
    Ideal.quotientEquiv I₀ (towerIdeal p g 0) eQ
      (Ideal.map_comap_of_surjective eQ.toRingHom eQ.surjective (towerIdeal p g 0)).symm
  let _ : Algebra (TowerRing p g 0) (TowerRing p g n) := (towerMap p g (Nat.zero_le n)).toAlgebra
  let b0 := Module.Free.chooseBasis (Q₀ ⧸ I₀) (Q ⧸ I₀.map (algebraMap Q₀ Q))
  let eTop : (Q ⧸ I₀.map (algebraMap Q₀ Q)) ≃+* TowerRing p g n := Ideal.quotEquivOfEq hmap_I₀
  have hcompat (r : Q₀ ⧸ I₀) (x : Q ⧸ I₀.map (algebraMap Q₀ Q)) :
      eTop (r • x) = eBase r • eTop x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (towerIdeal p g n) (MvPowerSeries.expand (p ^ n) hpn (eQ a) * b) =
      towerMap p g (Nat.zero_le n) (Ideal.Quotient.mk (towerIdeal p g 0) (eQ a)) *
        Ideal.Quotient.mk (towerIdeal p g n) b
    rw [map_mul, towerMap_mk]
    simp only [Nat.sub_zero]
  let e_lin : (Module.Free.ChooseBasisIndex (Q₀ ⧸ I₀) (Q ⧸ I₀.map (algebraMap Q₀ Q)) →₀
      TowerRing p g 0) ≃ₗ[TowerRing p g 0] TowerRing p g n :=
    { toFun := fun c ↦ eTop (b0.repr.symm (c.mapRange eBase.symm (map_zero eBase.symm)))
      invFun := fun y ↦ (b0.repr (eTop.symm y)).mapRange eBase (map_zero eBase)
      left_inv := fun c ↦ by
        dsimp only
        rw [eTop.symm_apply_apply, LinearEquiv.apply_symm_apply]
        ext i
        simp
      right_inv := fun y ↦ by
        dsimp only
        have h1 : ((b0.repr (eTop.symm y)).mapRange eBase (map_zero eBase)).mapRange eBase.symm
            (map_zero eBase.symm) = b0.repr (eTop.symm y) := by
          ext i
          simp
        rw [h1, LinearEquiv.symm_apply_apply, eTop.apply_symm_apply]
      map_add' := fun c₁ c₂ ↦ by
        rw [Finsupp.mapRange_add (map_add eBase.symm), map_add, map_add]
      map_smul' := fun r c ↦ by
        have h1 : (r • c).mapRange eBase.symm (map_zero eBase.symm) =
            eBase.symm r • c.mapRange eBase.symm (map_zero eBase.symm) := by
          ext i
          simp [map_mul]
        rw [h1, map_smul, hcompat, eBase.apply_symm_apply, RingHom.id_apply] }
  exact Module.Free.of_equiv e_lin

variable [CharP k p] [PerfectRing k p]

private lemma wittVector_p_dvd_frobenius_sub_pow (w : WittVector p k) :
    (p : WittVector p k) ∣ WittVector.frobenius w - w ^ p := by
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
    WittVector.sub_coeff_zero, WittVector.coeff_frobenius_charP,
    ← WittVector.constantCoeff_apply (w ^ p), map_pow, WittVector.constantCoeff_apply, sub_self]

private lemma mvPowerSeries_p_dvd_pow_sub_expand (f : MvPowerSeries (Fin d) (WittVector p k)) :
    (p : MvPowerSeries (Fin d) (WittVector p k)) ∣
      (MvPowerSeries.map (WittVector.frobeniusEquiv p k).symm.toRingHom f) ^ p -
        MvPowerSeries.expand p hp.out.ne_zero f := by
  let frobW : WittVector p k ≃+* WittVector p k := WittVector.frobeniusEquiv p k
  let f1 := MvPowerSeries.map frobW.symm.toRingHom f
  have hfrob_dvd (a : WittVector p k) : (p : WittVector p k) ∣ frobW.toRingHom a - a ^ p ^ 1 := by
    rw [pow_one]
    exact wittVector_p_dvd_frobenius_sub_pow p a
  have hcongr := MvPowerSeries.natCast_dvd_pow_sub_expand_map (A := WittVector p k) (σ := Fin d)
    (p := p) 1 (φ := frobW.toRingHom) hfrob_dvd f1
  have hmap_f1 : MvPowerSeries.map frobW.toRingHom f1 = f := by
    rw [MvPowerSeries.map_map]
    have hid : frobW.toRingHom.comp frobW.symm.toRingHom = RingHom.id (WittVector p k) := by
      apply RingHom.ext
      intro a
      exact frobW.apply_symm_apply a
    rw [hid, MvPowerSeries.map_id]
    rfl
  simpa only [pow_one, hmap_f1] using hcongr

set_option maxHeartbeats 1200000 in
private lemma towerDirectLimit_frob_properties (hg0 : MvPowerSeries.constantCoeff g = 0) :
    let A₀ := Ring.DirectLimit (TowerRing p g) (fun _ _ h ↦ towerMap p g h)
    ∃ (π₀ : A₀) (u₀ : A₀ˣ),
      π₀ ^ p = (u₀ : A₀) * (p : A₀) ∧
      (∀ x : A₀, ∃ y : A₀, (p : A₀) ∣ x - y ^ p) ∧
      (∀ y : A₀, (p : A₀) ∣ y ^ p → π₀ ∣ y) := by
  let W := WittVector p k
  let Q := MvPowerSeries (Fin d) W
  let A₀ := Ring.DirectLimit (TowerRing p g) (fun _ _ h ↦ towerMap p g h)
  have hds : DirectedSystem (TowerRing p g) (fun _ _ h ↦ towerMap p g h) :=
    towerMap_directedSystem p g
  let ofA₀ (n : ℕ) : TowerRing p g n →+* A₀ :=
    Ring.DirectLimit.of (TowerRing p g) (fun _ _ h ↦ towerMap p g h) n
  let frobW : W ≃+* W := WittVector.frobeniusEquiv p k
  let g1 : Q := MvPowerSeries.map frobW.symm.toRingHom g
  have hg1_const : MvPowerSeries.constantCoeff g1 = 0 := by
    rw [MvPowerSeries.constantCoeff_map, hg0, map_zero]
  obtain ⟨h_rem, hh_rem⟩ := mvPowerSeries_p_dvd_pow_sub_expand p g
  have hh_rem_const : MvPowerSeries.constantCoeff h_rem = 0 := by
    have h1 : (p : W) * MvPowerSeries.constantCoeff h_rem = 0 := by
      have h2 := congrArg MvPowerSeries.constantCoeff hh_rem
      rw [map_sub, map_pow, hg1_const, zero_pow hp.out.ne_zero, MvPowerSeries.constantCoeff_expand,
        hg0, sub_self, map_mul, map_natCast] at h2
      exact h2.symm
    exact (mul_eq_zero.mp h1).resolve_left ((WittVector.irreducible (k := k) p).ne_zero)
  have hu_rem : IsUnit ((1 : Q) + h_rem) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_one, hh_rem_const, add_zero]
    exact isUnit_one
  let π₁ : TowerRing p g 1 := Ideal.Quotient.mk (towerIdeal p g 1) g1
  let u₁ : (TowerRing p g 1)ˣ := (hu_rem.map (Ideal.Quotient.mk (towerIdeal p g 1))).unit
  have hπ₁_pow : π₁ ^ p = (u₁ : TowerRing p g 1) * (p : TowerRing p g 1) := by
    have hrel : Ideal.Quotient.mk (towerIdeal p g 1) (MvPowerSeries.expand p hp.out.ne_zero g) =
        (p : TowerRing p g 1) := by
      rw [eq_comm, ← sub_eq_zero, ← map_natCast (Ideal.Quotient.mk (towerIdeal p g 1)), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      simpa only [towerIdeal, pow_one] using
        Ideal.mem_span_singleton_self ((p : Q) - MvPowerSeries.expand p hp.out.ne_zero g)
    have hmul : g1 ^ p = MvPowerSeries.expand p hp.out.ne_zero g + (p : Q) * h_rem := by
      linear_combination hh_rem
    calc π₁ ^ p = Ideal.Quotient.mk (towerIdeal p g 1) (g1 ^ p) := (map_pow _ _ _).symm
      _ = Ideal.Quotient.mk (towerIdeal p g 1) (MvPowerSeries.expand p hp.out.ne_zero g) +
            (p : TowerRing p g 1) * Ideal.Quotient.mk (towerIdeal p g 1) h_rem := by
          rw [hmul, map_add, map_mul, map_natCast]
      _ = (p : TowerRing p g 1) +
            (p : TowerRing p g 1) * Ideal.Quotient.mk (towerIdeal p g 1) h_rem := by rw [hrel]
      _ = (u₁ : TowerRing p g 1) * (p : TowerRing p g 1) := by
          change _ = Ideal.Quotient.mk (towerIdeal p g 1) (1 + h_rem) * (p : TowerRing p g 1)
          rw [map_add, map_one]
          ring
  let π₀ : A₀ := ofA₀ 1 π₁
  let u₀ : A₀ˣ := Units.map (ofA₀ 1).toMonoidHom u₁
  have hπ₀_pow : π₀ ^ p = (u₀ : A₀) * (p : A₀) := by
    change (ofA₀ 1 π₁) ^ p = ofA₀ 1 u₁ * (p : A₀)
    rw [← map_pow, hπ₁_pow, map_mul, map_natCast]
  have hFrob_surj : ∀ x : A₀, ∃ y : A₀, (p : A₀) ∣ x - y ^ p := by
    intro x
    obtain ⟨n, y, rfl⟩ := Ring.DirectLimit.exists_of x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    let f1 : Q := MvPowerSeries.map frobW.symm.toRingHom f
    obtain ⟨q₀, hq₀⟩ := mvPowerSeries_p_dvd_pow_sub_expand p f
    let mk1 : Q →+* TowerRing p g (n + 1) := Ideal.Quotient.mk (towerIdeal p g (n + 1))
    refine ⟨ofA₀ (n + 1) (mk1 f1), ⟨-ofA₀ (n + 1) (mk1 q₀), ?_⟩⟩
    have hexp : MvPowerSeries.expand (p ^ (n + 1 - n)) (pow_ne_zero (n + 1 - n) hp.out.ne_zero) f =
        MvPowerSeries.expand p hp.out.ne_zero f :=
      mvPowerSeries_expand_congr (by simp) _ hp.out.ne_zero f
    have hstep : ofA₀ n (Ideal.Quotient.mk (towerIdeal p g n) f) =
        ofA₀ (n + 1) (mk1 (MvPowerSeries.expand p hp.out.ne_zero f)) := by
      rw [← Ring.DirectLimit.of_f (G := TowerRing p g) (f := fun _ _ h ↦ towerMap p g h)
        (Nat.le_succ n)]
      exact congrArg (ofA₀ (n + 1)) ((towerMap_mk p g (Nat.le_succ n) f).trans
        (congrArg mk1 hexp))
    have hq_eq : MvPowerSeries.expand p hp.out.ne_zero f - f1 ^ p = (p : Q) * (-q₀) := by
      linear_combination -hq₀
    rw [hstep, ← map_pow, ← map_sub, ← map_neg, ← map_natCast (ofA₀ (n + 1)), ← map_mul]
    apply congrArg (ofA₀ (n + 1))
    rw [← map_pow, ← map_sub, ← map_neg, ← map_natCast mk1, ← map_mul]
    exact congrArg mk1 hq_eq
  have hFrob_inj : ∀ y : A₀, (p : A₀) ∣ y ^ p → π₀ ∣ y := by
    intro y ⟨z, hz⟩
    obtain ⟨n₁, y₁, rfl⟩ := Ring.DirectLimit.exists_of y
    obtain ⟨n₂, z₂, rfl⟩ := Ring.DirectLimit.exists_of z
    let N : ℕ := max (max n₁ n₂) 1
    have h1N : n₁ ≤ N := le_trans (le_max_left n₁ n₂) (le_max_left _ 1)
    have h2N : n₂ ≤ N := le_trans (le_max_right n₁ n₂) (le_max_left _ 1)
    have h1_le_N : 1 ≤ N := le_max_right _ 1
    let yN : TowerRing p g N := towerMap p g h1N y₁
    let zN : TowerRing p g N := towerMap p g h2N z₂
    have heq_A₀ : ofA₀ N (yN ^ p - (p : TowerRing p g N) * zN) = 0 := by
      have hyN : ofA₀ N yN = ofA₀ n₁ y₁ :=
        Ring.DirectLimit.of_f (G := TowerRing p g) (f := fun _ _ h ↦ towerMap p g h) h1N y₁
      have hzN : ofA₀ N zN = ofA₀ n₂ z₂ :=
        Ring.DirectLimit.of_f (G := TowerRing p g) (f := fun _ _ h ↦ towerMap p g h) h2N z₂
      rw [map_sub, map_pow, map_mul, map_natCast, hyN, hzN, hz, sub_self]
    obtain ⟨M, hNM, hM⟩ := Ring.DirectLimit.of.zero_exact heq_A₀
    have h1_le_M : 1 ≤ M := le_trans h1_le_N hNM
    let yM : TowerRing p g M := towerMap p g hNM yN
    let zM : TowerRing p g M := towerMap p g hNM zN
    have hyM_eq : yM ^ p = (p : TowerRing p g M) * zM := by
      have h1 : towerMap p g hNM (yN ^ p - (p : TowerRing p g N) * zN) = 0 := hM
      rw [map_sub, map_pow, map_mul, map_natCast] at h1
      exact sub_eq_zero.mp h1
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective yM
    obtain ⟨wM, hwM⟩ := Ideal.Quotient.mk_surjective zM
    have hfp_mem : f ^ p - (p : Q) * wM ∈ towerIdeal p g M := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_mul, map_natCast, hf, hwM,
        hyM_eq, sub_self]
    obtain ⟨qM, hqM⟩ := Ideal.mem_span_singleton.mp hfp_mem
    let red : Q →+* MvPowerSeries (Fin d) k := MvPowerSeries.map WittVector.constantCoeff
    let πQ : Q := MvPowerSeries.expand (p ^ (M - 1)) (pow_ne_zero (M - 1) hp.out.ne_zero) g1
    have hπQ_pow : red πQ ^ p =
        red (MvPowerSeries.expand (p ^ M) (pow_ne_zero M hp.out.ne_zero) g) := by
      have hexpM : MvPowerSeries.expand (p ^ (M - 1)) (pow_ne_zero (M - 1) hp.out.ne_zero)
          (MvPowerSeries.expand p hp.out.ne_zero g) =
          MvPowerSeries.expand (p ^ M) (pow_ne_zero M hp.out.ne_zero) g := by
        rw [← MvPowerSeries.expand_mul]
        exact mvPowerSeries_expand_congr (by rw [← pow_succ, Nat.sub_add_cancel h1_le_M]) _ _ g
      have h1 : (p : Q) ∣ πQ ^ p -
          MvPowerSeries.expand (p ^ M) (pow_ne_zero M hp.out.ne_zero) g := by
        have h2 : MvPowerSeries.expand (p ^ (M - 1)) (pow_ne_zero (M - 1) hp.out.ne_zero)
            (g1 ^ p - MvPowerSeries.expand p hp.out.ne_zero g) =
            πQ ^ p - MvPowerSeries.expand (p ^ M) (pow_ne_zero M hp.out.ne_zero) g := by
          rw [map_sub, map_pow, hexpM]
        rw [← h2, hh_rem, map_mul, map_natCast]
        exact dvd_mul_right _ _
      obtain ⟨c, hc⟩ := h1
      have hred_p : red (p : Q) = 0 := by
        rw [map_natCast, ← map_natCast (MvPowerSeries.C (σ := Fin d) (R := k)),
          CharP.cast_eq_zero k p, map_zero]
      have hsub0 : red πQ ^ p -
          red (MvPowerSeries.expand (p ^ M) (pow_ne_zero M hp.out.ne_zero) g) = 0 := by
        rw [← map_pow, ← map_sub, hc, map_mul, hred_p, zero_mul]
      exact sub_eq_zero.mp hsub0
    have hdvd_mod : red πQ ^ p ∣ red f ^ p := by
      have hred_p : red (p : Q) = 0 := by
        rw [map_natCast, ← map_natCast (MvPowerSeries.C (σ := Fin d) (R := k)),
          CharP.cast_eq_zero k p, map_zero]
      have h1 := congrArg red hqM
      rw [map_sub, map_pow, map_mul, hred_p, zero_mul, sub_zero, map_mul, map_sub, hred_p,
        zero_sub, neg_mul, ← hπQ_pow] at h1
      exact ⟨-red qM, by linear_combination h1⟩
    have hnorm : IsIntegrallyClosed (MvPowerSeries (Fin d) k) := mv_normal k d
    have hdvd_k : red πQ ∣ red f :=
      (IsIntegrallyClosed.pow_dvd_pow_iff hp.out.ne_zero).mp hdvd_mod
    obtain ⟨qbar, hqbar⟩ := hdvd_k
    have hred_surj : Function.Surjective red := fun s ↦ by
      refine ⟨fun α ↦ (WittVector.constantCoeff_surjective p (MvPowerSeries.coeff α s)).choose, ?_⟩
      ext α
      simp only [red]
      exact (WittVector.constantCoeff_surjective p (MvPowerSeries.coeff α s)).choose_spec
    obtain ⟨q, hq⟩ := hred_surj qbar
    have hker_red : (p : Q) ∣ f - πQ * q := by
      rw [← map_natCast (MvPowerSeries.C (σ := Fin d) (R := W)),
        MvPowerSeries.C_dvd_iff_dvd_coeff]
      intro α
      rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero]
      have h1 : red (f - πQ * q) = 0 := by rw [map_sub, map_mul, hq, hqbar, sub_self]
      have h2 := congrArg (MvPowerSeries.coeff α) h1
      rw [MvPowerSeries.coeff_map, map_zero, map_sub] at h2
      exact h2
    obtain ⟨r, hr⟩ := hker_red
    have hπM_eq : towerMap p g h1_le_M π₁ = Ideal.Quotient.mk (towerIdeal p g M) πQ := by
      rw [towerMap_mk]
    have hπM_dvd_p : towerMap p g h1_le_M π₁ ∣ (p : TowerRing p g M) := by
      have hp1 : π₁ ∣ (p : TowerRing p g 1) :=
        (dvd_pow_self π₁ hp.out.ne_zero).trans ⟨(u₁⁻¹ : (TowerRing p g 1)ˣ), by
          rw [hπ₁_pow, mul_comm (u₁ : TowerRing p g 1), mul_assoc, Units.mul_inv, mul_one]⟩
      obtain ⟨c, hc⟩ := hp1
      exact ⟨towerMap p g h1_le_M c, by rw [← map_mul, ← hc, map_natCast]⟩
    have hπM_dvd_yM : towerMap p g h1_le_M π₁ ∣ yM := by
      let mkM : Q →+* TowerRing p g M := Ideal.Quotient.mk (towerIdeal p g M)
      have hf_eq : yM = towerMap p g h1_le_M π₁ * mkM q + (p : TowerRing p g M) * mkM r := by
        rw [← hf, hπM_eq, ← map_mul, ← map_natCast mkM, ← map_mul, ← map_add]
        exact congrArg mkM (by linear_combination hr)
      rw [hf_eq]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hπM_dvd_p _)
    obtain ⟨cM, hcM⟩ := hπM_dvd_yM
    refine ⟨ofA₀ M cM, ?_⟩
    have hy_eq : ofA₀ n₁ y₁ = ofA₀ M yM :=
      (Ring.DirectLimit.of_f (G := TowerRing p g) (f := fun _ _ h ↦ towerMap p g h) h1N y₁).symm
        |>.trans (Ring.DirectLimit.of_f (G := TowerRing p g) (f := fun _ _ h ↦ towerMap p g h)
          hNM yN).symm
    have hπ_eq : π₀ = ofA₀ M (towerMap p g h1_le_M π₁) :=
      (Ring.DirectLimit.of_f (G := TowerRing p g) (f := fun _ _ h ↦ towerMap p g h)
        h1_le_M π₁).symm
    rw [hy_eq, hcM, map_mul, ← hπ_eq]
  exact ⟨π₀, u₀, hπ₀_pow, hFrob_surj, hFrob_inj⟩

private lemma adicCompletion_frob_of_pre {A₀ : Type u} [CommRing A₀]
    (hp_reg_A₀ : ∀ x : A₀, (p : A₀) * x = 0 → x = 0)
    (π₀ : A₀) (u₀ : A₀ˣ) (hπ₀_pow : π₀ ^ p = (u₀ : A₀) * (p : A₀))
    (hFrob_surj_A₀ : ∀ x : A₀, ∃ y : A₀, (p : A₀) ∣ x - y ^ p)
    (hFrob_inj_A₀ : ∀ y : A₀, (p : A₀) ∣ y ^ p → π₀ ∣ y) :
    let I₀ : Ideal A₀ := Ideal.span {(p : A₀)}
    let A := AdicCompletion I₀ A₀
    IsAdicComplete (Ideal.span {(p : A)}) A ∧
      (∀ x : A, (p : A) * x = 0 → x = 0) ∧
      (algebraMap A₀ A π₀) ^ p =
        ((Units.map (algebraMap A₀ A).toMonoidHom u₀ : Aˣ) : A) * (p : A) ∧
      (∀ x : A, ∃ y : A, (p : A) ∣ x - y ^ p) ∧
      (∀ y : A, (p : A) ∣ y ^ p → algebraMap A₀ A π₀ ∣ y) := by
  let I₀ : Ideal A₀ := Ideal.span {(p : A₀)}
  have hI₀_fg : I₀.FG := Submodule.fg_span_singleton (p : A₀)
  let A := AdicCompletion I₀ A₀
  have hI₀_map : I₀.map (algebraMap A₀ A) = Ideal.span {(p : A)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hcomp_p : IsAdicComplete (Ideal.span {(p : A)}) A := by
    rw [← hI₀_map]
    exact AdicCompletion.isAdicComplete_self I₀ hI₀_fg
  have hp_reg_A : ∀ x : A, (p : A) * x = 0 → x = 0 := by
    intro x hx
    apply AdicCompletion.ext
    intro n
    have hsucc : (p : A₀) • x.val (n + 1) = 0 := by
      have h1 := congrArg (fun z : A ↦ z.val (n + 1)) hx
      change (p : A₀ ⧸ (I₀ ^ (n + 1) • ⊤ : Ideal A₀)) * x.val (n + 1) = 0 at h1
      simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_natCast] using h1
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
    rw [← hy, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
      Ideal.span_singleton_pow] at hsucc
    have hsucc' : (p : A₀) * y ∈ Ideal.span {(p : A₀) ^ (n + 1)} := hsucc
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hsucc'
    have hy_eq : y = (p : A₀) ^ n * z := by
      apply sub_eq_zero.mp
      apply hp_reg_A₀
      rw [mul_sub, hz, pow_succ', mul_assoc, sub_self]
    have hxn : x.val n = AdicCompletion.transitionMap I₀ A₀ (Nat.le_succ n) (x.val (n + 1)) :=
      (x.property (Nat.le_succ n)).symm
    rw [hxn, ← hy]
    change Submodule.Quotient.mk y = 0
    rw [hy_eq, Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map, Algebra.algebraMap_self,
      Ideal.map_id, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  let π : A := algebraMap A₀ A π₀
  let u : Aˣ := Units.map (algebraMap A₀ A).toMonoidHom u₀
  have hπp : π ^ p = (u : A) * (p : A) := by
    change (algebraMap A₀ A π₀) ^ p = algebraMap A₀ A u₀ * (p : A)
    rw [← map_pow, hπ₀_pow, map_mul, map_natCast]
  have hmodP_lift (x : A) : ∃ x₀ : A₀, (p : A) ∣ x - algebraMap A₀ A x₀ := by
    obtain ⟨x₀, hx₀⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hI₀_fg 1 x
    rw [pow_one, hI₀_map, Ideal.mem_span_singleton] at hx₀
    exact ⟨x₀, hx₀⟩
  have hmodP_inj (x₀ : A₀) (hx₀ : (p : A) ∣ algebraMap A₀ A x₀) : (p : A₀) ∣ x₀ := by
    have hmem : algebraMap A₀ A x₀ ∈ (I₀ ^ 1).map (algebraMap A₀ A) := by
      rw [pow_one, hI₀_map, Ideal.mem_span_singleton]
      exact hx₀
    have hmem₀ : x₀ ∈ I₀ ^ 1 := (AdicCompletion.algebraMap_mem_map_pow_iff 1).mp hmem
    rwa [pow_one, Ideal.mem_span_singleton] at hmem₀
  have hFrob_surj_A : ∀ x : A, ∃ y : A, (p : A) ∣ x - y ^ p := by
    intro x
    obtain ⟨x₀, hx₀⟩ := hmodP_lift x
    obtain ⟨y₀, hy₀⟩ := hFrob_surj_A₀ x₀
    refine ⟨algebraMap A₀ A y₀, ?_⟩
    have hy₀' : (p : A) ∣ algebraMap A₀ A x₀ - (algebraMap A₀ A y₀) ^ p := by
      obtain ⟨c, hc⟩ := hy₀
      exact ⟨algebraMap A₀ A c, by rw [← map_pow, ← map_sub, hc, map_mul, map_natCast]⟩
    simpa only [sub_add_sub_cancel] using dvd_add hx₀ hy₀'
  have hFrob_inj_A : ∀ y : A, (p : A) ∣ y ^ p → π ∣ y := by
    intro y hy
    obtain ⟨y₀, ⟨z, hz⟩⟩ := hmodP_lift y
    have hy₀p : (p : A) ∣ algebraMap A₀ A (y₀ ^ p) := by
      rw [map_pow]
      have h1 : y = algebraMap A₀ A y₀ + (p : A) * z := by linear_combination hz
      have h2 : (p : A) ∣ (algebraMap A₀ A y₀ + (p : A) * z) ^ p - (algebraMap A₀ A y₀) ^ p := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow,
          map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
          zero_mul, add_zero, map_pow, sub_self]
      rw [← h1] at h2
      simpa only [sub_sub_cancel] using dvd_sub hy h2
    obtain ⟨c₀, hc₀⟩ := hFrob_inj_A₀ y₀ (hmodP_inj (y₀ ^ p) hy₀p)
    have hπ_dvd_p : π ∣ (p : A) := (dvd_pow_self π hp.out.ne_zero).trans ⟨(u⁻¹ : Aˣ), by
      rw [hπp, mul_comm (u : A), mul_assoc, Units.mul_inv, mul_one]⟩
    have hy_eq : y = π * algebraMap A₀ A c₀ + (p : A) * z := by
      rw [← map_mul, ← hc₀]
      linear_combination hz
    rw [hy_eq]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hπ_dvd_p _)
  exact ⟨hcomp_p, hp_reg_A, hπp, hFrob_surj_A, hFrob_inj_A⟩

theorem fromSeries {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [CharZero R]
    (hg0 : MvPowerSeries.constantCoeff g = 0)
    (e₀ : (MvPowerSeries (Fin d) (WittVector p k) ⧸ Ideal.span {(p : MvPowerSeries (Fin d)
      (WittVector p k)) - g}) ≃+* R) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Nontrivial A) (_ : Algebra R A)
      (_ : TauCeti.Perfectoid.IsIntegralPerfectoid p A)
      (_ : Fact ¬IsUnit (p : A)),
      IsSMulRegular A (p : A) ∧
      (∃ (w : PreTilt A p) (u : Aˣ), w.untilt ^ p = (u : A) * (p : A)) ∧
      (∀ N : ℕ, Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
        (A ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A))) := by
  let W := WittVector p k
  let Q := MvPowerSeries (Fin d) W
  have hI0 : towerIdeal p g 0 = Ideal.span {(p : Q) - g} := by
    simp only [towerIdeal, pow_zero, MvPowerSeries.expand_one, AlgHom.id_apply]
    rfl
  let eR : R ≃+* TowerRing p g 0 := e₀.symm.trans (Ideal.quotEquivOfEq hI0.symm)
  let algStage (n : ℕ) : Algebra R (TowerRing p g n) :=
    ((towerMap p g (Nat.zero_le n)).comp eR.toRingHom).toAlgebra
  have hfree_stage (n : ℕ) : let _ := algStage n; Module.Free R (TowerRing p g n) := by
    let _ := algStage n
    let _ : Algebra (TowerRing p g 0) (TowerRing p g n) := (towerMap p g (Nat.zero_le n)).toAlgebra
    have hfree0 : Module.Free (TowerRing p g 0) (TowerRing p g n) := towerRing_free_zero p g n
    let b0 := Module.Free.chooseBasis (TowerRing p g 0) (TowerRing p g n)
    let e_lin : (Module.Free.ChooseBasisIndex (TowerRing p g 0) (TowerRing p g n) →₀ R) ≃ₗ[R]
        TowerRing p g n :=
      { toFun := fun c ↦ b0.repr.symm (c.mapRange eR (map_zero eR))
        invFun := fun x ↦ (b0.repr x).mapRange eR.symm (map_zero eR.symm)
        left_inv := fun c ↦ by
          dsimp only
          rw [LinearEquiv.apply_symm_apply]
          ext i
          simp
        right_inv := fun x ↦ by
          dsimp only
          have h1 : ((b0.repr x).mapRange eR.symm (map_zero eR.symm)).mapRange eR (map_zero eR) =
              b0.repr x := by
            ext i
            simp
          rw [h1, LinearEquiv.symm_apply_apply]
        map_add' := fun c₁ c₂ ↦ by
          rw [Finsupp.mapRange_add (map_add eR), map_add]
        map_smul' := fun r c ↦ by
          have h1 : (r • c).mapRange eR (map_zero eR) = eR r • c.mapRange eR (map_zero eR) := by
            ext i
            simp [map_mul]
          rw [h1, map_smul, RingHom.id_apply]
          rfl }
    exact Module.Free.of_equiv e_lin
  have hflat_stage (n : ℕ) : let _ := algStage n; Module.Flat R (TowerRing p g n) := by
    let _ := algStage n
    have := hfree_stage n
    infer_instance
  have hp_reg_stage (n : ℕ) : ∀ x : TowerRing p g n, (p : TowerRing p g n) * x = 0 → x = 0 := by
    let _ := algStage n
    have := hfree_stage n
    have hp_ne : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    let b := Module.Free.chooseBasis R (TowerRing p g n)
    intro x hx
    have hsmul : (p : R) • x = 0 := by
      rw [Algebra.smul_def, map_natCast]
      exact hx
    apply b.repr.injective
    ext i
    rw [map_zero, Finsupp.zero_apply]
    have hi : (p : R) * (b.repr x i) = 0 := by
      have h1 := congrArg (fun f ↦ f i) (map_smul b.repr (p : R) x)
      rw [hsmul, map_zero, Finsupp.zero_apply, Finsupp.smul_apply, smul_eq_mul] at h1
      exact h1.symm
    exact (mul_eq_zero.mp hi).resolve_left hp_ne
  have hds : DirectedSystem (TowerRing p g) (fun _ _ h ↦ towerMap p g h) :=
    towerMap_directedSystem p g
  let fAlg : ∀ {m n : ℕ}, m ≤ n →
      let _ := algStage m; let _ := algStage n
      TowerRing p g m →ₐ[R] TowerRing p g n := fun {m n} h ↦
    let _ := algStage m
    let _ := algStage n
    { toRingHom := towerMap p g h
      commutes' := fun r ↦ by
        change towerMap p g h (towerMap p g (Nat.zero_le m) (eR r)) =
          towerMap p g (Nat.zero_le n) (eR r)
        exact hds.map_map (Nat.zero_le m) h (eR r) }
  have hds_alg : DirectedSystem (TowerRing p g) (fun _ _ h ↦ fAlg h) :=
    { map_self := hds.map_self, map_map := hds.map_map }
  let A₀ : Type u := Ring.DirectLimit (TowerRing p g) (fun _ _ h ↦ towerMap p g h)
  let _ : Algebra R A₀ := ringDirectLimitAlgebra (TowerRing p g) (fun _ _ h ↦ fAlg h)
  have hflat_A₀ : Module.Flat R A₀ := flat_ringDirectLimit (TowerRing p g) (fun _ _ h ↦ fAlg h)
  let stageToK (n : ℕ) : TowerRing p g n →+* k :=
    Ideal.Quotient.lift (towerIdeal p g n)
      (WittVector.constantCoeff.comp MvPowerSeries.constantCoeff)
      (fun f hf ↦ by
        rw [towerIdeal, Ideal.mem_span_singleton] at hf
        obtain ⟨q₀, rfl⟩ := hf
        simp only [RingHom.comp_apply, map_mul, map_sub, map_natCast,
          MvPowerSeries.constantCoeff_expand, hg0, map_zero, sub_zero, CharP.cast_eq_zero,
          zero_mul])
  have hstageToK_compat : ∀ (m n : ℕ) (h : m ≤ n) (x : TowerRing p g m),
      stageToK n (towerMap p g h x) = stageToK m x := by
    intro m n h x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [towerMap_mk]
    change WittVector.constantCoeff (MvPowerSeries.constantCoeff
        (MvPowerSeries.expand (p ^ (n - m)) _ f)) =
      WittVector.constantCoeff (MvPowerSeries.constantCoeff f)
    rw [MvPowerSeries.constantCoeff_expand]
  let A₀ToK : A₀ →+* k := Ring.DirectLimit.lift (TowerRing p g) (fun _ _ h ↦ towerMap p g h)
    k stageToK hstageToK_compat
  have hFF_A₀ : Module.FaithfullyFlat R A₀ := by
    refine ⟨fun 𝔪 h𝔪 htop ↦ ?_⟩
    have h𝔪_eq : 𝔪 = maximalIdeal R := IsLocalRing.eq_maximalIdeal h𝔪
    subst h𝔪_eq
    have h1_mem : (1 : A₀) ∈ (maximalIdeal R).map (algebraMap R A₀) := by
      have h1 : (1 : A₀) ∈ maximalIdeal R • (⊤ : Submodule R A₀) := htop.symm ▸ trivial
      rwa [Ideal.smul_top_eq_map] at h1
    have hker_le : (maximalIdeal R).map (algebraMap R A₀) ≤ RingHom.ker A₀ToK := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker]
      have h0 : stageToK 0 (eR r) = 0 := by
        obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (eR r)
        rw [← hf]
        change (MvPowerSeries.constantCoeff f).coeff 0 = 0
        by_contra hc
        have huW : IsUnit (MvPowerSeries.constantCoeff f) :=
          WittVector.isUnit_of_coeff_zero_ne_zero _ hc
        have huQ : IsUnit f := MvPowerSeries.isUnit_iff_constantCoeff.mpr huW
        have hur : IsUnit r := by
          have hu0 : IsUnit (eR r) := hf ▸ huQ.map (Ideal.Quotient.mk (towerIdeal p g 0))
          simpa using hu0.map eR.symm
        exact ((mem_maximalIdeal r).mp hr) hur
      have hcomp : A₀ToK (algebraMap R A₀ r) = stageToK 0 (eR r) := by
        have halg : algebraMap R A₀ r =
            Ring.DirectLimit.of (TowerRing p g) (fun _ _ h ↦ towerMap p g h) 0
              (towerMap p g (Nat.zero_le 0) (eR r)) :=
          (ringDirectLimit_of_algebraMap (TowerRing p g) (fun _ _ h ↦ fAlg h) 0 r).symm
        rw [halg, hds.map_self]
        exact Ring.DirectLimit.lift_of _ _ _ _ _
      exact hcomp.trans h0
    have h1_zero : A₀ToK 1 = 0 := RingHom.mem_ker.mp (hker_le h1_mem)
    rw [map_one] at h1_zero
    exact one_ne_zero h1_zero
  have hp_reg_A₀ : ∀ x : A₀, (p : A₀) * x = 0 → x = 0 := by
    intro x hx
    obtain ⟨n, y, rfl⟩ := Ring.DirectLimit.exists_of x
    have hzero : Ring.DirectLimit.of (TowerRing p g) (fun _ _ h ↦ towerMap p g h) n
        ((p : TowerRing p g n) * y) = 0 := by
      simpa only [map_mul, map_natCast] using hx
    obtain ⟨m, hnm, hm⟩ := Ring.DirectLimit.of.zero_exact hzero
    have hm' : (p : TowerRing p g m) * towerMap p g hnm y = 0 := by
      simpa only [map_mul, map_natCast] using hm
    have hy0 : towerMap p g hnm y = 0 := hp_reg_stage m _ hm'
    rw [← Ring.DirectLimit.of_f (G := TowerRing p g) (f := fun _ _ h ↦ towerMap p g h) hnm y,
      hy0, map_zero]
  obtain ⟨π₀, u₀, hπ₀_pow, hFrob_surj_A₀, hFrob_inj_A₀⟩ := towerDirectLimit_frob_properties p g hg0
  let I₀ : Ideal A₀ := Ideal.span {(p : A₀)}
  have hI₀_fg : I₀.FG := Submodule.fg_span_singleton (p : A₀)
  let A : Type u := AdicCompletion I₀ A₀
  let _ : Algebra R A := ((algebraMap A₀ A).comp (algebraMap R A₀)).toAlgebra
  obtain ⟨hcomp_p, hp_reg_A, hπp, hFrob_surj_A, hFrob_inj_A⟩ :=
    adicCompletion_frob_of_pre p hp_reg_A₀ π₀ u₀ hπ₀_pow hFrob_surj_A₀ hFrob_inj_A₀
  have hquot_equiv (N : ℕ) :
      (A ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A)) ≃ₐ[R ⧸ Ideal.span {(p : R) ^ N}]
        (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)) := by
    have hmapA : (Ideal.span {(p : R) ^ N}).map (algebraMap R A) =
        (I₀ ^ N).map (algebraMap A₀ A) := by
      rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast, Ideal.span_singleton_pow,
        Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
    have hmapA₀ : (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀) = I₀ ^ N := by
      rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast, Ideal.span_singleton_pow]
    let eRing : (A ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A)) ≃+*
        (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)) :=
      ((Ideal.quotEquivOfEq hmapA).trans
        (AdicCompletion.quotientMapPowAlgEquiv hI₀_fg N).toRingEquiv).trans
        (Ideal.quotEquivOfEq hmapA₀.symm)
    refine AlgEquiv.ofRingEquiv (f := eRing) fun x ↦ ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.quotEquivOfEq hmapA₀.symm
        (AdicCompletion.quotientMapPowAlgEquiv hI₀_fg N
          (Ideal.Quotient.mk ((I₀ ^ N).map (algebraMap A₀ A))
            (AdicCompletion.of I₀ A₀ (algebraMap R A₀ r)))) =
      Ideal.Quotient.mk ((Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)) (algebraMap R A₀ r)
    rw [AdicCompletion.quotientMapPowAlgEquiv_mk, AdicCompletion.evalₐ_of]
    rfl
  have hFF_quot (N : ℕ) :
      Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
        (A ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A)) := by
    have : Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
        (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)) :=
      faithfullyFlat_quotient_map (Ideal.span {(p : R) ^ N})
    exact Module.FaithfullyFlat.of_linearEquiv _ _ (hquot_equiv N).toLinearEquiv
  have hnt_A : Nontrivial A := by
    have : Nontrivial (A₀ ⧸ (Ideal.span {(p : R) ^ 1}).map (algebraMap R A₀)) := by
      have hp_ker : (Ideal.span {(p : R) ^ 1}).map (algebraMap R A₀) ≤ RingHom.ker A₀ToK := by
        rw [Ideal.map_span, Set.image_singleton, pow_one, map_natCast]
        exact (Ideal.span_singleton_le_iff_mem _).mpr
          (by rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero])
      let gK := Ideal.Quotient.lift _ A₀ToK (fun _ h ↦ RingHom.mem_ker.mp (hp_ker h))
      exact ⟨0, 1, fun h01 ↦
        (one_ne_zero : (1 : k) ≠ 0) (by simpa [gK] using congrArg gK h01.symm)⟩
    have hnt_Ap : Nontrivial (A ⧸ (Ideal.span {(p : R) ^ 1}).map (algebraMap R A)) :=
      (hquot_equiv 1).toEquiv.nontrivial
    obtain ⟨x, y, hxy⟩ := hnt_Ap.exists_pair_ne
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨a, b, fun hab ↦ hxy (congrArg _ hab)⟩
  obtain ⟨hPerf_A, hFact_A, w, u', hwp⟩ :=
    isIntegralPerfectoid_of_frobenius_bijective hp_reg_A (algebraMap A₀ A π₀)
      (Units.map (algebraMap A₀ A).toMonoidHom u₀) hπp hFrob_surj_A hFrob_inj_A
  have hsmul_reg : IsSMulRegular A (p : A) := fun a b hab ↦ by
    dsimp only at hab
    exact sub_eq_zero.mp (hp_reg_A (a - b) (by
      rw [mul_sub, ← smul_eq_mul, ← smul_eq_mul, hab, sub_self]))
  exact ⟨A, inferInstance, hnt_A, inferInstance, hPerf_A, hFact_A, hsmul_reg,
    ⟨w, u', hwp⟩, hFF_quot⟩

end PerfectoidTowerConstructions

end DirectSummand
end

section
-- presentation
open IsLocalRing
namespace WTower
private lemma powerSeries_mem_maximalIdeal_iff {A : Type*} [CommRing A] [IsLocalRing A]
    (f : PowerSeries A) :
    f ∈ maximalIdeal (PowerSeries A) ↔ PowerSeries.constantCoeff f ∈ maximalIdeal A := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]

private lemma powerSeries_X_mem_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A] :
    (PowerSeries.X : PowerSeries A) ∈ maximalIdeal (PowerSeries A) := by
  rw [powerSeries_mem_maximalIdeal_iff, PowerSeries.constantCoeff_X]
  exact (maximalIdeal A).zero_mem

private lemma powerSeries_map_constantCoeff_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A] :
    (maximalIdeal (PowerSeries A)).map PowerSeries.constantCoeff = maximalIdeal A := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    exact (powerSeries_mem_maximalIdeal_iff f).mp hf
  · intro a ha
    have hCa : PowerSeries.C a ∈ maximalIdeal (PowerSeries A) := by
      rw [powerSeries_mem_maximalIdeal_iff, PowerSeries.constantCoeff_C]
      exact ha
    have := Ideal.mem_map_of_mem PowerSeries.constantCoeff hCa
    simpa using this

private lemma powerSeries_mem_span_X_pow_of_coeff_zero {A : Type*} [CommRing A] :
    ∀ (k : ℕ) (f : PowerSeries A),
      (∀ i < k, PowerSeries.coeff i f = 0) → f ∈ Ideal.span {(PowerSeries.X : PowerSeries A) ^ k} := by
  intro k
  induction k with
  | zero =>
    intro f _
    simp
  | succ k ih =>
    intro f hf
    have hf0 : PowerSeries.constantCoeff f = 0 := by
      have := hf 0 (Nat.succ_pos k)
      simpa using this
    let g : PowerSeries A := PowerSeries.mk fun i ↦ PowerSeries.coeff (i + 1) f
    have hfg : f = PowerSeries.X * g := by
      ext i
      cases i with
      | zero => simpa using hf0
      | succ i =>
        rw [PowerSeries.coeff_succ_X_mul]
        simp [g]
    have hg : ∀ i < k, PowerSeries.coeff i g = 0 := fun i hi ↦ by
      simp only [g, PowerSeries.coeff_mk]
      exact hf (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (ih g hg)
    rw [Ideal.mem_span_singleton]
    refine ⟨q, ?_⟩
    rw [hfg, hq, pow_succ']
    ring

private lemma ideal_pow_mono_left {A : Type*} [CommRing A] {I J : Ideal A} (h : I ≤ J) (k : ℕ) :
    I ^ k ≤ J ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih h

private lemma powerSeries_mem_maximalIdeal_pow_iff {A : Type*} [CommRing A] [IsLocalRing A] :
    ∀ (k : ℕ) (f : PowerSeries A),
      f ∈ maximalIdeal (PowerSeries A) ^ k ↔
        ∀ i < k, PowerSeries.coeff i f ∈ maximalIdeal A ^ (k - i) := by
  intro k
  induction k with
  | zero =>
    intro f
    simp
  | succ k ih =>
    intro f
    constructor
    · intro hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro a ha b hb i hi
        rw [PowerSeries.coeff_mul]
        refine Ideal.sum_mem _ fun p hp ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        by_cases hp2 : p.2 = 0
        · have hp1 : p.1 = i := by omega
          rw [hp1, hp2]
          have hb0 : PowerSeries.coeff 0 b ∈ maximalIdeal A := by
            have := (powerSeries_mem_maximalIdeal_iff b).mp hb
            simpa using this
          by_cases hik : i < k
          · have ha1 : PowerSeries.coeff i a ∈ maximalIdeal A ^ (k - i) := (ih a).mp ha i hik
            have hmul := Ideal.mul_mem_mul ha1 hb0
            have hsub : k + 1 - i = (k - i) + 1 := by omega
            rw [hsub, pow_succ]
            exact hmul
          · have hik_eq : i = k := by omega
            rw [hik_eq]
            have hsub : k + 1 - k = 1 := by omega
            rw [hsub, pow_one]
            exact (maximalIdeal A).mul_mem_left _ hb0
        · have hp1_lt : p.1 < k := by omega
          have ha1 : PowerSeries.coeff p.1 a ∈ maximalIdeal A ^ (k - p.1) := (ih a).mp ha p.1 hp1_lt
          have hle : k + 1 - i ≤ k - p.1 := by omega
          exact (maximalIdeal A ^ (k + 1 - i)).mul_mem_right _ (Ideal.pow_le_pow_right hle ha1)
      · intro a b ha hb i hi
        rw [map_add]
        exact Ideal.add_mem _ (ha i hi) (hb i hi)
    · intro hf
      let poly : PowerSeries A :=
        ∑ i ∈ Finset.range (k + 1), PowerSeries.C (PowerSeries.coeff i f) * PowerSeries.X ^ i
      have hpoly_mem : poly ∈ maximalIdeal (PowerSeries A) ^ (k + 1) := by
        refine Ideal.sum_mem _ fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have hci : PowerSeries.coeff i f ∈ maximalIdeal A ^ (k + 1 - i) := hf i hi
        have hC_mem : PowerSeries.C (PowerSeries.coeff i f) ∈
            maximalIdeal (PowerSeries A) ^ (k + 1 - i) := by
          have hle : (maximalIdeal A).map PowerSeries.C ≤ maximalIdeal (PowerSeries A) := by
            rw [Ideal.map_le_iff_le_comap]
            intro a ha
            rw [Ideal.mem_comap, powerSeries_mem_maximalIdeal_iff, PowerSeries.constantCoeff_C]
            exact ha
          have hpow_le : ((maximalIdeal A).map PowerSeries.C) ^ (k + 1 - i) ≤
              maximalIdeal (PowerSeries A) ^ (k + 1 - i) := ideal_pow_mono_left hle _
          rw [← Ideal.map_pow] at hpow_le
          exact hpow_le (Ideal.mem_map_of_mem PowerSeries.C hci)
        have hX_mem : (PowerSeries.X : PowerSeries A) ^ i ∈ maximalIdeal (PowerSeries A) ^ i :=
          Ideal.pow_mem_pow powerSeries_X_mem_maximalIdeal i
        have hmul := Ideal.mul_mem_mul hC_mem hX_mem
        rw [← pow_add, Nat.sub_add_cancel (by omega)] at hmul
        exact hmul
      have hrem_zero : ∀ i < k + 1, PowerSeries.coeff i (f - poly) = 0 := fun i hi ↦ by
        rw [map_sub, map_sum]
        have hsum : ∑ j ∈ Finset.range (k + 1),
            PowerSeries.coeff i (PowerSeries.C (PowerSeries.coeff j f) * PowerSeries.X ^ j) =
            PowerSeries.coeff i f := by
          rw [Finset.sum_eq_single i]
          · rw [PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
          · intro j _ hji
            rw [PowerSeries.coeff_C_mul_X_pow, if_neg (Ne.symm hji)]
          · intro hni
            exact absurd (Finset.mem_range.mpr hi) hni
        rw [hsum, sub_self]
      have hrem_mem : f - poly ∈ maximalIdeal (PowerSeries A) ^ (k + 1) := by
        have hspan := powerSeries_mem_span_X_pow_of_coeff_zero (k + 1) (f - poly) hrem_zero
        have hle : Ideal.span {(PowerSeries.X : PowerSeries A) ^ (k + 1)} ≤
            maximalIdeal (PowerSeries A) ^ (k + 1) := by
          rw [Ideal.span_singleton_le_iff_mem]
          exact Ideal.pow_mem_pow powerSeries_X_mem_maximalIdeal (k + 1)
        exact hle hspan
      have hf_eq : f = poly + (f - poly) := by ring
      rw [hf_eq]
      exact Ideal.add_mem _ hpoly_mem hrem_mem

private lemma powerSeries_isAdicComplete_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] :
    IsAdicComplete (maximalIdeal (PowerSeries A)) (PowerSeries A) := by
  refine { haus' := ?_, prec' := ?_ }
  · intro f hf
    ext i
    refine IsHausdorff.haus' (I := maximalIdeal A) (M := A) (PowerSeries.coeff i f) fun r ↦ ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have hfi := hf (i + r + 1)
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at hfi
    have hcoeff := (powerSeries_mem_maximalIdeal_pow_iff (i + r + 1) f).mp hfi i (by omega)
    have hle : r ≤ i + r + 1 - i := by omega
    exact Ideal.pow_le_pow_right hle hcoeff
  · intro seq hseq
    have hcauchy_coeff : ∀ (i : ℕ) {a b : ℕ}, a ≤ b →
        PowerSeries.coeff i (seq (a + i + 1)) ≡ PowerSeries.coeff i (seq (b + i + 1))
          [SMOD (maximalIdeal A ^ a • (⊤ : Submodule A A))] := by
      intro i a b hab
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub]
      have h1 := hseq (show a + i + 1 ≤ b + i + 1 by omega)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
      have h2 := (powerSeries_mem_maximalIdeal_pow_iff (a + i + 1) _).mp h1 i (by omega)
      have hle : a ≤ a + i + 1 - i := by omega
      exact Ideal.pow_le_pow_right hle h2
    let limCoeff : ℕ → A := fun i ↦
      (IsPrecomplete.prec' (I := maximalIdeal A) (M := A)
        (fun a ↦ PowerSeries.coeff i (seq (a + i + 1))) (hcauchy_coeff i)).choose
    have hlimCoeff : ∀ i a, PowerSeries.coeff i (seq (a + i + 1)) - limCoeff i ∈ maximalIdeal A ^ a :=
      fun i a ↦ by
        have h := (IsPrecomplete.prec' (I := maximalIdeal A) (M := A)
          (fun a ↦ PowerSeries.coeff i (seq (a + i + 1))) (hcauchy_coeff i)).choose_spec a
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
        exact h
    let L : PowerSeries A := PowerSeries.mk limCoeff
    refine ⟨L, fun k ↦ ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, powerSeries_mem_maximalIdeal_pow_iff]
    intro i hi
    rw [map_sub]
    have h1 : PowerSeries.coeff i (seq k) - PowerSeries.coeff i (seq (k + i + 1)) ∈
        maximalIdeal A ^ (k - i) := by
      rw [← map_sub]
      have hk := hseq (show k ≤ k + i + 1 by omega)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hk
      exact (powerSeries_mem_maximalIdeal_pow_iff k _).mp hk i hi
    have h2 : PowerSeries.coeff i (seq (k + i + 1)) - PowerSeries.coeff i L ∈
        maximalIdeal A ^ (k - i) := by
      simp only [L, PowerSeries.coeff_mk]
      exact Ideal.pow_le_pow_right (Nat.sub_le k i) (hlimCoeff i k)
    have hsplit : PowerSeries.coeff i (seq k) - PowerSeries.coeff i L =
        (PowerSeries.coeff i (seq k) - PowerSeries.coeff i (seq (k + i + 1))) +
        (PowerSeries.coeff i (seq (k + i + 1)) - PowerSeries.coeff i L) := by ring
    rw [hsplit]
    exact Ideal.add_mem _ h1 h2

private theorem mvPowerSeries_isAdicComplete_maximalIdeal {V : Type*} [CommRing V] [IsLocalRing V]
    [IsAdicComplete (maximalIdeal V) V] (m : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin m) V)) (MvPowerSeries (Fin m) V) := by
  induction m with
  | zero =>
    let e := (MvPowerSeries.isEmptyEquiv (Fin 0) V).toRingEquiv
    apply (IsAdicComplete.congr_ringEquiv (maximalIdeal _) e).mp
    rw [map_ringEquiv_maximalIdeal]
    infer_instance
  | succ m ih =>
    let e := (MvPowerSeries.finSuccEquiv V m).toRingEquiv
    let _ := ih
    apply (IsAdicComplete.congr_ringEquiv (maximalIdeal _) e).mp
    rw [map_ringEquiv_maximalIdeal]
    exact powerSeries_isAdicComplete_maximalIdeal

private lemma wittVector_maximalIdeal_eq_span_p {p : ℕ} [Fact p.Prime] {k : Type*}
    [Field k] [CharP k p] [PerfectRing k p] :
    maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} := by
  have hmax : (Ideal.span {(p : WittVector p k)}).IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact (WittVector.quotientPEquiv (p := p) (k := k)).toMulEquiv.isField (Field.toIsField k)
  exact (IsLocalRing.eq_maximalIdeal hmax).symm


private theorem baseEquiv (R : Type*) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (p : ℕ) (hp : (p : R) ∈ maximalIdeal R) :
    Nonempty ((PowerSeries R ⧸ Ideal.span {(p : PowerSeries R) - PowerSeries.X}) ≃+* R) := by
  let f := Polynomial.X - Polynomial.C (p : R)
  have H : f.IsDistinguishedAt (maximalIdeal R) := by
    refine ⟨⟨?_⟩,Polynomial.monic_X_sub_C _⟩
    intro n hn
    have h : n = 0 := by simpa only [f,Polynomial.natDegree_X_sub_C,Nat.lt_one_iff] using hn
    subst n
    simpa [f] using (maximalIdeal R).neg_mem hp
  have he : Ideal.span {(f : PowerSeries R)} =
      Ideal.span {(p : PowerSeries R) - PowerSeries.X} := by
    rw [← Ideal.span_singleton_neg ((p : PowerSeries R) - PowerSeries.X),neg_sub]
    unfold f
    rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, map_natCast]
  exact ⟨((Ideal.quotEquivOfEq he.symm).trans H.algEquivQuotient.toRingEquiv.symm).trans
    (Polynomial.quotientSpanXSubCAlgEquiv (p : R)).toRingEquiv⟩

set_option maxHeartbeats 1500000 in
theorem exists_tower : ∀ (p m : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p],
    let R := MvPowerSeries (Fin m) (WittVector p k)
    ∃ (A : Type) (_ : CommRing A) (_ : Nontrivial A) (_ : Algebra R A)
      (_ : Fact ¬ IsUnit (p : A)) (_ : IsAdicComplete (Ideal.span {(p : A)}) A),
    IsSMulRegular A (p : A) ∧
    (∃ t : A, t^p ∣ (p : A) ∧ IsAdicComplete (Ideal.span {t}) A) ∧
    (Function.Surjective fun x : ModP A p ↦ x ^ p) ∧
    (RingHom.ker (WittVector.fontaineTheta A p)).IsPrincipal ∧
    ∀ N : ℕ, Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A)) := by
  intro p m _ k _ _ _ R
  let W := WittVector p k
  have hW : IsAdicComplete (maximalIdeal W) W := by
    rw [wittVector_maximalIdeal_eq_span_p]
    exact WittVector.isAdicCompleteIdealSpanP
  have hR : IsAdicComplete (maximalIdeal R) R := mvPowerSeries_isAdicComplete_maximalIdeal m
  have hpR : (p : R) ∈ maximalIdeal R := by
    rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,map_natCast]
    exact (WittVector.irreducible p).not_isUnit
  have : CharZero R := wittPSchar p m k
  let Q := MvPowerSeries (Fin (m+1)) W
  let g : Q := MvPowerSeries.X 0
  let e := (MvPowerSeries.finSuccEquiv W m).toRingEquiv
  obtain ⟨e'⟩ := baseEquiv R p hpR
  have he : (Ideal.span {(p : Q) - g}).map e.toRingHom =
      Ideal.span {(p : PowerSeries R) - PowerSeries.X} := by
    rw [Ideal.map_span, Set.image_singleton, map_sub,map_natCast]
    change Ideal.span {(p : PowerSeries R) - MvPowerSeries.finSuccEquiv W m (MvPowerSeries.X 0)} = _
    rw [MvPowerSeries.finSuccEquiv_X_zero]
  let e₀ := Ideal.quotientEquiv _ _ e he.symm
  obtain ⟨A,_,_,_,hA,_,hApr,_,hf⟩ := DirectSummand.fromSeries p g
    (MvPowerSeries.constantCoeff_X _) (e₀.trans e')
  exact ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,hApr,
    hA.exists_adic_element,hA.frobenius_surjective,hA.theta_kernel_principal Fact.out inferInstance,hf⟩
end WTower
end

theorem OMA.solution : OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H3_R1_H2_R1.H1 := WTower.exists_tower
