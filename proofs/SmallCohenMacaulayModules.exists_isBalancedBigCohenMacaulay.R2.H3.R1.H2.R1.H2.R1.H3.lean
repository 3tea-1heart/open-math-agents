import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R2_H3_R1_H2_R1_H2_R1
import Mathlib
/-!
部分引理移植自 Google DeepMind Formal Papers 的 PaperLib 和 Tau Ceti，已按当前 Mathlib 版本改写。
Copyright (c) 2026 The PaperLib contributors and the Tau Ceti contributors.
Apache License 2.0. Sources
https://github.com/google-deepmind/formal-papers/tree/e40841e338ca701766205118b02a9f4339ceef94/PaperLib
https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti
-/

theorem bcm_mem_jacobson {A : Type*} [CommRing A] {x : A} :
    x ∈ Ring.jacobson A ↔ ∀ y : A, IsUnit (x * y + 1) := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot]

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
-- WittVector.Units
namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]


theorem sub_coeff_zero (x y : WittVector p R) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
  map_sub (constantCoeff (p := p) (R := R)) x y

@[simp]
theorem teichmuller_add_verschiebung_coeff_zero (a : R) (x : WittVector p R) :
    (teichmuller p a + verschiebung x).coeff 0 = a := by
  rw [add_coeff_zero, teichmuller_coeff_zero, verschiebung_coeff_zero, add_zero]

@[simp]
theorem teichmuller_add_verschiebung_coeff_succ (a : R) (x : WittVector p R) (n : ℕ) :
    (teichmuller p a + verschiebung x).coeff (n + 1) = x.coeff n := by
  rw [coeff_add_of_disjoint, teichmuller_coeff_pos p a _ n.succ_pos, verschiebung_coeff_succ,
    zero_add]
  rintro (_ | k)
  · exact .inr (verschiebung_coeff_zero x)
  · exact .inl (teichmuller_coeff_pos p a _ k.succ_pos)

theorem exists_eq_teichmuller_add_verschiebung (x : WittVector p R) :
    ∃ u : WittVector p R, x = teichmuller p (x.coeff 0) + verschiebung u := by
  refine ⟨(x - teichmuller p (x.coeff 0)).shift 1, ?_⟩
  rw [← Function.iterate_one verschiebung, ← eq_iterate_verschiebung, add_sub_cancel]
  intro i hi
  rw [Nat.lt_one_iff.mp hi, sub_coeff_zero, teichmuller_coeff_zero, sub_self]

theorem coeff_frobenius_zero (x : WittVector p R) :
    (frobenius x).coeff 0 = x.coeff 0 ^ p + p * x.coeff 1 := by
  have h := ghostComponent_frobenius 0 x
  rw [ghostComponent_apply, ghostComponent_apply, wittPolynomial_zero, wittPolynomial_one] at h
  simp only [MvPolynomial.aeval_X, map_add, map_mul, map_pow, map_natCast] at h
  rw [h, add_comm]

theorem mul_coeff_one (x y : WittVector p R) :
    (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * x.coeff 1 * y.coeff 1 := by
  obtain ⟨a, ha⟩ := exists_eq_teichmuller_add_verschiebung x
  obtain ⟨b, hb⟩ := exists_eq_teichmuller_add_verschiebung y
  have h : x * y = teichmuller p (x.coeff 0 * y.coeff 0) +
      verschiebung (b * frobenius (teichmuller p (x.coeff 0)) +
        a * frobenius (teichmuller p (y.coeff 0)) + a * (b * (p : WittVector p R))) := by
    rw [map_add, map_add, verschiebung_mul_frobenius, verschiebung_mul_frobenius,
      ← frobenius_verschiebung, verschiebung_mul_frobenius, map_mul]
    linear_combination y * ha + (teichmuller p (x.coeff 0) + verschiebung a) * hb
  have hx : x.coeff 1 = a.coeff 0 := by rw [ha, teichmuller_add_verschiebung_coeff_succ]
  have hy : y.coeff 1 = b.coeff 0 := by rw [hb, teichmuller_add_verschiebung_coeff_succ]
  rw [h, teichmuller_add_verschiebung_coeff_succ, hx, hy, ← constantCoeff_apply]
  simp only [map_add, map_mul, map_natCast, constantCoeff_apply, coeff_frobenius_zero,
    teichmuller_coeff_zero, teichmuller_coeff_pos p _ 1 one_pos, mul_zero, add_zero]
  ring

section CharP

variable [CharP R p]

@[simp]
theorem teichmuller_add_p_mul_coeff_zero (a : R) (u : WittVector p R) :
    (teichmuller p a + p * u).coeff 0 = a := by
  rw [mul_comm, ← verschiebung_frobenius, teichmuller_add_verschiebung_coeff_zero]

@[simp]
theorem teichmuller_add_p_mul_coeff_succ (a : R) (u : WittVector p R) (n : ℕ) :
    (teichmuller p a + p * u).coeff (n + 1) = u.coeff n ^ p := by
  rw [mul_comm, ← verschiebung_frobenius, teichmuller_add_verschiebung_coeff_succ,
    coeff_frobenius_charP]

theorem mul_coeff_one_charP (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  simp [mul_coeff_one]

theorem isUnit_iff_isUnit_coeff_zero {x : WittVector p R} : IsUnit x ↔ IsUnit (x.coeff 0) :=
  ⟨fun h ↦ by simpa using h.map (constantCoeff (p := p) (R := R)),
    fun ⟨_, ha⟩ ↦ (mkUnit ha.symm).isUnit⟩

end CharP

end WittVector
end

section
-- distinguished
namespace WittVector
variable {p : ℕ} {S : Type*} [CommRing S]
def IsDistinguished (ξ : WittVector p S) : Prop := IsUnit (ξ.coeff 1)

theorem isDistinguished_iff {ξ : WittVector p S} : ξ.IsDistinguished ↔ IsUnit (ξ.coeff 1) := .rfl
variable [Fact p.Prime]
theorem IsDistinguished.map {S' : Type*} [CommRing S'] {ξ : WittVector p S} (h : ξ.IsDistinguished)
    (f : S →+* S') : (WittVector.map f ξ).IsDistinguished := by
  rw [isDistinguished_iff, map_coeff]
  exact (isDistinguished_iff.mp h).map f
end WittVector
end

section
-- Perfection
namespace Perfection

variable {M : Type*} [CommMonoid M] {p : ℕ}

theorem coeffMonoidHom_surjective (h : Function.Surjective fun x : M ↦ x ^ p) (n : ℕ) :
    Function.Surjective (coeffMonoidHom M p n) := by
  intro x

  choose r hr using h
  let f : Perfection M p := ⟨fun k ↦ r^[k] x, fun k ↦ by
    simp only [Function.iterate_succ_apply', hr]⟩
  refine ⟨f ^ p ^ n, ?_⟩
  have hf := coeffMonoidHom_pow_p_pow f 0 n
  rw [zero_add] at hf
  exact hf.trans (coeffMonoidHom_mk _ _ 0)

theorem coeff_lift_apply [Fact p.Prime] {k R : Type*} [CommSemiring k] [CharP k p]
    [PerfectRing k p] [CommSemiring R] [CharP R p] (φ : k →+* R) (n : ℕ) (x : k) :
    coeff R p n (lift p k R φ x) = φ ((iterateFrobeniusEquiv k p n).symm x) := by
  rw [iterateFrobeniusEquiv_symm, RingAut.coe_pow]
  rfl

section Reduced

variable {R : Type*} [CommSemiring R] [Fact p.Prime] [CharP R p] [IsReduced R]

@[simp]
theorem coeff_eq_zero_iff (n : ℕ) {f : Perfection R p} : coeff R p n f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ map_zero _⟩
  have hlater (m : ℕ) : coeff R p (n + m) f = 0 := by
    induction m with
    | zero => exact h
    | succ m ih => exact IsNilpotent.eq_zero ⟨p, by rw [← add_assoc, coeff_pow_p', ih]⟩
  ext k
  rw [map_zero]
  exact not_not.mp fun hk ↦ coeff_ne_zero_of_le hk (Nat.le_add_left k n) (hlater k)

end Reduced

end Perfection

namespace PreTilt

variable {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]

theorem ext {f g : PreTilt O p} (h : ∀ n, coeff n f = coeff n g) : f = g :=
  Perfection.ext h

def equivPerfection : PreTilt O p ≃+* Perfection (ModP O p) p :=
  RingEquiv.refl (Perfection (ModP O p) p)

@[simp]
theorem coeff_equivPerfection (x : PreTilt O p) (n : ℕ) :
    Perfection.coeff (ModP O p) p n (equivPerfection x) = coeff n x := by
  rw [equivPerfection, coeff_def]
  rfl

@[simp]
theorem coeff_equivPerfection_symm (x : Perfection (ModP O p) p) (n : ℕ) :
    coeff n (equivPerfection.symm x) = Perfection.coeff (ModP O p) p n x := by
  rw [equivPerfection, coeff_def]
  rfl

@[simp]
theorem coeff_eq_zero_iff [IsReduced (ModP O p)] (n : ℕ) {f : PreTilt O p} :
    coeff n f = 0 ↔ f = 0 :=

  Perfection.coeff_eq_zero_iff (R := ModP O p) n

end PreTilt

namespace TauCeti

section CommMonoid

variable {R : Type*} [CommMonoid R] {p : ℕ} {r : ℕ → R}

theorem dvd_of_compatible_roots (hr : ∀ n, r (n + 1) ^ p = r n)
    {m n : ℕ} (hmn : m ≤ n) : r n ∣ r m := by
  by_cases hp : p = 0
  · have hone (n : ℕ) : r n = 1 := by
      simpa only [hp, pow_zero] using (hr n).symm
    simp only [hone, dvd_refl]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hpow : r (m + k) ^ p ^ k = r m := by
    simpa only [Perfection.coeffMonoidHom_mk] using
      Perfection.coeffMonoidHom_pow_p_pow' (⟨r, hr⟩ : Perfection R p) m k
  rw [← hpow]
  exact dvd_pow_self _ (pow_ne_zero k hp)

end CommMonoid

end TauCeti
end

section
-- Perfect.Basic
namespace TauCeti

variable {R : Type*} [CommSemiring R] {p : ℕ} [ExpChar R p] [PerfectRing R p]

@[simp]
theorem iterateFrobeniusEquiv_symm_add_pow (x : R) (m n : ℕ) :
    (iterateFrobeniusEquiv R p (m + n)).symm x ^ p ^ n = (iterateFrobeniusEquiv R p m).symm x := by
  rw [add_comm, iterateFrobeniusEquiv_symm_add_apply, ← iterateFrobeniusEquiv_def,
    RingEquiv.apply_symm_apply]

@[simp]
theorem iterateFrobeniusEquiv_symm_succ_pow (x : R) (n : ℕ) :
    (iterateFrobeniusEquiv R p (n + 1)).symm x ^ p = (iterateFrobeniusEquiv R p n).symm x := by
  rw [← iterateFrobeniusEquiv_symm_add_pow x n 1, pow_one]

theorem iterateFrobeniusEquiv_symm_dvd_of_le (x : R) {m n : ℕ} (h : m ≤ n) :
    (iterateFrobeniusEquiv R p n).symm x ∣ (iterateFrobeniusEquiv R p m).symm x :=
  dvd_of_compatible_roots (r := fun n ↦ (iterateFrobeniusEquiv R p n).symm x)
    (iterateFrobeniusEquiv_symm_succ_pow x) h

variable (R p) in

theorem isReduced_of_perfectRing [hp : Fact p.Prime] : IsReduced R :=

  ⟨fun x ⟨n, hn⟩ ↦ (iterateFrobeniusEquiv R p n).injective <| by
    rw [map_zero, iterateFrobeniusEquiv_def,
      pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le hn]⟩

omit [ExpChar R p] in

theorem mul_eq_zero_of_mul_pow_eq_zero_of_perfectRing {a b : R} (h : a * b ^ p = 0) :
    a * b = 0 := by

  have hinj := (PerfectRing.bijective_frobenius (R := R) (p := p)).1
  cases p with
  | zero => exact hinj (by simp : (a * b) ^ 0 = (0 : R) ^ 0)
  | succ q =>
    refine hinj (show (a * b) ^ (q + 1) = (0 : R) ^ (q + 1) by
      rw [mul_pow, zero_pow q.succ_ne_zero,
        show a ^ (q + 1) * b ^ (q + 1) = a ^ q * (a * b ^ (q + 1)) by ring, h, mul_zero])

theorem mul_iterateFrobeniusEquiv_symm_succ_eq_zero {x c : R} {n : ℕ}
    (h : c * (iterateFrobeniusEquiv R p n).symm x = 0) :
    c * (iterateFrobeniusEquiv R p (n + 1)).symm x = 0 := by

  rw [← iterateFrobeniusEquiv_symm_succ_pow x n] at h
  exact mul_eq_zero_of_mul_pow_eq_zero_of_perfectRing h

theorem mul_iterateFrobeniusEquiv_symm_succ_pow_eq_zero {x c : R} {n k : ℕ} (hk : k ≠ 0)
    (h : c * (iterateFrobeniusEquiv R p n).symm x = 0) :
    c * (iterateFrobeniusEquiv R p (n + 1)).symm x ^ k = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pow_succ', ← mul_assoc, mul_iterateFrobeniusEquiv_symm_succ_eq_zero h, zero_mul]

theorem frobeniusEquiv_symm_smul {A : Type*} [CommSemiring A] [ExpChar A p] [PerfectRing A p]
    [Algebra A R] (a : A) (x : R) :
    (frobeniusEquiv R p).symm (a • x) =
      (frobeniusEquiv A p).symm a • (frobeniusEquiv R p).symm x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, RingHom.map_frobeniusEquiv_symm]

variable (p) [Fact p.Prime]

theorem isRadical_iff_frobeniusEquiv_symm_mem {I : Ideal R} :
    I.IsRadical ↔ ∀ x ∈ I, (frobeniusEquiv R p).symm x ∈ I := by
  rw [Ideal.isRadical_iff_pow_one_lt p (Fact.out : p.Prime).one_lt]
  refine ⟨fun h x hx ↦ h _ ?_, fun h x hx ↦ ?_⟩
  · rwa [← frobenius_def, frobenius_apply_frobeniusEquiv_symm]
  · simpa using h _ hx

end TauCeti

namespace Ideal.IsRadical

open TauCeti

variable {R S F : Type*} [CommSemiring R] [CommSemiring S] {I J : Ideal R}

theorem sup (p : ℕ) [Fact p.Prime] [ExpChar R p] [PerfectRing R p] (hI : I.IsRadical)
    (hJ : J.IsRadical) : (I ⊔ J).IsRadical := by
  refine (isRadical_iff_frobeniusEquiv_symm_mem p).mpr fun x hx ↦ ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact add_mem (mem_sup_left ((isRadical_iff_frobeniusEquiv_symm_mem p).mp hI a ha))
    (mem_sup_right ((isRadical_iff_frobeniusEquiv_symm_mem p).mp hJ b hb))

variable [FunLike F R S] [RingHomClass F R S]

theorem map (p : ℕ) [Fact p.Prime] [ExpChar R p] [PerfectRing R p] [ExpChar S p]
    [PerfectRing S p] (hI : I.IsRadical) (φ : F) : (I.map φ).IsRadical := by
  refine (isRadical_iff_frobeniusEquiv_symm_mem p).mpr fun y hy ↦ ?_

  refine (map_le_iff_le_comap.mpr fun x hx ↦ ?_ : I.map φ ≤ (I.map φ).comap
    (frobeniusEquiv S p).symm) hy
  rw [mem_comap, mem_comap, ← RingHom.coe_coe φ, ← RingHom.map_frobeniusEquiv_symm]
  exact mem_map_of_mem _ ((isRadical_iff_frobeniusEquiv_symm_mem p).mp hI x hx)

theorem map_inf (p : ℕ) [Fact p.Prime] [ExpChar R p] [PerfectRing R p] [ExpChar S p]
    [PerfectRing S p] (hI : I.IsRadical) (hJ : J.IsRadical) (φ : F) :
    (I ⊓ J).map φ = I.map φ ⊓ J.map φ := by
  refine le_antisymm (map_inf_le φ) ?_
  calc I.map φ ⊓ J.map φ ≤ ((I * J).map φ).radical := by
        rw [Ideal.map_mul, radical_mul]
        exact inf_le_inf le_radical le_radical
    _ ≤ ((I ⊓ J).map φ).radical := radical_mono (map_mono mul_le_inf)
    _ = (I ⊓ J).map φ := ((hI.inf hJ).map p φ).radical

end Ideal.IsRadical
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
-- Teichmuller
namespace Perfection

variable {p : ℕ} {R : Type*} [CommRing R] [Fact p.Prime] {I : Ideal R}
  [CharP (R ⧸ I) p] [IsAdicComplete I R]

@[simp]
theorem quotientMulEquiv_symm_powMulEquiv (z : Perfection R p) :
    quotientMulEquiv p I ((powMulEquiv (Perfection R p) p).symm z) =
      (powMulEquiv (Perfection (R ⧸ I) p) p).symm (quotientMulEquiv p I z) := by
  apply Perfection.ext
  intro n
  simp only [← coeffMonoidHom_eq_coeff, coeffMonoidHom_symm_powMulEquiv,
    coeff_quotientMulEquiv]
  exact (coeff_quotientMulEquiv z (n + 1)).symm

theorem semiconj_symm_quotientMulEquiv_pthRootMonoidHom :
    Function.Semiconj (quotientMulEquiv p I).symm
      (pthRootMonoidHom (R ⧸ I) p) (pthRootMonoidHom R p) := by
  intro y
  apply (quotientMulEquiv p I).injective
  simp only [coe_pthRootMonoidHom_eq_powMulEquiv_symm,
    quotientMulEquiv_symm_powMulEquiv, MulEquiv.apply_symm_apply]

@[simp]
theorem coeffMonoidHom_symm_quotientMulEquiv (x : Perfection (R ⧸ I) p) (n : ℕ) :
    coeffMonoidHom R p n ((quotientMulEquiv p I).symm x) =
      teichmuller₀ p I ((pthRootMonoidHom (R ⧸ I) p)^[n] x) := by
  have hc := coeffMonoidHom_iterate_symm_powMulEquiv
    ((quotientMulEquiv p I).symm x) 0 n
  rw [Nat.zero_add, ← coe_pthRootMonoidHom_eq_powMulEquiv_symm,
    ← semiconj_symm_quotientMulEquiv_pthRootMonoidHom.iterate_right n x,
    coeff_zero_symm_quotientMulEquiv] at hc
  exact hc.symm

end Perfection
end

section
-- precomp
open AdicCompletion
variable {R : Type*} [CommRing R] (I : Ideal R) {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

theorem IsPrecomplete.of_surjective [IsPrecomplete I M] (f : M →ₗ[R] N)
    (hf : Function.Surjective f) : IsPrecomplete I N := by
  refine AdicCompletion.of_surjective_iff.mp fun y ↦ ?_
  obtain ⟨z, rfl⟩ := map_surjective I hf y
  obtain ⟨x, rfl⟩ := AdicCompletion.of_surjective I M z
  exact ⟨f x, (map_of I f x).symm⟩
end

section
-- quotient
open AdicCompletion Ideal

variable {R : Type*} [CommRing R] {I : Ideal R} {ξ : R}

theorem IsHausdorff.quotient_span_singleton [IsAdicComplete I R]
    (h : ∀ (n : ℕ) (x : R), ξ * x ∈ I ^ n → x ∈ I ^ n) :
    IsHausdorff (I.map (Ideal.Quotient.mk (span {ξ}))) (R ⧸ span {ξ}) := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x

  have hy (n : ℕ) : ∃ a : R, y - ξ * a ∈ I ^ n := by
    have := hx n
    rw [SModEq.zero, smul_eq_mul, mul_top, ← Ideal.map_pow, mem_quotient_iff_mem_sup,
      Submodule.mem_sup] at this
    obtain ⟨i, hi, _, hz, rfl⟩ := this
    obtain ⟨a, rfl⟩ := mem_span_singleton'.mp hz
    exact ⟨a, by rwa [mul_comm, add_sub_cancel_right]⟩
  choose a ha using hy

  have hcauchy : IsAdicCauchy I R a := by
    refine (isAdicCauchy_iff _ _ a).mpr fun n ↦ ?_
    rw [SModEq.sub_mem, smul_eq_mul, mul_top]
    refine h n _ ?_
    convert sub_mem (pow_le_pow_right n.le_succ (ha (n + 1))) (ha n) using 1
    ring
  obtain ⟨L, hL⟩ := IsPrecomplete.prec inferInstance hcauchy

  have hyL : y = ξ * L := by
    refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_
    have hn := hL n
    rw [SModEq.sub_mem, smul_eq_mul, mul_top] at hn ⊢
    convert add_mem (ha n) (mul_mem_left _ ξ hn) using 1
    ring
  rw [hyL, Ideal.Quotient.eq_zero_iff_mem]
  exact mem_span_singleton.mpr (dvd_mul_right ξ L)

theorem IsAdicComplete.quotient_span_singleton [IsAdicComplete I R]
    (h : ∀ (n : ℕ) (x : R), ξ * x ∈ I ^ n → x ∈ I ^ n) :
    IsAdicComplete (I.map (Ideal.Quotient.mk (span {ξ}))) (R ⧸ span {ξ}) where
  toIsHausdorff := .quotient_span_singleton h
  toIsPrecomplete := by
    have := IsPrecomplete.of_surjective I (Ideal.Quotient.mkₐ R (span {ξ})).toLinearMap (Ideal.Quotient.mk_surjective (I := span {ξ}))
    rwa [← IsPrecomplete.map_algebraMap_iff (S := R ⧸ span {ξ}),
      Ideal.Quotient.algebraMap_eq] at this
end

section
-- WittVector.TeichmullerCoeff
namespace WittVector

open scoped nonZeroDivisors

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]


variable (p) in
omit [CharP R p] [PerfectRing R p] in

theorem teichmuller_ne_zero {a : R} (ha : a ≠ 0) : teichmuller p a ≠ 0 := fun h ↦
  ha (by simpa using congrArg (coeff · 0) h)

noncomputable def teichmullerCoeff (x : WittVector p R) (n : ℕ) : R :=
  (iterateFrobeniusEquiv R p n).symm (x.coeff n)

@[simp]
theorem teichmullerCoeff_pow (x : WittVector p R) (n : ℕ) : x.teichmullerCoeff n ^ p ^ n = x.coeff n :=
  (iterateFrobeniusEquiv R p n).apply_symm_apply _

theorem teichmullerCoeff_eq_iff {x : WittVector p R} {n : ℕ} {a : R} :
    x.teichmullerCoeff n = a ↔ x.coeff n = a ^ p ^ n := by
  rw [teichmullerCoeff, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_def]

@[simp]
theorem teichmullerCoeff_zero (x : WittVector p R) : x.teichmullerCoeff 0 = x.coeff 0 := by
  simp [teichmullerCoeff_eq_iff]

@[simp]
theorem zero_teichmullerCoeff (n : ℕ) : (0 : WittVector p R).teichmullerCoeff n = 0 := by
  simp [teichmullerCoeff]

@[simp]
theorem teichmullerCoeff_sum_teichmuller_mul_pow (a : ℕ → R) (s : Finset ℕ) (i : ℕ) :
    (∑ j ∈ s, teichmuller p (a j) * (p : WittVector p R) ^ j).teichmullerCoeff i =
      if i ∈ s then a i else 0 := by
  have hcoeff (j k : ℕ) : (teichmuller p (a j) * (p : WittVector p R) ^ j).coeff k =
      if k = j then a j ^ p ^ j else 0 := by
    split_ifs with h
    · rw [h, teichmuller_mul_pow_coeff]
    · exact teichmuller_mul_pow_coeff_of_ne _ h
  rw [teichmullerCoeff_eq_iff, sum_coeff_eq_coeff_sum]
  · simp only [hcoeff, Finset.sum_ite_eq]
    split_ifs <;> simp [hp.out.ne_zero]
  · refine fun k ↦ ⟨fun ⟨j, _, hj⟩ ⟨l, _, hl⟩ ↦ Subtype.ext ?_⟩
    simp only [hcoeff, ne_eq, ite_eq_right_iff, not_forall] at hj hl
    exact hj.1.symm.trans hl.1

@[simp]
theorem teichmullerCoeff_natCast_pow (m n : ℕ) :
    ((p : WittVector p R) ^ m).teichmullerCoeff n = if n = m then 1 else 0 := by
  simpa using teichmullerCoeff_sum_teichmuller_mul_pow (p := p) (fun _ ↦ (1 : R)) {m} n

@[simp]
theorem teichmullerCoeff_teichmuller (a : R) (n : ℕ) :
    (teichmuller p a).teichmullerCoeff n = if n = 0 then a else 0 := by
  simpa using teichmullerCoeff_sum_teichmuller_mul_pow (p := p) (fun _ ↦ a) {0} n

theorem pow_dvd_sub_sum_teichmullerCoeff (x : WittVector p R) (n : ℕ) :
    (p : WittVector p R) ^ (n + 1) ∣ x - ∑ i ≤ n, teichmuller p (x.teichmullerCoeff i) * (p : WittVector p R) ^ i := by
  simpa [teichmullerCoeff, iterateFrobeniusEquiv_symm] using
    dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n

theorem exists_eq_sum_teichmullerCoeff_add_pow_mul (x : WittVector p R) (m : ℕ) :
    ∃ b : WittVector p R, x = ∑ i ∈ Finset.range m, teichmuller p (x.teichmullerCoeff i) * (p : WittVector p R) ^ i +
      (p : WittVector p R) ^ m * b := by
  cases m with
  | zero => exact ⟨x, by simp⟩
  | succ n =>
    obtain ⟨b, hb⟩ := pow_dvd_sub_sum_teichmullerCoeff x n
    exact ⟨b, by rw [Nat.range_succ_eq_Iic, ← hb, add_sub_cancel]⟩

theorem pow_dvd_sub_iff_forall_teichmullerCoeff_eq {x y : WittVector p R} {n : ℕ} :
    (p : WittVector p R) ^ (n + 1) ∣ x - y ↔ ∀ i ≤ n, x.teichmullerCoeff i = y.teichmullerCoeff i := by
  rw [← Ideal.mem_span_singleton, mem_span_p_pow_iff_le_coeff_eq_zero,
    ← le_coeff_eq_iff_le_sub_coeff_eq_zero]
  simp only [Nat.lt_succ_iff, teichmullerCoeff, EquivLike.apply_eq_iff_eq]

@[simp]
theorem teichmullerCoeff_teichmuller_mul (c : R) (x : WittVector p R) (n : ℕ) :
    (teichmuller p c * x).teichmullerCoeff n = c * x.teichmullerCoeff n := by
  have h : (p : WittVector p R) ^ (n + 1) ∣ teichmuller p c * x -
      ∑ i ≤ n, teichmuller p (c * x.teichmullerCoeff i) * (p : WittVector p R) ^ i := by
    convert (pow_dvd_sub_sum_teichmullerCoeff x n).mul_left (teichmuller p c) using 1
    simp only [mul_sub, Finset.mul_sum, map_mul, mul_assoc]
  rw [pow_dvd_sub_iff_forall_teichmullerCoeff_eq.mp h n le_rfl,
    teichmullerCoeff_sum_teichmuller_mul_pow]
  simp

theorem teichmullerCoeff_injective : Function.Injective (teichmullerCoeff : WittVector p R → ℕ → R) :=
  fun x y h ↦ ext fun n ↦ by rw [← teichmullerCoeff_pow, ← teichmullerCoeff_pow, congrFun h n]

@[simp]
theorem teichmullerCoeff_mul_natCast_pow_add (x : WittVector p R) (m n : ℕ) :
    (x * (p : WittVector p R) ^ m).teichmullerCoeff (n + m) = x.teichmullerCoeff n := by
  rw [teichmullerCoeff_eq_iff, mul_pow_charP_coeff_succ, ← teichmullerCoeff_pow, ← pow_mul,
    ← pow_add]

theorem teichmullerCoeff_mul_natCast_pow_of_lt (x : WittVector p R) {m n : ℕ} (h : n < m) :
    (x * (p : WittVector p R) ^ m).teichmullerCoeff n = 0 := by
  rw [teichmullerCoeff_eq_iff, mul_pow_charP_coeff_zero _ h,
    zero_pow (pow_ne_zero n hp.out.ne_zero)]

theorem teichmuller_dvd_iff {c : R} {x : WittVector p R} :
    teichmuller p c ∣ x ↔ ∀ n, c ∣ x.teichmullerCoeff n := by
  refine ⟨fun ⟨y, hy⟩ n ↦ ⟨y.teichmullerCoeff n, by rw [hy, teichmullerCoeff_teichmuller_mul]⟩,
    fun h ↦ ?_⟩
  choose y hy using h
  have hmk (n : ℕ) : (mk p fun n ↦ y n ^ p ^ n).teichmullerCoeff n = y n :=
    teichmullerCoeff_eq_iff.mpr (congrFun (coeff_mk p _) n)
  exact ⟨_, teichmullerCoeff_injective <| funext fun n ↦ by
    rw [teichmullerCoeff_teichmuller_mul, hmk, hy]⟩

@[simp]
theorem teichmuller_dvd_mul_natCast_pow_iff {c : R} {x : WittVector p R} {m : ℕ} :
    teichmuller p c ∣ x * (p : WittVector p R) ^ m ↔ teichmuller p c ∣ x :=
  ⟨fun h ↦ teichmuller_dvd_iff.mpr fun n ↦ by
    simpa using teichmuller_dvd_iff.mp h (n + m), (Dvd.dvd.mul_right · _)⟩

@[simp]
theorem teichmuller_mem_nonZeroDivisors_iff {c : R} :
    teichmuller p c ∈ (WittVector p R)⁰ ↔ c ∈ R⁰ := by
  simp only [mem_nonZeroDivisors_iff_left]
  refine ⟨fun h a ha ↦ ?_, fun h x hx ↦ teichmullerCoeff_injective <| funext fun n ↦ ?_⟩
  · simpa using congrArg (coeff · 0) (h (teichmuller p a) (by rw [← map_mul, ha, teichmuller_zero]))
  · rw [zero_teichmullerCoeff]
    exact h _ (by rw [← teichmullerCoeff_teichmuller_mul, hx, zero_teichmullerCoeff])

theorem ringHom_ext_teichmuller {S : Type*} [CommRing S] [IsHausdorff (Ideal.span {(p : S)}) S]
    {f g : WittVector p R →+* S} (h : ∀ a, f (teichmuller p a) = g (teichmuller p a)) : f = g := by
  ext x
  refine IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : S)}).mpr fun n ↦ ?_

  obtain ⟨b, hb⟩ := exists_eq_sum_teichmullerCoeff_add_pow_mul x n
  rw [hb]
  simp only [map_add, map_sum, map_mul, map_pow, map_natCast, h, SModEq.sub_mem,
    add_sub_add_left_eq_sub, ← mul_sub, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end WittVector
end

section
-- complete
namespace WittVector

open Ideal

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]


@[simp]
theorem forall_coeff_sub_mem_iff (x y : WittVector p R) (J : Ideal R) (n : ℕ) :
    (∀ i < n, (x - y).coeff i ∈ J) ↔ ∀ i < n, x.coeff i - y.coeff i ∈ J := by
  have := le_coeff_eq_iff_le_sub_coeff_eq_zero (x := map (Ideal.Quotient.mk J) x)
    (y := map (Ideal.Quotient.mk J) y) (n := n)
  simp only [← map_sub, map_coeff, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq] at this
  exact this.symm

section CharP

variable [CharP R p]

theorem pow_dvd_coeff_of_mem_span_p_teichmuller_pow {ϖ : R} {x : WittVector p R} {m n : ℕ}
    (hx : x ∈ span {(p : WittVector p R), teichmuller p ϖ} ^ (m + n)) {i : ℕ} (hi : i < m) :
    ϖ ^ n ∣ x.coeff i := by
  have hle : span {(p : WittVector p R), teichmuller p ϖ} ^ (m + n) ≤
      span {(p : WittVector p R) ^ m, teichmuller p ϖ ^ n} := by
    rw [span_insert, span_insert, ← span_singleton_pow, ← span_singleton_pow]
    exact sup_pow_add_le_pow_sup_pow
  obtain ⟨u, v, rfl⟩ := mem_span_pair.1 (hle hx)

  have hv : (v * teichmuller p ϖ ^ n).coeff i ∈ span {ϖ ^ n} := by
    rw [← map_pow, ← Ideal.Quotient.eq_zero_iff_mem, ← map_coeff]
    simp [map_teichmuller, -map_pow, Ideal.Quotient.mk_singleton_self]
  generalize v * teichmuller p ϖ ^ n = w at hv ⊢

  have hu := (forall_coeff_sub_mem_iff (u * (p : WittVector p R) ^ m + w) w (span {ϖ ^ n}) m).1
    (fun j hj ↦ by
      rw [add_sub_cancel_right, mul_pow_charP_coeff_zero _ hj]
      exact zero_mem _) i hi
  rw [← mem_span_singleton]
  simpa using add_mem hu hv

instance isHausdorff_span_p_teichmuller (ϖ : R) [IsHausdorff (span {ϖ}) R] :
    IsHausdorff (span {(p : WittVector p R), teichmuller p ϖ}) (WittVector p R) where
  haus' x hx := by
    ext i
    rw [zero_coeff]
    refine IsHausdorff.haus ‹_› (x.coeff i) fun n ↦ ?_
    simp only [smul_eq_mul, mul_top, SModEq.zero, span_singleton_pow, mem_span_singleton] at hx ⊢
    exact pow_dvd_coeff_of_mem_span_p_teichmuller_pow (hx (i + 1 + n)) (Nat.lt_succ_self i)

theorem span_p_teichmuller_eq_top_iff {ϖ : R} :
    span {(p : WittVector p R), teichmuller p ϖ} = ⊤ ↔ IsUnit ϖ := by
  refine ⟨fun h ↦ ?_, fun h ↦
    eq_top_of_isUnit_mem _ (subset_span (by simp)) (h.map (teichmuller p))⟩
  simpa [map_span, Ideal.map_top, Set.image_pair, span_singleton_eq_top] using
    congrArg (Ideal.map (constantCoeff : WittVector p R →+* R)) h

section PerfectRing

variable [PerfectRing R p]

theorem mem_span_p_teichmuller_pow_of_pow_dvd_coeff {ϖ : R} {x : WittVector p R} {n : ℕ}
    (hx : ∀ i < n, ϖ ^ ((n - i) * p ^ i) ∣ x.coeff i) :
    x ∈ span {(p : WittVector p R), teichmuller p ϖ} ^ n := by
  set I := span {(p : WittVector p R), teichmuller p ϖ}
  have hpI : (p : WittVector p R) ∈ I := subset_span (by simp)
  have hϖI : teichmuller p ϖ ∈ I := subset_span (by simp)
  cases n with
  | zero => simp
  | succ n =>

    obtain ⟨c, hc⟩ := dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    rw [← sub_add_cancel x, hc]
    refine add_mem (mul_mem_right _ _ (pow_mem_pow hpI _)) (sum_mem fun i hi ↦ ?_)
    have hi : i < n + 1 := Nat.lt_succ_of_le (Finset.mem_Iic.1 hi)

    obtain ⟨r, hr⟩ := hx i hi

    have hroot : ((_root_.frobeniusEquiv R p).symm ^ i) (x.coeff i) =
        ϖ ^ (n + 1 - i) * ((_root_.frobeniusEquiv R p).symm ^ i) r := by
      rw [hr, ← iterateFrobeniusEquiv_symm, pow_mul, ← iterateFrobeniusEquiv_def, map_mul,
        RingEquiv.symm_apply_apply]
    rw [hroot, map_mul, map_pow]
    have hle : I ^ (n + 1 - i) * I ^ i ≤ I ^ (n + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hi.le]
    exact hle (mul_mem_mul (mul_mem_right _ _ (pow_mem_pow hϖI _)) (pow_mem_pow hpI _))

theorem mem_span_p_teichmuller_iff {ϖ : R} {x : WittVector p R} :
    x ∈ span {(p : WittVector p R), teichmuller p ϖ} ↔ ϖ ∣ x.coeff 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have := mem_map_of_mem (constantCoeff : WittVector p R →+* R) hx
    simpa [map_span, Set.image_pair, span_insert_zero, mem_span_singleton] using this
  · simpa using mem_span_p_teichmuller_pow_of_pow_dvd_coeff (n := 1) (by simpa using hx)

theorem ker_mk_comp_constantCoeff (ϖ : R) :
    RingHom.ker ((Ideal.Quotient.mk (span {ϖ})).comp (constantCoeff : WittVector p R →+* R)) =
      span {(p : WittVector p R), teichmuller p ϖ} := by
  ext x
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton,
    mem_span_p_teichmuller_iff]

instance isPrecomplete_span_p_teichmuller (ϖ : R) [IsPrecomplete (span {ϖ}) R] :
    IsPrecomplete (span {(p : WittVector p R), teichmuller p ϖ}) (WittVector p R) where
  prec' f hf := by

    simp only [smul_eq_mul, mul_top, SModEq.sub_mem] at hf ⊢

    have key {k l : ℕ} (hkl : k ≤ l) {i : ℕ} (hi : i < k) :
        ϖ ^ k ∣ (f (k + k)).coeff i - (f (l + l)).coeff i :=
      mem_span_singleton.1 <| (forall_coeff_sub_mem_iff _ _ (span {ϖ ^ k}) k).1
        (fun _ hj ↦ mem_span_singleton.2 <|
          pow_dvd_coeff_of_mem_span_p_teichmuller_pow (hf (by omega)) hj) i hi

    choose L hL using fun i ↦ IsPrecomplete.prec ‹IsPrecomplete (span {ϖ}) R›
      (f := fun k ↦ (f (k + i + 1 + (k + i + 1))).coeff i) fun {k l} hkl ↦ by
        simp only [smul_eq_mul, mul_top, SModEq.sub_mem, span_singleton_pow, mem_span_singleton]
        exact (pow_dvd_pow ϖ (by omega)).trans (key (by omega) (by omega))
    simp only [smul_eq_mul, mul_top, SModEq.sub_mem, span_singleton_pow,
      mem_span_singleton] at hL

    refine ⟨mk p L, fun n ↦ ?_⟩

    set M := n * p ^ n
    set N := M + n + (M + n)
    rw [← sub_add_sub_cancel _ (f N)]
    refine add_mem (hf (by omega)) (mem_span_p_teichmuller_pow_of_pow_dvd_coeff fun i hi ↦ ?_)
    have hM : (n - i) * p ^ i ≤ M :=
      Nat.mul_le_mul (Nat.sub_le n i) (Nat.pow_le_pow_right hp.out.pos hi.le)
    refine (pow_dvd_pow ϖ hM).trans (mem_span_singleton.1 <|
      (forall_coeff_sub_mem_iff (f N) (mk p L) (span {ϖ ^ M}) n).2 (fun j hj ↦ ?_) i hi)
    rw [mem_span_singleton, coeff_mk,
      ← sub_add_sub_cancel _ ((f (M + j + 1 + (M + j + 1))).coeff j)]
    refine dvd_add ?_ (hL j M)
    rw [dvd_sub_comm]
    exact (pow_dvd_pow ϖ (by omega)).trans (key (by omega) (by omega))

instance isAdicComplete_span_p_teichmuller (ϖ : R) [IsAdicComplete (span {ϖ}) R] :
    IsAdicComplete (span {(p : WittVector p R), teichmuller p ϖ}) (WittVector p R) where

end PerfectRing

end CharP

end WittVector
end

section
-- prim
namespace WittVector
open scoped nonZeroDivisors
variable {p : ℕ} [hp : Fact p.Prime] {S : Type*} [CommRing S]
section CharP

variable [CharP S p]

@[simp]
theorem isDistinguished_teichmuller_add_p_mul_iff (a : S) (u : WittVector p S) :
    (teichmuller p a + p * u).IsDistinguished ↔ IsUnit (u.coeff 0) := by
  rw [isDistinguished_iff, teichmuller_add_p_mul_coeff_succ, isUnit_pow_iff hp.out.ne_zero]
variable [PerfectRing S p]

theorem isDistinguished_iff_exists_unit {ξ : WittVector p S} :
    ξ.IsDistinguished ↔ ∃ u : (WittVector p S)ˣ, ξ = teichmuller p (ξ.coeff 0) + p * u := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u : WittVector p S, ξ = teichmuller p (ξ.coeff 0) + p * u := by
      simpa [teichmullerCoeff_zero] using exists_eq_sum_teichmullerCoeff_add_pow_mul ξ 1
    rw [hu, isDistinguished_teichmuller_add_p_mul_iff, ← isUnit_iff_isUnit_coeff_zero] at h
    exact ⟨h.unit, hu⟩
  · rw [hu, isDistinguished_teichmuller_add_p_mul_iff, ← isUnit_iff_isUnit_coeff_zero]
    exact u.isUnit
variable {ϖ : S}

theorem IsDistinguished.teichmuller_dvd_of_dvd_mul {ξ : WittVector p S} (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (Ideal.span {ϖ}).radical) {x : WittVector p S} (h : teichmuller p ϖ ∣ ξ * x) :
    teichmuller p ϖ ∣ x := by
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hξ
  obtain ⟨N, hN⟩ := hξ₀
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hN
  generalize ξ.coeff 0 = a at hu hd
  subst hu

  have h₁ : teichmuller p ϖ ∣ ((p : WittVector p S) * u) ^ N * x - (-teichmuller p a) ^ N * x := by
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow ((p : WittVector p S) * u) (-teichmuller p a) N
    rw [← sub_mul, hc, sub_neg_eq_add, add_comm, mul_right_comm]
    exact h.mul_right c
  have h₂ : teichmuller p ϖ ∣ (-teichmuller p a) ^ N * x := by
    rw [neg_pow, ← map_pow, hd, map_mul, mul_assoc, mul_assoc, mul_left_comm]
    exact dvd_mul_right _ _
  have h₃ : teichmuller p ϖ ∣ ((u ^ N : (WittVector p S)ˣ) : WittVector p S) * x * (p : WittVector p S) ^ N := by
    convert dvd_add h₁ h₂ using 1
    push_cast
    ring
  exact (Units.dvd_mul_left).mp (teichmuller_dvd_mul_natCast_pow_iff.mp h₃)

theorem IsDistinguished.teichmuller_pow_dvd_of_dvd_mul {ξ : WittVector p S} (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (Ideal.span {ϖ}).radical) {x : WittVector p S} {n : ℕ}
    (h : teichmuller p ϖ ^ n ∣ ξ * x) : teichmuller p ϖ ^ n ∣ x := by

  obtain ⟨N, hN⟩ := hξ₀
  rw [← map_pow] at h ⊢
  refine hξ.teichmuller_dvd_of_dvd_mul ⟨N * n, ?_⟩ h
  rw [pow_mul, ← Ideal.span_singleton_pow]
  exact Ideal.pow_mem_pow hN n
theorem IsDistinguished.mk_teichmuller_mem_nonZeroDivisors {ξ : WittVector p S} (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (Ideal.span {ϖ}).radical) (hϖ : ϖ ∈ S⁰) :
    Ideal.Quotient.mk (Ideal.span {ξ}) (teichmuller p ϖ) ∈ (WittVector p S ⧸ Ideal.span {ξ})⁰ := by
  have hϖ' : teichmuller p ϖ ∈ (WittVector p S)⁰ := teichmuller_mem_nonZeroDivisors_iff.mpr hϖ
  refine mem_nonZeroDivisors_iff_left.mpr fun y hy ↦ ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hy
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨z, hz⟩ := hy
  obtain ⟨w, rfl⟩ := hξ.teichmuller_dvd_of_dvd_mul hξ₀ ⟨y, hz.symm⟩
  rw [mul_left_comm, mul_cancel_left_mem_nonZeroDivisors hϖ'] at hz
  exact ⟨w, hz⟩

end CharP
end WittVector
end

section
-- WittVector.Primitive.Quotient
namespace WittVector

open Ideal
open scoped nonZeroDivisors

variable {p : ℕ} [hp : Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  {ϖ : S} {ξ : WittVector p S}


namespace IsDistinguished

theorem isAdicComplete_quotient (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S] :
    IsAdicComplete (span {Ideal.Quotient.mk (span {ξ}) (teichmuller p ϖ)}) (WittVector p S ⧸ span {ξ}) := by
  have : IsAdicComplete (span {teichmuller p ϖ}) (WittVector p S) :=
    .span_singleton_of_mem (I := span {(p : WittVector p S), teichmuller p ϖ}) (subset_span (by simp))
  have h := IsAdicComplete.quotient_span_singleton (I := span {teichmuller p ϖ}) (ξ := ξ)
    fun n x hx ↦ by
      rw [span_singleton_pow, mem_span_singleton] at hx ⊢
      exact hξ.teichmuller_pow_dvd_of_dvd_mul hξ₀ hx
  rwa [map_span, Set.image_singleton] at h

theorem span_pair_teichmuller_eq (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0) :
    span {ξ, teichmuller p ϖ} = span {(p : WittVector p S), teichmuller p ϖ} := by
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hξ
  obtain ⟨c, hc⟩ := hξ₀
  rw [hc, map_mul] at hu
  rw [hu, span_pair_right_mul_add, span_insert, span_singleton_mul_right_unit u.isUnit,
    ← span_insert]

theorem map_span_p_teichmuller (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0) :
    (span {(p : WittVector p S), teichmuller p ϖ}).map (Ideal.Quotient.mk (span {ξ})) =
      span {Ideal.Quotient.mk (span {ξ}) (teichmuller p ϖ)} := by
  rw [← hξ.span_pair_teichmuller_eq hξ₀, map_span, Set.image_pair, Ideal.Quotient.mk_singleton_self,
    span_insert_zero]

theorem isAdicComplete_quotient_natCast (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S] :
    IsAdicComplete (span {(p : WittVector p S ⧸ span {ξ})}) (WittVector p S ⧸ span {ξ}) := by
  have := hξ.isAdicComplete_quotient hξ₀
  obtain ⟨m, hm⟩ := hξ₀
  obtain ⟨c, hc⟩ := mem_span_singleton.mp hm
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hξ

  have hξ' : Ideal.Quotient.mk (span {ξ}) (teichmuller p (ξ.coeff 0)) =
      -((p : WittVector p S ⧸ span {ξ}) * Ideal.Quotient.mk (span {ξ}) ↑u) := by
    rw [eq_neg_iff_add_eq_zero, ← map_natCast (Ideal.Quotient.mk (span {ξ})), ← map_mul, ← map_add,
      ← hu, Ideal.Quotient.mk_singleton_self]
  have hdvd : Ideal.Quotient.mk (span {ξ}) (teichmuller p ϖ) ∣ (p : WittVector p S ⧸ span {ξ}) ^ (m + 1) := by
    refine ⟨(-Ideal.Quotient.mk (span {ξ}) ↑u⁻¹) ^ (m + 1) *
      Ideal.Quotient.mk (span {ξ}) (teichmuller p (ξ.coeff 0 * c)), ?_⟩
    have hϖ : Ideal.Quotient.mk (span {ξ}) (teichmuller p ϖ) *
        Ideal.Quotient.mk (span {ξ}) (teichmuller p (ξ.coeff 0 * c)) =
        Ideal.Quotient.mk (span {ξ}) (teichmuller p (ξ.coeff 0)) ^ (m + 1) := by
      rw [← map_mul, ← map_mul, ← map_pow, ← map_pow, pow_succ, hc]
      congr 2
      ring
    have hu' : Ideal.Quotient.mk (span {ξ}) ↑u⁻¹ * Ideal.Quotient.mk (span {ξ}) ↑u = 1 := by
      rw [← map_mul, u.inv_mul, map_one]
    rw [mul_left_comm, hϖ, hξ', ← mul_pow]
    congr 1
    linear_combination -(p : WittVector p S ⧸ span {ξ}) * hu'
  have : IsAdicComplete (span {(p : WittVector p S ⧸ span {ξ})} ^ (m + 1)) (WittVector p S ⧸ span {ξ}) := by
    rw [span_singleton_pow]
    exact .span_singleton_of_dvd hdvd
  exact .of_pow_le_of_pow_le (k := m + 1) le_rfl
    ((pow_one _).trans_le (Ideal.pow_le_self m.succ_ne_zero))

private theorem span_le_ker_mk_comp_constantCoeff (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0) :
    span {ξ} ≤ RingHom.ker ((Ideal.Quotient.mk (span {ϖ})).comp (constantCoeff : WittVector p S →+* S)) := by
  rw [ker_mk_comp_constantCoeff, ← hξ.span_pair_teichmuller_eq hξ₀]
  exact span_mono (by simp)

private noncomputable def quotientMap (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0) :
    WittVector p S ⧸ span {ξ} →+* S ⧸ span {ϖ} :=
  Ideal.Quotient.lift (span {ξ}) ((Ideal.Quotient.mk (span {ϖ})).comp constantCoeff)
    fun _ ha ↦ RingHom.mem_ker.mp (span_le_ker_mk_comp_constantCoeff hξ hξ₀ ha)

private theorem quotientMap_mk (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0) (x : WittVector p S) :
    quotientMap hξ hξ₀ (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (x.coeff 0) :=
  rfl

private theorem ker_quotientMap (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0) :
    RingHom.ker (quotientMap hξ hξ₀) = span {Ideal.Quotient.mk (span {ξ}) (teichmuller p ϖ)} := by
  rw [quotientMap, Ideal.ker_quotient_lift _ (span_le_ker_mk_comp_constantCoeff hξ hξ₀),
    ker_mk_comp_constantCoeff, hξ.map_span_p_teichmuller hξ₀]

private theorem quotientMap_surjective (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0) :
    Function.Surjective (quotientMap hξ hξ₀) :=
  Ideal.Quotient.lift_surjective_of_surjective _ _
    (Ideal.Quotient.mk_surjective.comp (constantCoeff_surjective (p := p)))

noncomputable def quotientTeichmullerEquiv (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0) :
    (WittVector p S ⧸ span {ξ}) ⧸ span {Ideal.Quotient.mk (span {ξ}) (teichmuller p ϖ)} ≃+*
      S ⧸ span {ϖ} :=
  (quotEquivOfEq (ker_quotientMap hξ hξ₀).symm).trans
    (RingHom.quotientKerEquivOfSurjective (quotientMap_surjective hξ hξ₀))

@[simp]
theorem quotientTeichmullerEquiv_mk_mk (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0)
    (x : WittVector p S) :
    hξ.quotientTeichmullerEquiv hξ₀ (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x)) =
      Ideal.Quotient.mk _ (x.coeff 0) := by
  rw [quotientTeichmullerEquiv, RingEquiv.trans_apply, quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, quotientMap_mk]

@[simp]
theorem quotientTeichmullerEquiv_symm_mk (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0) (a : S) :
    (hξ.quotientTeichmullerEquiv hξ₀).symm (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (teichmuller p a)) := by
  rw [RingEquiv.symm_apply_eq, quotientTeichmullerEquiv_mk_mk, teichmuller_coeff_zero]

theorem comap_map_algebraMap (hξ : ξ.IsDistinguished) (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical)
    (hϖ : ϖ ∈ S⁰) (L : Type*) [CommRing L] [Algebra (WittVector p S) L]
    [IsLocalization.Away (teichmuller p ϖ) L] :
    ((span {ξ}).map (algebraMap (WittVector p S) L)).comap (algebraMap (WittVector p S) L) = span {ξ} := by
  refine le_antisymm (fun x hx ↦ ?_) le_comap_map
  obtain ⟨_, ⟨n, rfl⟩, hx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers (teichmuller p ϖ)) L _ x).mp (mem_comap.mp hx)

  have hreg := pow_mem (hξ.mk_teichmuller_mem_nonZeroDivisors hξ₀ hϖ) n
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow] at hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact mem_nonZeroDivisors_iff_left.mp hreg _ hx

end IsDistinguished

end WittVector
end

section
-- pretilt
open Finset Ideal
open scoped nonZeroDivisors

namespace ModP

def map (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    ModP A p →+* ModP B p :=
  Ideal.quotientMap (span {(p : B)}) f <| by
    rw [span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact mem_span_singleton_self (p : B)

theorem map_def (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    ∃ h : span {(p : A)} ≤ (span {(p : B)}).comap f,
      map p f = Ideal.quotientMap (span {(p : B)}) f h :=
  ⟨_, rfl⟩

@[simp]
theorem map_mk (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (a : A) :
    map p f (Ideal.Quotient.mk (span {(p : A)}) a) =
      Ideal.Quotient.mk (span {(p : B)}) (f a) :=
  Ideal.quotientMap_mk

end ModP

namespace Perfection

section MapEquiv

variable (p : ℕ) [Fact p.Prime] {R S : Type*} [CommSemiring R] [CommSemiring S]
  [CharP R p] [CharP S p]

def mapEquiv (e : R ≃+* S) : Perfection R p ≃+* Perfection S p :=
  RingEquiv.ofRingHom (map p e.toRingHom) (map p e.symm.toRingHom)
    (RingHom.ext fun x ↦ ext fun n ↦ e.apply_symm_apply (coeff S p n x))
    (RingHom.ext fun x ↦ ext fun n ↦ e.symm_apply_apply (coeff R p n x))

@[simp]
theorem mapEquiv_toRingHom (e : R ≃+* S) :
    (mapEquiv p e : Perfection R p →+* Perfection S p) = map p (e : R →+* S) := by
  rfl

variable {p}

@[simp]
theorem coeff_mapEquiv (e : R ≃+* S) (x : Perfection R p) (n : ℕ) :
    coeff S p n (mapEquiv p e x) = e (coeff R p n x) := by
  rfl

@[simp]
theorem coeff_mapEquiv_symm (e : R ≃+* S) (y : Perfection S p) (n : ℕ) :
    coeff R p n ((mapEquiv p e).symm y) = e.symm (coeff S p n y) := by
  rfl

end MapEquiv

end Perfection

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

theorem mem_jacobson_of_coeff_zero_mem {π : O} (hπ : π ∈ Ideal.jacobson ⊥) {w : PreTilt O p}
    (hw : PreTilt.coeff 0 w = Ideal.Quotient.mk _ π) : w ∈ Ideal.jacobson ⊥ := by
  have hπ' : ∀ a : O, IsUnit (π * a + 1) :=
    bcm_mem_jacobson.mp (by simpa only [Ideal.jacobson_bot] using hπ)
  suffices hw' : w ∈ Ring.jacobson (PreTilt O p) by simpa only [Ideal.jacobson_bot] using hw'
  refine bcm_mem_jacobson.mpr fun z ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff 0 z)
  have hmap : PreTilt.coeff 0 (w * z + 1) = Ideal.Quotient.mk _ (π * a + 1) := by
    rw [map_add, map_mul, map_one, hw, ← ha, map_add, map_mul, map_one]
  rw [isUnit_iff_coeff_zero, hmap]
  exact (hπ' a).map _

theorem mem_jacobson_of_coeff_zero_eq_zero {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0) :
    t ∈ Ideal.jacobson ⊥ :=
  mem_jacobson_of_coeff_zero_mem (zero_mem _) (by rw [ht, map_zero])

theorem coeff_zero_surjective (hF : Function.Surjective (fun x : ModP O p ↦ x ^ p)) :
    Function.Surjective (PreTilt.coeff (O := O) (p := p) 0) :=
  Perfection.coeffMonoidHom_surjective hF 0

private theorem coeff_pow_eq_zero_of_ge {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0)
    {k j : ℕ} (hkj : p ^ k ≤ j) : PreTilt.coeff k (t ^ j) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  have hk : PreTilt.coeff k t ^ p ^ k = PreTilt.coeff 0 t :=
    Perfection.coeffMonoidHom_pow_p_pow_self t k
  rw [pow_add, map_mul, map_pow, hk, ht, zero_mul]

private def tsumAux {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0) (c : ℕ → PreTilt O p) :
    PreTilt O p :=
  ⟨fun k ↦ ∑ j ∈ range (p ^ k), PreTilt.coeff k (t ^ j * c j), fun k ↦ by
    have h1 : (∑ j ∈ range (p ^ (k + 1)), PreTilt.coeff (k + 1) (t ^ j * c j)) ^ p =
        ∑ j ∈ range (p ^ (k + 1)), PreTilt.coeff k (t ^ j * c j) := by
      rw [← frobenius_def, map_sum]
      exact sum_congr rfl fun j _ ↦ by rw [frobenius_def, coeff_pow_p]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_succ k))
    have hzero : ∑ x ∈ range m, PreTilt.coeff k (t ^ (p ^ k + x) * c (p ^ k + x)) = 0 :=
      sum_eq_zero fun x _ ↦ by
        rw [map_mul, coeff_pow_eq_zero_of_ge ht (Nat.le_add_right _ _), zero_mul]
    rw [h1, hm, sum_range_add, hzero, add_zero]⟩

private theorem coeff_tsumAux {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0)
    (c : ℕ → PreTilt O p) (k : ℕ) :
    PreTilt.coeff k (tsumAux ht c) = ∑ j ∈ range (p ^ k), PreTilt.coeff k (t ^ j * c j) := rfl

private theorem tsumAux_split {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0)
    (c : ℕ → PreTilt O p) (n : ℕ) :
    tsumAux ht c = ∑ j ∈ range n, t ^ j * c j + t ^ n * tsumAux ht (fun j ↦ c (n + j)) := by
  apply PreTilt.ext; intro k
  rw [map_add, map_sum, map_mul, coeff_tsumAux, coeff_tsumAux]
  rcases le_or_gt (p ^ k) n with hkn | hnk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have h1 : ∑ x ∈ range d, PreTilt.coeff k (t ^ (p ^ k + x) * c (p ^ k + x)) = 0 :=
      sum_eq_zero fun x _ ↦ by
        rw [map_mul, coeff_pow_eq_zero_of_ge ht (Nat.le_add_right _ _), zero_mul]
    have h2 : PreTilt.coeff k (t ^ (p ^ k + d)) = 0 :=
      coeff_pow_eq_zero_of_ge ht (Nat.le_add_right _ _)
    rw [sum_range_add, h1, h2, add_zero, zero_mul, add_zero]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnk.le
    have hp : p ^ k = d + n := by omega
    conv_lhs => rw [hd, sum_range_add]
    congr 1
    have hzero : ∑ x ∈ range n,
        PreTilt.coeff k (t ^ n) * PreTilt.coeff k (t ^ (d + x) * c (n + (d + x))) = 0 :=
      sum_eq_zero fun x _ ↦ by
        rw [← map_mul, ← mul_assoc, ← pow_add, map_mul,
          coeff_pow_eq_zero_of_ge ht (by omega : p ^ k ≤ n + (d + x)), zero_mul]
    rw [mul_sum, hp, sum_range_add, hzero, add_zero]
    exact sum_congr rfl fun j _ ↦ by rw [← map_mul, ← mul_assoc, ← pow_add]

theorem isAdicComplete_of_coeff_zero_eq_zero {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0) :
    IsAdicComplete (Ideal.span {t}) (PreTilt O p) where
  haus' x hx := ext fun k ↦ by
    have hk := hx (p ^ k)
    rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hk
    obtain ⟨c, rfl⟩ := hk
    rw [map_zero, map_mul, coeff_pow_eq_zero_of_ge ht le_rfl, zero_mul]
  prec' f hf := by
    classical
    have hd (n : ℕ) : ∃ c : PreTilt O p, t ^ n * c = f (n + 1) - f n := by
      have h := SModEq.sub_mem.mp (hf (Nat.le_succ n)).symm
      rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
      exact h.imp fun _ hc ↦ hc.symm
    choose c hc using hd
    refine ⟨f 0 + tsumAux ht c, fun n ↦ ?_⟩
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, tsumAux_split ht c n]
    have htel : ∑ j ∈ range n, t ^ j * c j = f n - f 0 := by
      simp only [hc]; exact sum_range_sub f n
    exact ⟨-(tsumAux ht fun j ↦ c (n + j)), by linear_combination -htel⟩

theorem isAdicComplete_of_coeff_zero_pow_eq_zero {w : PreTilt O p} {m : ℕ} (hm : m ≠ 0)
    (hw : PreTilt.coeff 0 w ^ m = 0) : IsAdicComplete (Ideal.span {w}) (PreTilt O p) := by
  have : IsAdicComplete (Ideal.span {w ^ m}) (PreTilt O p) :=
    isAdicComplete_of_coeff_zero_eq_zero (by rw [map_pow, hw])
  rw [← Ideal.span_singleton_pow] at this
  exact IsAdicComplete.of_pow_le_of_pow_le (I := Ideal.span {w} ^ m) (k := m) (l := 1) le_rfl
    (by rw [pow_one]; exact Ideal.pow_le_self hm)

end PreTilt

namespace WittVector

theorem IsDistinguished.mem_nonZeroDivisors_of_perfectRing {p : ℕ} [Fact p.Prime] {S : Type*}
    [CommRing S] [CharP S p] [PerfectRing S p] {ξ : WittVector p S} (hξ : ξ.IsDistinguished) :
    ξ ∈ (WittVector p S)⁰ := by
  have : IsReduced S := TauCeti.isReduced_of_perfectRing S p
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hξ
  set a := ξ.coeff 0
  have hstep {x : WittVector p S} (hx : ξ * x = 0) :
      ∃ x' : WittVector p S, x = p * x' ∧ ξ * x' = 0 := by
    obtain ⟨x', hx'⟩ : ∃ x' : WittVector p S, x = teichmuller p (x.coeff 0) + p * x' := by
      simpa only [range_one, sum_singleton, pow_zero, pow_one, mul_one,
        teichmullerCoeff_zero] using exists_eq_sum_teichmullerCoeff_add_pow_mul x 1
    have hax₀ : a * x.coeff 0 = 0 := by
      simpa only [mul_coeff_zero, zero_coeff] using congrArg (coeff · 0) hx
    have hteich : teichmuller p a * teichmuller p (x.coeff 0) = 0 := by
      rw [← map_mul, hax₀, teichmuller_zero]
    have hp_prod : (u * teichmuller p (x.coeff 0) + teichmuller p a * x' + p * u * x') *
        (p : WittVector p S) = 0 := by
      have hexp : (teichmuller p a + p * u) * (teichmuller p (x.coeff 0) + p * x') =
          teichmuller p a * teichmuller p (x.coeff 0) +
            (u * teichmuller p (x.coeff 0) + teichmuller p a * x' + p * u * x') * p := by ring
      rw [← hu, ← hx', hx, hteich, zero_add] at hexp
      exact hexp.symm
    have hc0 : (u : WittVector p S).coeff 0 * x.coeff 0 + a * x'.coeff 0 = 0 := by
      simpa only [add_coeff_zero, mul_coeff_zero, teichmuller_coeff_zero, coeff_p_zero, zero_mul,
        add_zero, zero_coeff] using congrArg (coeff · 0) (eq_zero_of_p_mul_eq_zero _ hp_prod)
    have hsq : (u : WittVector p S).coeff 0 * x.coeff 0 ^ 2 = 0 := by
      calc
        (u : WittVector p S).coeff 0 * x.coeff 0 ^ 2 =
            x.coeff 0 * ((u : WittVector p S).coeff 0 * x.coeff 0 + a * x'.coeff 0) -
              (a * x.coeff 0) * x'.coeff 0 := by ring
        _ = 0 := by rw [hc0, hax₀, mul_zero, zero_mul, sub_zero]
    have hu0 : IsUnit ((u : WittVector p S).coeff 0) := isUnit_iff_isUnit_coeff_zero.mp u.isUnit
    have hx0 : x.coeff 0 = 0 :=
      IsNilpotent.eq_zero ⟨2, hu0.mul_right_inj.mp (hsq.trans (mul_zero _).symm)⟩
    have hx_eq : x = p * x' := by rw [hx', hx0, teichmuller_zero, zero_add]
    exact ⟨x', hx_eq, eq_zero_of_p_mul_eq_zero _ (by linear_combination hx - ξ * hx_eq)⟩
  have hpow (n : ℕ) :
      ∀ {x : WittVector p S}, ξ * x = 0 → (p : WittVector p S) ^ n ∣ x := by
    induction n with
    | zero => intro x _; simp
    | succ n ih =>
      intro x hx
      obtain ⟨x', rfl, hx'⟩ := hstep hx
      exact pow_succ' (p : WittVector p S) n ▸ mul_dvd_mul_left _ (ih hx')
  refine mem_nonZeroDivisors_iff_left.mpr fun x hx ↦
    IsHausdorff.haus (isAdicCompleteIdealSpanP (p := p) (k := S)).toIsHausdorff x fun n ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact hpow n hx

end WittVector
end

section
-- permanence
open Ideal
open scoped nonZeroDivisors

section Helpers

private theorem isUnit_of_add_isUnit_of_mem_jacobson {R : Type*} [CommRing R] {a b : R}
    (ha : a ∈ Ring.jacobson R) (hab : IsUnit (a + b)) : IsUnit b := by
  have := isLocalHom_of_le_jacobson_bot (Ring.jacobson R) (by rw [Ideal.jacobson_bot])
  exact isUnit_of_map_unit (Ideal.Quotient.mk (Ring.jacobson R)) b <| by
    simpa only [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add] using
      hab.map (Ideal.Quotient.mk (Ring.jacobson R))

private theorem isDistinguished_p_add_teichmuller_mul_of_mem_jacobson {p : ℕ} [Fact p.Prime]
    {S : Type*} [CommRing S] [CharP S p] {w : S} (hw : w ∈ Ideal.jacobson ⊥)
    (α : WittVector p S) :
    ((p : WittVector p S) + WittVector.teichmuller p w * α).IsDistinguished := by
  obtain ⟨v, hv⟩ := WittVector.exists_eq_teichmuller_add_verschiebung
    (WittVector.teichmuller p w * α)
  have hv0 : v.coeff 0 = (WittVector.teichmuller p w * α).coeff 1 := by
    rw [hv, WittVector.teichmuller_add_verschiebung_coeff_succ]
  have h_eq : (p : WittVector p S) + WittVector.teichmuller p w * α =
      WittVector.teichmuller p ((WittVector.teichmuller p w * α).coeff 0) +
        WittVector.verschiebung (1 + v) := by
    rw [map_add, ← map_one (WittVector.frobenius (p := p) (R := S)),
      WittVector.verschiebung_frobenius]
    linear_combination hv
  rw [WittVector.isDistinguished_iff, h_eq, WittVector.teichmuller_add_verschiebung_coeff_succ,
    WittVector.add_coeff_zero, WittVector.one_coeff_zero, hv0, WittVector.mul_coeff_one_charP,
    WittVector.teichmuller_coeff_pos p w 1 one_pos, mul_zero, add_zero, add_comm,
    WittVector.teichmuller_coeff_zero]
  have hwp : w ^ p ∈ Ring.jacobson S := by
    simpa only [Ideal.jacobson_bot] using
      Ideal.pow_mem_of_mem _ hw p (Fact.out : p.Prime).pos
  exact bcm_mem_jacobson.mp hwp (α.coeff 1)

end Helpers

namespace TauCeti.Perfectoid

namespace IsIntegralPerfectoid

section Kernel

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)]

theorem isDistinguished_of_ker_fontaineTheta_eq_span {ξ : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A p) = span {ξ}) : ξ.IsDistinguished := by
  have hp : p.Prime := Fact.out
  obtain ⟨π, hπp, hπc⟩ := exists_adic_element (p := p) (A := A)
  have hπjac : π ∈ Ideal.jacobson (⊥ : Ideal A) := by
    have hj := IsAdicComplete.le_jacobson_bot (span {π}) (mem_span_singleton_self π)
    exact hj
  obtain ⟨w, hw⟩ := PreTilt.coeff_zero_surjective (frobenius_surjective (p := p) (A := A))
    (Ideal.Quotient.mk (span {(p : A)}) π)
  have hw_jac : w ∈ Ideal.jacobson ⊥ := PreTilt.mem_jacobson_of_coeff_zero_mem hπjac hw
  have hpdvd : (p : A) ∣ w.untilt - π := by
    rw [← mem_span_singleton, ← Ideal.Quotient.eq, PreTilt.mk_untilt_eq_coeff_zero, hw]
  have hassoc : Associated π w.untilt :=
    TauCeti.associated_of_mul_dvd_sub_of_mem_jacobson
      (Ideal.pow_mem_of_mem _ hπjac (p - 1) (Nat.sub_pos_of_lt hp.one_lt))
      (by rw [← pow_succ', Nat.sub_add_cancel hp.one_le]; exact hπp.trans hpdvd)
  obtain ⟨c, hc⟩ := hassoc.pow_pow.dvd_iff_dvd_left.mp hπp
  obtain ⟨γ, rfl⟩ := surjective_fontaineTheta (p := p) (A := A) c
  let α : WittVector p (PreTilt A p) := -(WittVector.teichmuller p (w ^ (p - 1)) * γ)
  let η : WittVector p (PreTilt A p) :=
    (p : WittVector p (PreTilt A p)) + WittVector.teichmuller p w * α
  have hη_mem : η ∈ RingHom.ker (WittVector.fontaineTheta A p) := by
    rw [RingHom.mem_ker]
    have hmul : WittVector.teichmuller p w * α = -(WittVector.teichmuller p (w ^ p) * γ) := by
      simp only [α, mul_neg, ← mul_assoc, ← map_mul, ← pow_succ', Nat.sub_add_cancel hp.one_le]
    rw [show η = p + WittVector.teichmuller p w * α from rfl, hmul, map_add, map_natCast, map_neg,
      map_mul, WittVector.fontaineTheta_teichmuller, map_pow, hc]
    ring
  rw [hξ, mem_span_singleton] at hη_mem
  obtain ⟨y, hy⟩ := hη_mem
  have hη_dist : η.IsDistinguished :=
    isDistinguished_p_add_teichmuller_mul_of_mem_jacobson hw_jac α
  have hξ_mem : WittVector.fontaineTheta A p ξ = 0 :=
    RingHom.mem_ker.mp (hξ ▸ mem_span_singleton_self ξ)
  have hξ0_coeff : PreTilt.coeff 0 (ξ.coeff 0) = 0 := by
    rw [← WittVector.mk_fontaineTheta, hξ_mem, map_zero]
  have hξ0_jac : ξ.coeff 0 ∈ Ideal.jacobson ⊥ :=
    PreTilt.mem_jacobson_of_coeff_zero_eq_zero hξ0_coeff
  have hξ0p_mul_jac : ξ.coeff 0 ^ p * y.coeff 1 ∈ Ring.jacobson (PreTilt A p) := by
    simpa only [Ideal.jacobson_bot] using
      Ideal.mul_mem_right (y.coeff 1) _ (Ideal.pow_mem_of_mem _ hξ0_jac p hp.pos)
  rw [WittVector.isDistinguished_iff, hy, WittVector.mul_coeff_one_charP] at hη_dist
  exact WittVector.isDistinguished_iff.mpr
    (isUnit_of_mul_isUnit_right (isUnit_of_add_isUnit_of_mem_jacobson hξ0p_mul_jac hη_dist))
end Kernel
end IsIntegralPerfectoid
end TauCeti.Perfectoid
end

section
-- mapEquiv
namespace WittVector

section Functoriality
variable {p : ℕ} [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

theorem map_comp (g : S →+* T) (f : R →+* S) :
    (map (p := p) g).comp (map f) = map (g.comp f) := by
  ext x n; simp only [RingHom.comp_apply, map_coeff]

 noncomputable def mapEquiv (e : R ≃+* S) : WittVector p R ≃+* WittVector p S :=
  { map (p := p) e.toRingHom with
    toFun := map e.toRingHom
    invFun := map e.symm.toRingHom
    left_inv x := by
      rw [← RingHom.comp_apply, map_comp, e.symm_toRingHom_comp_toRingHom, map_id, RingHom.id_apply]
    right_inv y := by
      rw [← RingHom.comp_apply, map_comp, e.toRingHom_comp_symm_toRingHom, map_id,
        RingHom.id_apply] }

theorem mapEquiv_def (e : R ≃+* S) : (mapEquiv (p := p) e).toRingHom = map e.toRingHom := rfl

@[simp] theorem mapEquiv_apply (e : R ≃+* S) (x : WittVector p R) :
    mapEquiv (p := p) e x = map e.toRingHom x := rfl

@[simp] theorem mapEquiv_symm_apply (e : R ≃+* S) (y : WittVector p S) :
    (mapEquiv (p := p) e).symm y = map e.symm.toRingHom y := rfl

theorem coeff_mapEquiv (e : R ≃+* S) (x : WittVector p R) (n : ℕ) :
    (mapEquiv (p := p) e x).coeff n = e (x.coeff n) := rfl

@[simp] theorem mapEquiv_refl :
    mapEquiv (p := p) (RingEquiv.refl R) = RingEquiv.refl (WittVector p R) := by ext x n; rfl

@[simp] theorem mapEquiv_symm (e : R ≃+* S) :
    (mapEquiv (p := p) e).symm = mapEquiv (p := p) e.symm := rfl

theorem mapEquiv_trans (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    (mapEquiv (p := p) e₁).trans (mapEquiv e₂) = mapEquiv (e₁.trans e₂) := by ext x n; rfl
end Functoriality

end WittVector
end

section
-- untilt
open Ideal

theorem IsAdicComplete.span_singleton_of_mem_radical {R : Type*} [CommRing R] {ϖ a : R}
    [IsAdicComplete (span {ϖ}) R] (ha : a ∈ (span {ϖ}).radical) :
    IsAdicComplete (span {a}) R := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact IsAdicComplete.of_subsingleton _ _
  obtain ⟨m, hm⟩ := ha
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [pow_zero] at hm
    obtain ⟨c, hc⟩ := mem_span_singleton.mp hm
    exact (IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self ϖ)
      (isUnit_iff_exists_inv.mpr ⟨c, hc.symm⟩)).elim
  · have : IsAdicComplete (span {a ^ m}) R := IsAdicComplete.span_singleton_of_mem hm
    rw [← span_singleton_pow] at this
    exact IsAdicComplete.of_pow_le_of_pow_le (I := span {a} ^ m) (k := m) (l := 1) le_rfl
      ((pow_one _).trans_le (Ideal.pow_le_self hm0))

namespace Perfection

section QuotientRingEquiv

variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] (I : Ideal R)
  [CharP (R ⧸ I) p] [IsAdicComplete I R]

noncomputable def modIdealRingEquiv : Perfection R p ≃+* Perfection (R ⧸ I) p :=
  { quotientMulEquiv p I with
    map_add' := (map p (Ideal.Quotient.mk I)).map_add }

theorem modIdealRingEquiv_def :
    (modIdealRingEquiv p I).toRingHom = map p (Ideal.Quotient.mk I) := by rfl

@[simp]
theorem toMulEquiv_modIdealRingEquiv :
    (modIdealRingEquiv p I : Perfection R p ≃* Perfection (R ⧸ I) p) =
      quotientMulEquiv p I := by rfl

variable {p I}

@[simp]
theorem coeff_modIdealRingEquiv (x : Perfection R p) (n : ℕ) :
    coeff (R ⧸ I) p n (modIdealRingEquiv p I x) = Ideal.Quotient.mk I (coeff R p n x) := by rfl

theorem coeff_zero_modIdealRingEquiv_symm (x : Perfection (R ⧸ I) p) :
    coeff R p 0 ((modIdealRingEquiv p I).symm x) = teichmuller₀ p I x :=
  coeff_zero_symm_quotientMulEquiv x

@[simp]
theorem coeff_modIdealRingEquiv_symm (x : Perfection (R ⧸ I) p) (n : ℕ) :
    coeff R p n ((modIdealRingEquiv p I).symm x) =
      teichmuller₀ p I ((pthRootMonoidHom (R ⧸ I) p)^[n] x) :=
  coeffMonoidHom_symm_quotientMulEquiv x n

end QuotientRingEquiv

end Perfection

namespace WittVector.IsDistinguished

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  {ϖ : S} {ξ : WittVector p S}


theorem span_pair_p_eq (hξ : ξ.IsDistinguished) :
    span {ξ, (p : WittVector p S)} = span {(p : WittVector p S), teichmuller p (ξ.coeff 0)} := by
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hξ
  ext w
  simp only [mem_span_pair]
  exact ⟨fun ⟨a, b, hw⟩ ↦ ⟨a * u + b, a, by linear_combination hw - a * hu⟩,
    fun ⟨a, b, hw⟩ ↦ ⟨b, a - b * u, by linear_combination hw + b * hu⟩⟩

theorem map_span_p_teichmuller_coeff_zero (hξ : ξ.IsDistinguished) :
    (span {(p : WittVector p S), teichmuller p (ξ.coeff 0)}).map (Ideal.Quotient.mk (span {ξ})) =
      span {(p : WittVector p S ⧸ span {ξ})} := by
  rw [← hξ.span_pair_p_eq, map_span, Set.image_pair, Ideal.Quotient.mk_singleton_self,
    span_insert_zero, map_natCast]

noncomputable def modPQuotientEquiv (hξ : ξ.IsDistinguished) :
    ModP (WittVector p S ⧸ span {ξ}) p ≃+* S ⧸ span {ξ.coeff 0} :=
  (quotEquivOfEq (hξ.map_span_p_teichmuller_coeff_zero.symm.trans
      (hξ.map_span_p_teichmuller (dvd_refl _)))).trans
    (hξ.quotientTeichmullerEquiv (dvd_refl _))

theorem modPQuotientEquiv_def (hξ : ξ.IsDistinguished) :
    (hξ.modPQuotientEquiv.toRingHom.comp
        (Ideal.Quotient.mk (span {(p : WittVector p S ⧸ span {ξ})}))).comp (Ideal.Quotient.mk (span {ξ})) =
      (Ideal.Quotient.mk (span {ξ.coeff 0})).comp constantCoeff := by
  ext w
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, modPQuotientEquiv, RingEquiv.trans_apply, quotEquivOfEq_mk,
    quotientTeichmullerEquiv_mk_mk, constantCoeff_apply]

@[simp]
theorem modPQuotientEquiv_mk_mk (hξ : ξ.IsDistinguished) (w : WittVector p S) :
    hξ.modPQuotientEquiv
        (Ideal.Quotient.mk (span {(p : WittVector p S ⧸ span {ξ})}) (Ideal.Quotient.mk (span {ξ}) w)) =
      Ideal.Quotient.mk (span {ξ.coeff 0}) (w.coeff 0) :=
  RingHom.congr_fun hξ.modPQuotientEquiv_def w

@[simp]
theorem modPQuotientEquiv_symm_mk (hξ : ξ.IsDistinguished) (s : S) :
    hξ.modPQuotientEquiv.symm (Ideal.Quotient.mk (span {ξ.coeff 0}) s) =
      Ideal.Quotient.mk (span {(p : WittVector p S ⧸ span {ξ})})
        (Ideal.Quotient.mk (span {ξ}) (teichmuller p s)) := by
  rw [RingEquiv.symm_apply_eq, modPQuotientEquiv_mk_mk, teichmuller_coeff_zero]

theorem isUnit_natCast_quotient_iff (hξ : ξ.IsDistinguished) (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical)
    [IsAdicComplete (span {ϖ}) S] :
    IsUnit (p : WittVector p S ⧸ span {ξ}) ↔ IsUnit ϖ := by
  constructor
  · intro hp
    have hsubA : Subsingleton (ModP (WittVector p S ⧸ span {ξ}) p) :=
      Ideal.Quotient.subsingleton_iff.mpr
        (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton_self _) hp)
    have hsubS : Subsingleton (S ⧸ span {ξ.coeff 0}) :=
      hξ.modPQuotientEquiv.symm.injective.subsingleton
    have hu0 : IsUnit (ξ.coeff 0) :=
      span_singleton_eq_top.mp (Ideal.Quotient.subsingleton_iff.mp hsubS)
    obtain ⟨m, hm⟩ := hξ₀
    exact isUnit_of_dvd_unit (mem_span_singleton.mp hm) (hu0.pow m)
  · intro hϖ
    have : Subsingleton S := by
      by_contra hnt
      rw [not_subsingleton_iff_nontrivial] at hnt
      exact IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self ϖ) hϖ
    have : Subsingleton (WittVector p S) :=
      (WittVector.teichmullerCoeff_injective (p := p) (R := S)).subsingleton
    have : Subsingleton (WittVector p S ⧸ span {ξ}) :=
      Ideal.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)
    exact isUnit_of_subsingleton _

theorem not_isUnit_natCast_quotient_iff (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S] :
    ¬IsUnit (p : WittVector p S ⧸ span {ξ}) ↔ ¬IsUnit ϖ :=
  (hξ.isUnit_natCast_quotient_iff hξ₀).not

theorem not_isUnit_natCast_quotient (hξ : ξ.IsDistinguished) (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical)
    [IsAdicComplete (span {ϖ}) S] [Nontrivial S] :
    ¬IsUnit (p : WittVector p S ⧸ span {ξ}) :=
  (hξ.not_isUnit_natCast_quotient_iff hξ₀).mpr
    (IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self ϖ))

theorem fact_not_isUnit_natCast_quotient (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S] [Nontrivial S] :
    Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ}) :=
  ⟨hξ.not_isUnit_natCast_quotient hξ₀⟩

theorem charP_quotient_coeff_zero (hξ : ξ.IsDistinguished)
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})] :
    CharP (S ⧸ span {ξ.coeff 0}) p := by
  have : Nontrivial (ModP (WittVector p S ⧸ span {ξ}) p) := inferInstance
  have : Nontrivial (S ⧸ span {ξ.coeff 0}) := hξ.modPQuotientEquiv.symm.toEquiv.nontrivial
  exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by rw [← map_natCast (Ideal.Quotient.mk _), CharP.cast_eq_zero S p, map_zero])

noncomputable def preTiltQuotientEquiv (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})] :
    S ≃+* PreTilt (WittVector p S ⧸ span {ξ}) p :=
  let : CharP (S ⧸ span {ξ.coeff 0}) p := hξ.charP_quotient_coeff_zero
  let : IsAdicComplete (span {ξ.coeff 0}) S := IsAdicComplete.span_singleton_of_mem_radical hξ₀
  ((PerfectionMap.id p S).equiv.trans (Perfection.modIdealRingEquiv p (span {ξ.coeff 0}))).trans
    (Perfection.mapEquiv p hξ.modPQuotientEquiv.symm)

theorem preTiltQuotientEquiv_def (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})] :
    let : CharP (S ⧸ span {ξ.coeff 0}) p := hξ.charP_quotient_coeff_zero
    let : IsAdicComplete (span {ξ.coeff 0}) S := IsAdicComplete.span_singleton_of_mem_radical hξ₀
    (hξ.preTiltQuotientEquiv hξ₀).toRingHom =
      (Perfection.map p hξ.modPQuotientEquiv.symm.toRingHom).comp
        ((Perfection.modIdealRingEquiv p (span {ξ.coeff 0})).toRingHom.comp
          (PerfectionMap.id p S).equiv.toRingHom) := by
  let : CharP (S ⧸ span {ξ.coeff 0}) p := hξ.charP_quotient_coeff_zero
  let : IsAdicComplete (span {ξ.coeff 0}) S := IsAdicComplete.span_singleton_of_mem_radical hξ₀
  exact RingHom.ext fun s ↦
    RingHom.congr_fun (Perfection.mapEquiv_toRingHom p hξ.modPQuotientEquiv.symm) _

@[simp]
theorem coeff_preTiltQuotientEquiv (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})] (s : S) (n : ℕ) :
    PreTilt.coeff n (hξ.preTiltQuotientEquiv hξ₀ s) =
      Ideal.Quotient.mk (span {(p : WittVector p S ⧸ span {ξ})})
        (Ideal.Quotient.mk (span {ξ})
          (teichmuller p ((_root_.frobeniusEquiv S p).symm^[n] s))) := by
  let : CharP (S ⧸ span {ξ.coeff 0}) p := hξ.charP_quotient_coeff_zero
  let : IsAdicComplete (span {ξ.coeff 0}) S := IsAdicComplete.span_singleton_of_mem_radical hξ₀
  rw [PreTilt.coeff_def]
  exact (Perfection.coeff_mapEquiv hξ.modPQuotientEquiv.symm
      (Perfection.modIdealRingEquiv p (span {ξ.coeff 0}) ((PerfectionMap.id p S).equiv s)) n).trans
    (by rw [Perfection.coeff_modIdealRingEquiv, hξ.modPQuotientEquiv_symm_mk]; rfl)

@[simp]
theorem mk_preTiltQuotientEquiv_symm (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})] (x : PreTilt (WittVector p S ⧸ span {ξ}) p) :
    Ideal.Quotient.mk (span {ξ.coeff 0}) ((hξ.preTiltQuotientEquiv hξ₀).symm x) =
      hξ.modPQuotientEquiv (PreTilt.coeff 0 x) := by
  apply hξ.modPQuotientEquiv.symm.injective
  rw [hξ.modPQuotientEquiv_symm_mk, hξ.modPQuotientEquiv.symm_apply_apply]
  have h := hξ.coeff_preTiltQuotientEquiv hξ₀ ((hξ.preTiltQuotientEquiv hξ₀).symm x) 0
  rw [Function.iterate_zero_apply, RingEquiv.apply_symm_apply] at h
  exact h.symm

@[simp]
theorem untilt_preTiltQuotientEquiv (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})]
    [IsAdicComplete (span {(p : WittVector p S ⧸ span {ξ})}) (WittVector p S ⧸ span {ξ})] (s : S) :
    (hξ.preTiltQuotientEquiv hξ₀ s).untilt =
      Ideal.Quotient.mk (span {ξ}) (teichmuller p s) := by
  have : ExpChar S p := .prime (Fact.out : p.Prime)
  refine Perfection.teichmuller_spec (p := p) (I := span {(p : WittVector p S ⧸ span {ξ})}) fun n ↦ ?_
  let rn : S := (_root_.frobeniusEquiv S p).symm^[n] s
  refine ⟨Ideal.Quotient.mk (span {ξ}) (teichmuller p rn), ?_, ?_⟩
  · rw [← PreTilt.coeff_def, hξ.coeff_preTiltQuotientEquiv hξ₀ s n]
  · rw [← map_pow, ← map_pow, iterate_frobeniusEquiv_symm_pow_p_pow S p s n]
    exact SModEq.refl _

noncomputable def wittPreTiltQuotientEquiv (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})] :
    WittVector p S ≃+* WittVector p (PreTilt (WittVector p S ⧸ span {ξ}) p) :=
  WittVector.mapEquiv (hξ.preTiltQuotientEquiv hξ₀)

theorem wittPreTiltQuotientEquiv_def (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})] :
    (hξ.wittPreTiltQuotientEquiv hξ₀).toRingHom =
      WittVector.map (hξ.preTiltQuotientEquiv hξ₀).toRingHom := by rfl

@[simp]
theorem coeff_wittPreTiltQuotientEquiv (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})] (w : WittVector p S) (n : ℕ) :
    (hξ.wittPreTiltQuotientEquiv hξ₀ w).coeff n = hξ.preTiltQuotientEquiv hξ₀ (w.coeff n) := by rfl

@[simp]
theorem coeff_wittPreTiltQuotientEquiv_symm (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})] (y : WittVector p (PreTilt (WittVector p S ⧸ span {ξ}) p)) (n : ℕ) :
    ((hξ.wittPreTiltQuotientEquiv hξ₀).symm y).coeff n =
      (hξ.preTiltQuotientEquiv hξ₀).symm (y.coeff n) := by rfl

@[simp]
theorem fontaineTheta_wittPreTiltQuotientEquiv (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})]
    [IsAdicComplete (span {(p : WittVector p S ⧸ span {ξ})}) (WittVector p S ⧸ span {ξ})] (w : WittVector p S) :
    WittVector.fontaineTheta (WittVector p S ⧸ span {ξ}) p (hξ.wittPreTiltQuotientEquiv hξ₀ w) =
      Ideal.Quotient.mk (span {ξ}) w := by
  apply (IsHausdorff.eq_iff_smodEq (I := span {(p : WittVector p S ⧸ span {ξ})})).mpr fun n ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top]
  let qA := Ideal.Quotient.mk (span {(p : WittVector p S ⧸ span {ξ})} ^ n)
  suffices hq : qA.comp ((WittVector.fontaineTheta (WittVector p S ⧸ span {ξ}) p).comp
      (hξ.wittPreTiltQuotientEquiv hξ₀).toRingHom) = qA.comp (Ideal.Quotient.mk (span {ξ})) by
    exact SModEq.idealQuotientMk.mpr (RingHom.congr_fun hq w)
  refine WittVector.eq_of_apply_teichmuller_eq _ _ ⟨n, ?_⟩ fun s ↦ ?_
  · rw [← map_natCast qA, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (mem_span_singleton_self _) n
  · change qA (WittVector.fontaineTheta (WittVector p S ⧸ span {ξ}) p
        (WittVector.map (hξ.preTiltQuotientEquiv hξ₀ : S →+* _) (teichmuller p s))) =
      qA (Ideal.Quotient.mk (span {ξ}) (teichmuller p s))
    rw [WittVector.map_teichmuller, RingEquiv.coe_toRingHom, WittVector.fontaineTheta_teichmuller,
      hξ.untilt_preTiltQuotientEquiv hξ₀ s]

theorem fontaineTheta_comp_wittPreTiltQuotientEquiv (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})]
    [IsAdicComplete (span {(p : WittVector p S ⧸ span {ξ})}) (WittVector p S ⧸ span {ξ})] :
    (WittVector.fontaineTheta (WittVector p S ⧸ span {ξ}) p).comp
        (hξ.wittPreTiltQuotientEquiv hξ₀).toRingHom =
      Ideal.Quotient.mk (span {ξ}) :=
  RingHom.ext (hξ.fontaineTheta_wittPreTiltQuotientEquiv hξ₀)

theorem ker_fontaineTheta_quotient (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})]
    [IsAdicComplete (span {(p : WittVector p S ⧸ span {ξ})}) (WittVector p S ⧸ span {ξ})] :
    RingHom.ker (WittVector.fontaineTheta (WittVector p S ⧸ span {ξ}) p) =
      span {hξ.wittPreTiltQuotientEquiv hξ₀ ξ} := by
  ext y
  rw [RingHom.mem_ker, mem_span_singleton]
  let e := hξ.wittPreTiltQuotientEquiv hξ₀
  have hy : WittVector.fontaineTheta (WittVector p S ⧸ span {ξ}) p y =
      Ideal.Quotient.mk (span {ξ}) (e.symm y) := by
    rw [← hξ.fontaineTheta_wittPreTiltQuotientEquiv hξ₀ (e.symm y), e.apply_symm_apply]
  rw [hy, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨e c, e.symm.injective (by
      rw [map_mul, e.symm_apply_apply, e.symm_apply_apply]; exact hc)⟩,
    fun ⟨c, hc⟩ ↦ ⟨e.symm c, by
      have hc' := congrArg e.symm hc
      rwa [map_mul, e.symm_apply_apply] at hc'⟩⟩

theorem isIntegralPerfectoid_quotient (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S] :
    TauCeti.Perfectoid.IsIntegralPerfectoid p (WittVector p S ⧸ span {ξ}) := by
  let a : S := (_root_.frobeniusEquiv S p).symm (ξ.coeff 0)
  have hap : a ^ p = ξ.coeff 0 := frobeniusEquiv_symm_pow_p S p (ξ.coeff 0)
  have ha_rad : a ∈ (span {ϖ}).radical := by
    obtain ⟨m, hm⟩ := hξ₀
    exact ⟨p * m, by rw [pow_mul, hap]; exact hm⟩
  have : IsAdicComplete (span {a}) S := IsAdicComplete.span_singleton_of_mem_radical ha_rad
  let πA : WittVector p S ⧸ span {ξ} := Ideal.Quotient.mk (span {ξ}) (teichmuller p a)
  have ha_mem : ξ.coeff 0 ∈ (span {a}).radical :=
    ⟨1, by
      rw [pow_one, ← hap]
      exact (span {a}).pow_mem_of_mem (mem_span_singleton_self a) p (Fact.out : p.Prime).pos⟩
  have hπA_comp : IsAdicComplete (span {πA}) (WittVector p S ⧸ span {ξ}) :=
    hξ.isAdicComplete_quotient ha_mem
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hξ
  have hπA_dvd : πA ^ p ∣ (p : WittVector p S ⧸ span {ξ}) := by
    refine ⟨-Ideal.Quotient.mk (span {ξ}) (↑u⁻¹ : WittVector p S), ?_⟩
    have hq : Ideal.Quotient.mk (span {ξ}) (teichmuller p (ξ.coeff 0)) +
        (p : WittVector p S ⧸ span {ξ}) * Ideal.Quotient.mk (span {ξ}) (u : WittVector p S) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (span {ξ})), ← map_mul, ← map_add, ← hu,
        Ideal.Quotient.mk_singleton_self]
    have hu' : Ideal.Quotient.mk (span {ξ}) (u : WittVector p S) *
        Ideal.Quotient.mk (span {ξ}) (↑u⁻¹ : WittVector p S) = 1 := by
      rw [← map_mul, u.mul_inv, map_one]
    have hπp : πA ^ p = Ideal.Quotient.mk (span {ξ}) (teichmuller p (ξ.coeff 0)) := by
      rw [← map_pow, ← map_pow, hap]
    rw [hπp]
    linear_combination hq * Ideal.Quotient.mk (span {ξ}) (↑u⁻¹ : WittVector p S) -
      (p : WittVector p S ⧸ span {ξ}) * hu'
  refine {
    exists_adic_element := ⟨πA, hπA_dvd, hπA_comp⟩
    frobenius_surjective := fun z ↦ ?_
    theta_kernel_principal := fun hpA hcA ↦ ?_
  }
  · obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (hξ.modPQuotientEquiv z)
    let r : S := (_root_.frobeniusEquiv S p).symm s
    refine ⟨hξ.modPQuotientEquiv.symm (Ideal.Quotient.mk (span {ξ.coeff 0}) r), ?_⟩
    dsimp only
    rw [← map_pow, ← map_pow, frobeniusEquiv_symm_pow_p, hs, hξ.modPQuotientEquiv.symm_apply_apply]
  · let : Fact (¬IsUnit (p : WittVector p S ⧸ span {ξ})) := ⟨hpA⟩
    let := hcA
    exact ⟨⟨hξ.wittPreTiltQuotientEquiv hξ₀ ξ, hξ.ker_fontaineTheta_quotient hξ₀⟩⟩

end WittVector.IsDistinguished

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

section Converse

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [IsIntegralPerfectoid p B]
  [Fact ¬IsUnit (p : B)]

noncomputable def quotientKerFontaineThetaEquiv :
    WittVector p (PreTilt B p) ⧸ RingHom.ker (WittVector.fontaineTheta B p) ≃+* B :=
  RingHom.quotientKerEquivOfSurjective (surjective_fontaineTheta (p := p) (A := B))

theorem quotientKerFontaineThetaEquiv_def :
    quotientKerFontaineThetaEquiv (p := p) (B := B) =
      RingHom.quotientKerEquivOfSurjective (surjective_fontaineTheta (p := p) (A := B)) := by rfl

@[simp]
theorem quotientKerFontaineThetaEquiv_mk (w : WittVector p (PreTilt B p)) :
    quotientKerFontaineThetaEquiv (p := p) (B := B)
        (Ideal.Quotient.mk (RingHom.ker (WittVector.fontaineTheta B p)) w) =
      WittVector.fontaineTheta B p w := by rfl

theorem isAdicComplete_preTilt_of_ker_fontaineTheta_eq_span {η : WittVector p (PreTilt B p)}
    (hη : RingHom.ker (WittVector.fontaineTheta B p) = span {η}) :
    IsAdicComplete (span {η.coeff 0}) (PreTilt B p) := by
  have hθ0 : WittVector.fontaineTheta B p η = 0 :=
    RingHom.mem_ker.mp (hη ▸ mem_span_singleton_self η)
  refine PreTilt.isAdicComplete_of_coeff_zero_eq_zero ?_
  rw [← WittVector.mk_fontaineTheta, hθ0, map_zero]

noncomputable def quotientSpanFontaineThetaEquiv {η : WittVector p (PreTilt B p)}
    (hη : RingHom.ker (WittVector.fontaineTheta B p) = span {η}) :
    WittVector p (PreTilt B p) ⧸ span {η} ≃+* B :=
  (quotEquivOfEq hη.symm).trans (quotientKerFontaineThetaEquiv (p := p) (B := B))

theorem quotientSpanFontaineThetaEquiv_def {η : WittVector p (PreTilt B p)}
    (hη : RingHom.ker (WittVector.fontaineTheta B p) = span {η}) :
    quotientSpanFontaineThetaEquiv hη =
      (quotEquivOfEq hη.symm).trans (quotientKerFontaineThetaEquiv (p := p) (B := B)) := by rfl

@[simp]
theorem quotientSpanFontaineThetaEquiv_mk {η : WittVector p (PreTilt B p)}
    (hη : RingHom.ker (WittVector.fontaineTheta B p) = span {η})
    (w : WittVector p (PreTilt B p)) :
    quotientSpanFontaineThetaEquiv hη (Ideal.Quotient.mk (span {η}) w) =
      WittVector.fontaineTheta B p w := by
  rw [quotientSpanFontaineThetaEquiv_def, RingEquiv.trans_apply, quotEquivOfEq_mk,
    quotientKerFontaineThetaEquiv_mk]

theorem untilt_converse_of_ker_fontaineTheta_eq_span {η : WittVector p (PreTilt B p)}
    (hη : RingHom.ker (WittVector.fontaineTheta B p) = span {η}) :
    IsAdicComplete (span {η.coeff 0}) (PreTilt B p) ∧
      η.IsDistinguished ∧
      ∃ e : WittVector p (PreTilt B p) ⧸ span {η} ≃+* B,
        ∀ w, e (Ideal.Quotient.mk (span {η}) w) = WittVector.fontaineTheta B p w :=
  ⟨isAdicComplete_preTilt_of_ker_fontaineTheta_eq_span hη,
    isDistinguished_of_ker_fontaineTheta_eq_span hη,
    quotientSpanFontaineThetaEquiv hη, quotientSpanFontaineThetaEquiv_mk hη⟩

end Converse

end TauCeti.Perfectoid.IsIntegralPerfectoid
end

section
-- prelim
universe u
namespace DirectSummand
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

end DirectSummand
end

section
-- regularity
open Ideal MvPolynomial
open scoped nonZeroDivisors

universe u

namespace DirectSummand

section AndreLemmaMain

variable {p : ℕ} [Fact p.Prime]

lemma isSMulRegular_coeff_zero_of_ker_fontaineTheta {A : Type u} [CommRing A]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]
    (hAp : IsSMulRegular A (p : A)) {ξ : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A p) = Ideal.span {ξ}) :
    IsSMulRegular (PreTilt A p) (ξ.coeff 0) := by
  let S₀ := PreTilt A p
  have hξ_dist : ξ.IsDistinguished :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hξ
  obtain ⟨u, hu⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ_dist
  have hθξ : WittVector.fontaineTheta A p ξ = 0 :=
    RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)
  have hξ₀_untilt : (ξ.coeff 0).untilt =
      -(WittVector.fontaineTheta A p (u : WittVector p S₀)) * (p : A) := by
    have h1 := congrArg (WittVector.fontaineTheta A p) hu
    rw [hθξ, map_add, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast] at h1
    linear_combination -h1
  have huA : IsUnit (-(WittVector.fontaineTheta A p (u : WittVector p S₀))) :=
    (u.isUnit.map (WittVector.fontaineTheta A p)).neg
  intro x y hxy
  have h0 : ξ.coeff 0 * (x - y) = 0 := by
    rw [mul_sub, sub_eq_zero]
    simpa only [smul_eq_mul] using hxy
  suffices x - y = 0 from sub_eq_zero.mp this
  let s : S₀ := x - y
  have hiter : ∀ n : ℕ, ξ.coeff 0 * ((_root_.frobeniusEquiv S₀ p).symm^[n] s) = 0 := by
    intro n
    induction n with
    | zero => simpa only [Function.iterate_zero_apply] using h0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set t : S₀ :=
        (_root_.frobeniusEquiv S₀ p).symm ((_root_.frobeniusEquiv S₀ p).symm^[n] s)
      have htp : t ^ p = (_root_.frobeniusEquiv S₀ p).symm^[n] s :=
        frobeniusEquiv_symm_pow_p S₀ p _
      have hpow : (ξ.coeff 0 * t) ^ p = 0 := by
        rw [mul_pow, htp]
        have hpos : 1 ≤ p := (Fact.out : p.Prime).pos
        have hξp : ξ.coeff 0 ^ p = ξ.coeff 0 ^ (p - 1) * ξ.coeff 0 := by
          rw [← pow_succ, Nat.sub_add_cancel hpos]
        rw [hξp, mul_assoc, ih, mul_zero]
      exact injective_frobenius S₀ p (by rw [frobenius_def, frobenius_def, hpow,
        zero_pow (Fact.out : p.Prime).ne_zero])
  have huntilt_zero : (0 : S₀).untilt = 0 := by
    rw [← WittVector.fontaineTheta_teichmuller, WittVector.teichmuller_zero, map_zero]
  apply PreTilt.ext; intro n
  have huntilt0 : ((_root_.frobeniusEquiv S₀ p).symm^[n] s).untilt = 0 := by
    have hmul : (ξ.coeff 0).untilt * ((_root_.frobeniusEquiv S₀ p).symm^[n] s).untilt = 0 := by
      rw [← map_mul, hiter n, huntilt_zero]
    rw [hξ₀_untilt, mul_assoc] at hmul
    have hp0 : (p : A) * ((_root_.frobeniusEquiv S₀ p).symm^[n] s).untilt = 0 :=
      huA.mul_right_eq_zero.mp hmul
    exact hAp (by simpa only [smul_eq_mul, mul_zero] using hp0)
  have hcoeff : PreTilt.coeff n s = Ideal.Quotient.mk (Ideal.span {(p : A)})
      ((_root_.frobeniusEquiv S₀ p).symm^[n] s).untilt := by
    have h1 : PreTilt.coeff 0 ((_root_.frobeniusEquiv S₀ p).symm^[n] s) =
        Ideal.Quotient.mk (Ideal.span {(p : A)})
          ((_root_.frobeniusEquiv S₀ p).symm^[n] s).untilt :=
      (PreTilt.mk_untilt_eq_coeff_zero _).symm
    rw [← h1]
    exact (PreTilt.coeff_zero_iterate_frobeniusEquiv_symm s n).symm
  change PreTilt.coeff n s = PreTilt.coeff n 0
  rw [hcoeff, huntilt0, map_zero, map_zero]

lemma faithfullyFlat_of_ringEquiv {R R' S S' : Type u} [CommRing R] [CommRing R']
    [CommRing S] [CommRing S'] [Algebra R S] [Algebra R' S']
    (eR : R ≃+* R') (eS : S ≃+* S')
    (hcomm : ∀ r : R, eS (algebraMap R S r) = algebraMap R' S' (eR r))
    (hff : Module.FaithfullyFlat R S) :
    Module.FaithfullyFlat R' S' := by
  let _ : Algebra R S' := (eS.toRingHom.comp (algebraMap R S)).toAlgebra
  have hflat_R : Module.Flat R S' := by
    let eLin : S ≃ₗ[R] S' :=
      { eS with
        map_smul' := fun r s ↦ by
          rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
          exact map_mul eS _ _ }
    exact Module.Flat.of_linearEquiv eLin.symm
  have hflat_R' : Module.Flat R' S' := by
    refine Module.Flat.of_forall_isTrivialRelation fun {l} r x hrx ↦ ?_
    have hrx' : ∑ i : Fin l, (eR.symm (r i)) • x i = 0 := by
      have hsmul : ∀ i, (eR.symm (r i)) • x i = r i • x i := fun i ↦ by
        rw [Algebra.smul_def, Algebra.smul_def]
        congr 1
        change eS (algebraMap R S (eR.symm (r i))) = algebraMap R' S' (r i)
        rw [hcomm, eR.apply_symm_apply]
      simpa only [hsmul] using hrx
    obtain ⟨m, a, z, hxz, hraz⟩ := (Module.Flat.iff_forall_isTrivialRelation.mp hflat_R) hrx'
    refine ⟨m, fun i j ↦ eR (a i j), z, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hxz i]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def]
      congr 1
      change eS (algebraMap R S (a i j)) = algebraMap R' S' (eR (a i j))
      exact hcomm (a i j)
    · apply eR.symm.injective
      rw [map_sum, map_zero]
      simpa only [map_mul, eR.symm_apply_apply] using hraz j
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal R' S').mpr
    ⟨hflat_R', fun I' hI' hI'T ↦ ?_⟩
  let I : Ideal R := I'.map eR.symm.toRingHom
  have hI_ne : I ≠ ⊤ := fun htop ↦ hI' <| by
    rw [Ideal.eq_top_iff_one] at htop ⊢
    obtain ⟨x, hxI', hx1⟩ := (Ideal.mem_map_iff_of_surjective _ eR.symm.surjective).mp htop
    have hx1' : x = 1 := eR.symm.injective (hx1.trans (map_one eR.symm).symm)
    rwa [← hx1']
  have h1' : (1 : S') ∈ I' • (⊤ : Submodule R' S') := by rw [hI'T]; trivial
  have h1S : (1 : S) ∈ I • (⊤ : Submodule R S) := by
    have hmap : eS.symm 1 ∈ I • (⊤ : Submodule R S) := by
      refine Submodule.smul_induction_on (p := fun z ↦ eS.symm z ∈ I • (⊤ : Submodule R S))
        h1' (fun r' hr' z _ ↦ ?_)
        (fun z₁ z₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      have hcomm_symm : eS.symm (algebraMap R' S' r') = algebraMap R S (eR.symm r') := by
        apply eS.injective
        rw [eS.apply_symm_apply, hcomm, eR.apply_symm_apply]
      rw [Algebra.smul_def r' z, map_mul, hcomm_symm, ← Algebra.smul_def (eR.symm r') (eS.symm z)]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr') trivial
    simpa only [map_one] using hmap
  have hIT : I • (⊤ : Submodule R S) = ⊤ := by
    rw [eq_top_iff]
    intro s _
    have hmul : ∀ w ∈ I • (⊤ : Submodule R S), s * w ∈ I • (⊤ : Submodule R S) := by
      intro w hw
      refine Submodule.smul_induction_on hw (fun r hr u _ ↦ ?_)
        (fun w₁ w₂ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      rw [Algebra.smul_def r u, mul_left_comm, ← Algebra.smul_def r (s * u)]
      exact Submodule.smul_mem_smul hr trivial
    simpa only [mul_one] using hmul 1 h1S
  exact ((Module.FaithfullyFlat.iff_flat_and_proper_ideal R S).mp hff).2 I hI_ne hIT

end AndreLemmaMain
end DirectSummand
end

section
-- flatness
open Ideal MvPolynomial
open scoped TensorProduct

universe u

namespace DirectSummand
section LiftFaithfullyFlat

variable {p : ℕ} [Fact p.Prime]

private lemma tensorQuotMod_bijective {R R' T T' : Type u}
    [CommRing R] [CommRing R'] [CommRing T] [CommRing T']
    [Algebra R R'] [Algebra R T] [Algebra T T'] [Algebra R' T'] [Algebra R T']
    [IsScalarTower R R' T'] [IsScalarTower R T T']
    (hqR : Function.Surjective (algebraMap R R'))
    (hqT : Function.Surjective (algebraMap T T'))
    (hkerT : RingHom.ker (algebraMap T T') = (RingHom.ker (algebraMap R R')).map (algebraMap R T))
    (M : Type u) [AddCommGroup M] [Module R M] [Module R' M] [IsScalarTower R R' M] :
    let fwd : M ⊗[R] T →ₗ[R] M ⊗[R'] T' :=
      TensorProduct.lift
        { toFun := fun m ↦
            { toFun := fun t ↦ m ⊗ₜ[R'] algebraMap T T' t
              map_add' := fun t₁ t₂ ↦ by rw [map_add, TensorProduct.tmul_add]
              map_smul' := fun r t ↦ by
                dsimp only [RingHom.id_apply]
                rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R T T',
                  IsScalarTower.algebraMap_apply R R' T', ← Algebra.smul_def,
                  TensorProduct.tmul_smul, TensorProduct.smul_tmul',
                  IsScalarTower.algebraMap_smul, ← TensorProduct.smul_tmul'] }
          map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t ↦ TensorProduct.add_tmul m₁ m₂ _
          map_smul' := fun r m ↦ LinearMap.ext fun t ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              TensorProduct.smul_tmul'] }
    Function.Bijective fwd := by
  dsimp only
  let fwd : M ⊗[R] T →ₗ[R] M ⊗[R'] T' :=
    TensorProduct.lift
      { toFun := fun m ↦
          { toFun := fun t ↦ m ⊗ₜ[R'] algebraMap T T' t
            map_add' := fun t₁ t₂ ↦ by rw [map_add, TensorProduct.tmul_add]
            map_smul' := fun r t ↦ by
              dsimp only [RingHom.id_apply]
              rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R T T',
                IsScalarTower.algebraMap_apply R R' T', ← Algebra.smul_def,
                TensorProduct.tmul_smul, TensorProduct.smul_tmul',
                IsScalarTower.algebraMap_smul, ← TensorProduct.smul_tmul'] }
        map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t ↦ TensorProduct.add_tmul m₁ m₂ _
        map_smul' := fun r m ↦ LinearMap.ext fun t ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            TensorProduct.smul_tmul'] }

  let instModR' : Module R' (M ⊗[R] T) := TensorProduct.leftModule
  have hkill : ∀ (m : M) (x : T), x ∈ RingHom.ker (algebraMap T T') →
      ∀ y : T, m ⊗ₜ[R] (y * x) = 0 := by
    intro m x hx
    rw [hkerT] at hx
    refine Submodule.span_induction (p := fun z _ ↦ ∀ y : T, m ⊗ₜ[R] (y * z) = 0)
      ?_ (fun y ↦ by rw [mul_zero, TensorProduct.tmul_zero])
      (fun a b _ _ ha hb y ↦ by rw [mul_add, TensorProduct.tmul_add, ha y, hb y, add_zero])
      (fun a b _ hb y ↦ by rw [smul_eq_mul, ← mul_assoc]; exact hb (y * a)) hx
    rintro _ ⟨r, hr, rfl⟩ y
    change algebraMap R R' r = 0 at hr
    rw [mul_comm y (algebraMap R T r), ← Algebra.smul_def, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', ← IsScalarTower.algebraMap_smul R' r m, hr, zero_smul,
      TensorProduct.zero_tmul]
  have hwell : ∀ (m : M) (t₁ t₂ : T), algebraMap T T' t₁ = algebraMap T T' t₂ →
      m ⊗ₜ[R] t₁ = m ⊗ₜ[R] t₂ := by
    intro m t₁ t₂ h12
    have hdiff : t₁ - t₂ ∈ RingHom.ker (algebraMap T T') := by
      rw [RingHom.mem_ker, map_sub, h12, sub_self]
    have h0 := hkill m (t₁ - t₂) hdiff 1
    rw [one_mul, TensorProduct.tmul_sub, sub_eq_zero] at h0
    exact h0
  let liftT (t' : T') : T := Classical.choose (hqT t')
  have hliftT (t' : T') : algebraMap T T' (liftT t') = t' := Classical.choose_spec (hqT t')
  let bwd : M ⊗[R'] T' →ₗ[R'] M ⊗[R] T :=
    TensorProduct.lift
      { toFun := fun m ↦
          { toFun := fun t' ↦ m ⊗ₜ[R] liftT t'
            map_add' := fun t₁' t₂' ↦ by
              rw [← TensorProduct.tmul_add]
              exact hwell m _ _ (by rw [map_add, hliftT, hliftT, hliftT])
            map_smul' := fun r' t' ↦ by
              obtain ⟨r, rfl⟩ := hqR r'
              have h1 : m ⊗ₜ[R] liftT (algebraMap R R' r • t') = m ⊗ₜ[R] (r • liftT t') :=
                hwell m _ _ (by
                  rw [hliftT, Algebra.smul_def, Algebra.smul_def, map_mul,
                    ← IsScalarTower.algebraMap_apply R T T',
                    IsScalarTower.algebraMap_apply R R' T', hliftT])
              rw [h1, TensorProduct.tmul_smul]
              change (r • m) ⊗ₜ[R] liftT t' = (algebraMap R R' r • m) ⊗ₜ[R] liftT t'
              rw [IsScalarTower.algebraMap_smul] }
        map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t' ↦ TensorProduct.add_tmul m₁ m₂ _
        map_smul' := fun r' m ↦ LinearMap.ext fun t' ↦ by
          change (r' • m) ⊗ₜ[R] liftT t' = r' • (m ⊗ₜ[R] liftT t')
          rfl }
  refine Function.bijective_iff_has_inverse.mpr ⟨bwd, fun x ↦ ?_, fun y ↦ ?_⟩
  · induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul m t =>
      change m ⊗ₜ[R] liftT (algebraMap T T' t) = m ⊗ₜ[R] t
      exact hwell m _ _ (hliftT _)
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  · induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul m t' =>
      change m ⊗ₜ[R'] algebraMap T T' (liftT t') = m ⊗ₜ[R'] t'
      rw [hliftT]
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

lemma flat_mod_pow_of_flat_mod_one {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A A']
    {t : A} (hAt : IsSMulRegular A t) (hA't : IsSMulRegular A' (algebraMap A A' t))
    (hflat1 : Module.Flat (A ⧸ Ideal.span {t})
      (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) :
    ∀ N : ℕ, Module.Flat (A ⧸ Ideal.span {t ^ N})
      (A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) := by
  intro N
  induction N with
  | zero =>
    have h1 : Ideal.span {t ^ 0} = (⊤ : Ideal A) := by
      rw [pow_zero, Ideal.span_singleton_one]
    have : Subsingleton (A ⧸ Ideal.span {t ^ 0}) := Ideal.Quotient.subsingleton_iff.mpr h1
    exact Module.Flat.iff_rTensor_injective'.mpr fun I ↦
      have : Subsingleton (I ⊗[A ⧸ Ideal.span {t ^ 0}]
          (A' ⧸ (Ideal.span {t ^ 0}).map (algebraMap A A'))) :=
        Module.subsingleton (A ⧸ Ideal.span {t ^ 0}) _
      Function.injective_of_subsingleton _
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [show (0 : ℕ) + 1 = 1 from rfl, pow_one]
      exact hflat1

    let R := A ⧸ Ideal.span {t ^ (k + 1)}
    let R' := A ⧸ Ideal.span {t ^ k}
    let R₀ := A ⧸ Ideal.span {t}
    let T := A' ⧸ (Ideal.span {t ^ (k + 1)}).map (algebraMap A A')
    let T' := A' ⧸ (Ideal.span {t ^ k}).map (algebraMap A A')
    let T₀ := A' ⧸ (Ideal.span {t}).map (algebraMap A A')
    have hmap_span (m : ℕ) : (Ideal.span {t ^ m}).map (algebraMap A A') =
        Ideal.span {algebraMap A A' t ^ m} := by
      rw [Ideal.map_span, Set.image_singleton, map_pow]
    have hmap_span1 : (Ideal.span {t}).map (algebraMap A A') = Ideal.span {algebraMap A A' t} := by
      rw [Ideal.map_span, Set.image_singleton]
    let qR : R →+* R' := Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t (Nat.le_succ k)))
    let qR₀ : R →+* R₀ := Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self t (Nat.succ_ne_zero k)))
    let qT : T →+* T' := Ideal.Quotient.factor
      (Ideal.map_mono (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t (Nat.le_succ k))))
    let qT₀ : T →+* T₀ := Ideal.Quotient.factor
      (Ideal.map_mono
        (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self t (Nat.succ_ne_zero k))))
    let _ : Algebra R R' := qR.toAlgebra
    let _ : Algebra R R₀ := qR₀.toAlgebra
    let _ : Algebra T T' := qT.toAlgebra
    let _ : Algebra T T₀ := qT₀.toAlgebra
    let _ : Algebra R T' := (qT.comp (algebraMap R T)).toAlgebra
    let _ : Algebra R T₀ := (qT₀.comp (algebraMap R T)).toAlgebra
    have _ : IsScalarTower R R' T' := IsScalarTower.of_algebraMap_eq fun r ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r; rfl
    have _ : IsScalarTower R R₀ T₀ := IsScalarTower.of_algebraMap_eq fun r ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r; rfl
    have _ : IsScalarTower R T T' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower R T T₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

    let mR : R₀ →ₗ[R] R :=
      { toFun := Quotient.lift
          (fun a : A ↦ Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k * a))
          fun a b hab ↦ by
            have hsub : a - b ∈ Ideal.span {t} := (Ideal.span {t}).quotientRel_def.mp hab
            obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hsub
            apply Ideal.Quotient.eq.mpr
            rw [← mul_sub, hc, ← mul_assoc, ← pow_succ]
            exact Ideal.mul_mem_right c _ (Ideal.subset_span rfl)
        map_add' := fun x y ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk _ (t ^ k * (a + b)) =
            Ideal.Quotient.mk _ (t ^ k * a) + Ideal.Quotient.mk _ (t ^ k * b)
          rw [mul_add, map_add]
        map_smul' := fun r x ↦ by
          obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk _ (t ^ k * (c * a)) =
            Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ (t ^ k * a)
          rw [← map_mul]; congr 1; ring }
    have hmR_inj : Function.Injective mR := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k * a) =
        Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k * b) at hxy
      rw [← sub_eq_zero, ← map_sub, ← mul_sub, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton] at hxy
      obtain ⟨c, hc⟩ := hxy
      rw [pow_succ, mul_assoc] at hc
      have hab : a - b = t * c := hAt.pow k (by simpa only [smul_eq_mul] using hc)
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c, hab⟩)
    let mT : T₀ →ₗ[R] T :=
      { toFun := Quotient.lift (fun a : A' ↦ Ideal.Quotient.mk _ (algebraMap A A' t ^ k * a))
          fun a b hab ↦ by
            have hsub : a - b ∈ Ideal.span {algebraMap A A' t} := by
              rw [← hmap_span1]
              exact ((Ideal.span {t}).map (algebraMap A A')).quotientRel_def.mp hab
            obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hsub
            apply Ideal.Quotient.eq.mpr
            rw [hmap_span, ← mul_sub, hc, ← mul_assoc, ← pow_succ]
            exact Ideal.mul_mem_right c _ (Ideal.subset_span rfl)
        map_add' := fun x y ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * (a + b)) =
            Ideal.Quotient.mk _ (algebraMap A A' t ^ k * a) +
            Ideal.Quotient.mk _ (algebraMap A A' t ^ k * b)
          rw [mul_add, map_add]
        map_smul' := fun r x ↦ by
          obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          dsimp only [RingHom.id_apply]
          rw [Algebra.smul_def, Algebra.smul_def]
          change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * (algebraMap A A' c * a)) =
            Ideal.Quotient.mk _ (algebraMap A A' c) *
              Ideal.Quotient.mk _ (algebraMap A A' t ^ k * a)
          rw [← map_mul]; congr 1; ring }
    have hmT_inj : Function.Injective mT := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * a) =
        Ideal.Quotient.mk _ (algebraMap A A' t ^ k * b) at hxy
      rw [← sub_eq_zero, ← map_sub, ← mul_sub, Ideal.Quotient.eq_zero_iff_mem, hmap_span,
        Ideal.mem_span_singleton] at hxy
      obtain ⟨c, hc⟩ := hxy
      rw [pow_succ, mul_assoc] at hc
      have hab : a - b = algebraMap A A' t * c := hA't.pow k (by simpa only [smul_eq_mul] using hc)
      exact Ideal.Quotient.eq.mpr (by rw [hmap_span1]; exact Ideal.mem_span_singleton.mpr ⟨c, hab⟩)

    have hker_qT : RingHom.ker (algebraMap T T') =
        (RingHom.ker (algebraMap R R')).map (algebraMap R T) := by
      apply le_antisymm
      · intro x hx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [RingHom.mem_ker] at hx
        change Ideal.Quotient.mk _ a = 0 at hx
        rw [Ideal.Quotient.eq_zero_iff_mem, hmap_span, Ideal.mem_span_singleton] at hx
        obtain ⟨c, rfl⟩ := hx
        have htk : Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k) ∈
            RingHom.ker (algebraMap R R') := by
          rw [RingHom.mem_ker]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        have hmem := Ideal.mem_map_of_mem (algebraMap R T) htk
        have heq : Ideal.Quotient.mk _ (algebraMap A A' t ^ k * c) =
            Ideal.Quotient.mk _ c * algebraMap R T (Ideal.Quotient.mk _ (t ^ k)) := by
          change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * c) =
            Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ (algebraMap A A' (t ^ k))
          rw [map_pow, ← map_mul, mul_comm]
        rw [heq]
        exact Ideal.mul_mem_left _ _ hmem
      · rw [Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap, RingHom.mem_ker, ← IsScalarTower.algebraMap_apply R T T',
          IsScalarTower.algebraMap_apply R R' T', RingHom.mem_ker.mp hr, map_zero]
    have hker_qT₀ : RingHom.ker (algebraMap T T₀) =
        (RingHom.ker (algebraMap R R₀)).map (algebraMap R T) := by
      apply le_antisymm
      · intro x hx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [RingHom.mem_ker] at hx
        change Ideal.Quotient.mk _ a = 0 at hx
        rw [Ideal.Quotient.eq_zero_iff_mem, hmap_span1, Ideal.mem_span_singleton] at hx
        obtain ⟨c, rfl⟩ := hx
        have ht1 : Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) t ∈
            RingHom.ker (algebraMap R R₀) := by
          rw [RingHom.mem_ker]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        have hmem := Ideal.mem_map_of_mem (algebraMap R T) ht1
        have heq : Ideal.Quotient.mk _ (algebraMap A A' t * c) =
            Ideal.Quotient.mk _ c * algebraMap R T (Ideal.Quotient.mk _ t) := by
          change Ideal.Quotient.mk _ (algebraMap A A' t * c) =
            Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ (algebraMap A A' t)
          rw [← map_mul, mul_comm]
        rw [heq]
        exact Ideal.mul_mem_left _ _ hmem
      · rw [Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap, RingHom.mem_ker, ← IsScalarTower.algebraMap_apply R T T₀,
          IsScalarTower.algebraMap_apply R R₀ T₀, RingHom.mem_ker.mp hr, map_zero]
    have hqR_surj : Function.Surjective (algebraMap R R') := Ideal.Quotient.factor_surjective _
    have hqR₀_surj : Function.Surjective (algebraMap R R₀) := Ideal.Quotient.factor_surjective _
    have hqT_surj : Function.Surjective (algebraMap T T') := Ideal.Quotient.factor_surjective _
    have hqT₀_surj : Function.Surjective (algebraMap T T₀) := Ideal.Quotient.factor_surjective _

    refine Module.Flat.iff_rTensor_injective'.mpr fun I ↦ ?_

    let I' : Ideal R' := I.map qR
    let J : Ideal R₀ :=
      { carrier := { a : R₀ | mR a ∈ I }
        add_mem' := fun ha hb ↦ by change mR _ ∈ I; rw [map_add]; exact I.add_mem ha hb
        zero_mem' := by change mR 0 ∈ I; rw [map_zero]; exact I.zero_mem
        smul_mem' := fun r₀ a ha ↦ by
          obtain ⟨r, rfl⟩ := hqR₀_surj r₀
          change mR _ ∈ I
          rw [IsScalarTower.algebraMap_smul, map_smul]
          exact I.smul_mem r ha }
    let f : J →ₗ[R] I :=
      { toFun := fun a ↦ ⟨mR a.1, a.2⟩
        map_add' := fun a b ↦ Subtype.ext (map_add mR a.1 b.1)
        map_smul' := fun r a ↦ Subtype.ext (map_smul mR r a.1) }
    let g : I →ₗ[R] I' :=
      { toFun := fun x ↦ ⟨qR x.1, Ideal.mem_map_of_mem qR x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add qR x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (by
          change qR (r * x.1) = qR r * qR x.1; rw [map_mul]) }
    have hg_surj : Function.Surjective g := by
      intro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective qR hqR_surj).mp hy
      exact ⟨⟨x, hx⟩, rfl⟩
    have hfg_exact : Function.Exact f g := by
      intro ⟨x, hx⟩
      constructor
      · intro hgx
        have hq0 : qR x = 0 := congrArg Subtype.val hgx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) a = 0 at hq0
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
        exact ⟨⟨Ideal.Quotient.mk (Ideal.span {t}) b, hx⟩, Subtype.ext rfl⟩
      · rintro ⟨⟨a, ha⟩, heq⟩
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
        have hx_eq : x = Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k * b) :=
          (congrArg Subtype.val heq).symm
        apply Subtype.ext
        change qR x = 0
        rw [hx_eq]
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) (t ^ k * b) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right b _ (Ideal.subset_span rfl))
    have htexact : Function.Exact (f.rTensor T) (g.rTensor T) :=
      rTensor_exact T hfg_exact hg_surj

    let φ : I ⊗[R] T →ₗ[R] T := (TensorProduct.lid R T).toLinearMap.comp (I.subtype.rTensor T)
    let ψJ : J ⊗[R] T →ₗ[R] J ⊗[R₀] T₀ :=
      TensorProduct.lift
        { toFun := fun a ↦
            { toFun := fun t ↦ a ⊗ₜ[R₀] algebraMap T T₀ t
              map_add' := fun t₁ t₂ ↦ by rw [map_add, TensorProduct.tmul_add]
              map_smul' := fun r t ↦ by
                simp only [RingHom.id_apply]
                rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R T T₀,
                  IsScalarTower.algebraMap_apply R R₀ T₀, ← Algebra.smul_def,
                  TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul] }
          map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t ↦ TensorProduct.add_tmul m₁ m₂ _
          map_smul' := fun r m ↦ LinearMap.ext fun t ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              TensorProduct.smul_tmul'] }
    let ψI' : I' ⊗[R] T →ₗ[R] I' ⊗[R'] T' :=
      TensorProduct.lift
        { toFun := fun a ↦
            { toFun := fun t ↦ a ⊗ₜ[R'] algebraMap T T' t
              map_add' := fun t₁ t₂ ↦ by rw [map_add, TensorProduct.tmul_add]
              map_smul' := fun r t ↦ by
                simp only [RingHom.id_apply]
                rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R T T',
                  IsScalarTower.algebraMap_apply R R' T', ← Algebra.smul_def,
                  TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul] }
          map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t ↦ TensorProduct.add_tmul m₁ m₂ _
          map_smul' := fun r m ↦ LinearMap.ext fun t ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              TensorProduct.smul_tmul'] }
    let α : J ⊗[R] T →ₗ[R] T₀ :=
      (((TensorProduct.lid R₀ T₀).toLinearMap.comp (J.subtype.rTensor T₀)).restrictScalars R).comp
        ψJ
    let β : I' ⊗[R] T →ₗ[R] T' :=
      (((TensorProduct.lid R' T').toLinearMap.comp (I'.subtype.rTensor T')).restrictScalars R).comp
        ψI'
    have hα_inj : Function.Injective α := by
      have hψJ := (tensorQuotMod_bijective hqR₀_surj hqT₀_surj hker_qT₀ J).1
      have hflat0 := (Module.Flat.iff_rTensor_injective'.mp hflat1) J
      exact ((TensorProduct.lid R₀ T₀).injective.comp hflat0).comp hψJ
    have hβ_inj : Function.Injective β := by
      have hψI' := (tensorQuotMod_bijective hqR_surj hqT_surj hker_qT I').1
      have hflatk := (Module.Flat.iff_rTensor_injective'.mp ih) I'
      exact ((TensorProduct.lid R' T').injective.comp hflatk).comp hψI'

    have hsq1 : ∀ y : J ⊗[R] T, mT (α y) = φ (f.rTensor T y) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a x =>
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a.1
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
        have ha : a.1 = Ideal.Quotient.mk (Ideal.span {t}) b := hb.symm
        change mT (a.1 • algebraMap T T₀ (Ideal.Quotient.mk _ c)) =
          mR a.1 • Ideal.Quotient.mk _ c
        rw [ha, Algebra.smul_def, Algebra.smul_def]
        change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * (algebraMap A A' b * c)) =
          Ideal.Quotient.mk _ (algebraMap A A' (t ^ k * b)) * Ideal.Quotient.mk _ c
        rw [← map_mul]
        congr 1
        rw [map_mul, map_pow, mul_assoc]
      | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
    have hsq2 : ∀ z : I ⊗[R] T, qT (φ z) = β (g.rTensor T z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a x =>
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a.1
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
        have ha : a.1 = Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) b := hb.symm
        change qT (a.1 • Ideal.Quotient.mk _ c) =
          qR a.1 • qT (Ideal.Quotient.mk _ c)
        rw [ha, Algebra.smul_def, Algebra.smul_def]
        change qT (Ideal.Quotient.mk _ (algebraMap A A' b) * Ideal.Quotient.mk _ c) =
          Ideal.Quotient.mk _ (algebraMap A A' b) * Ideal.Quotient.mk _ c
        rw [map_mul]; rfl
      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]

    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      have hβ0 : β (g.rTensor T z) = 0 := by rw [← hsq2, hz, map_zero]
      have hg0 : g.rTensor T z = 0 := hβ_inj (hβ0.trans (map_zero β).symm)
      obtain ⟨y, rfl⟩ := (htexact z).mp hg0
      have hm0 : mT (α y) = 0 := by rw [hsq1, hz]
      have hα0 : α y = 0 := hmT_inj (hm0.trans (map_zero mT).symm)
      have hy0 : y = 0 := hα_inj (hα0.trans (map_zero α).symm)
      rw [hy0, map_zero]
    exact fun x₁ x₂ h ↦
      hφ_inj (by dsimp only [φ]; rw [LinearMap.comp_apply, LinearMap.comp_apply, h])

theorem faithfullyFlat_mod_pow_of_faithfullyFlat_mod_one {A A' : Type u} [CommRing A] [CommRing A']
    [Algebra A A'] {t : A} (hAt : IsSMulRegular A t) (hA't : IsSMulRegular A' (algebraMap A A' t))
    (hff1 : Module.FaithfullyFlat (A ⧸ Ideal.span {t})
      (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) :
    ∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {t ^ N})
      (A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) := by
  intro N
  have hflat := flat_mod_pow_of_flat_mod_one hAt hA't hff1.toFlat N
  rcases eq_or_ne N 0 with rfl | hN0
  · have htop : Ideal.span {t ^ 0} = (⊤ : Ideal A) := by rw [pow_zero, Ideal.span_singleton_one]
    have : Subsingleton (A ⧸ Ideal.span {t ^ 0}) := Ideal.Quotient.subsingleton_iff.mpr htop
    refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).mpr ⟨hflat, fun I hI ↦ ?_⟩
    exact (hI (Subsingleton.elim I ⊤)).elim
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).mpr ⟨hflat, fun I hI hIT ↦ ?_⟩
  obtain ⟨m, hm_max, hIm⟩ := Ideal.exists_le_maximal I hI

  have ht_mem : Ideal.Quotient.mk (Ideal.span {t ^ N}) t ∈ m := by
    apply hm_max.isPrime.mem_of_pow_mem N
    rw [← map_pow]
    have h0 : Ideal.Quotient.mk (Ideal.span {t ^ N}) (t ^ N) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [h0]
    exact m.zero_mem
  let qR : (A ⧸ Ideal.span {t ^ N}) →+* (A ⧸ Ideal.span {t}) :=
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self t hN0))
  let qT : (A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) →+*
      (A' ⧸ (Ideal.span {t}).map (algebraMap A A')) :=
    Ideal.Quotient.factor
      (Ideal.map_mono (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self t hN0)))
  let m₀ : Ideal (A ⧸ Ideal.span {t}) := m.map qR
  have hm₀_ne_top : m₀ ≠ ⊤ := by
    intro htop
    rw [Ideal.eq_top_iff_one, Ideal.mem_map_iff_of_surjective qR
      (Ideal.Quotient.factor_surjective _)] at htop
    obtain ⟨x, hxm, hx1⟩ := htop
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (Ideal.span {t}) a = 1 at hx1
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {t})), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx1
    obtain ⟨c, hc⟩ := hx1
    have h1 : (1 : A ⧸ Ideal.span {t ^ N}) =
        Ideal.Quotient.mk (Ideal.span {t ^ N}) a -
        Ideal.Quotient.mk (Ideal.span {t ^ N}) c * Ideal.Quotient.mk (Ideal.span {t ^ N}) t := by
      rw [← map_mul, ← map_sub, ← map_one (Ideal.Quotient.mk (Ideal.span {t ^ N}))]
      congr 1; linear_combination -hc
    have h1m : (1 : A ⧸ Ideal.span {t ^ N}) ∈ m := by
      rw [h1]; exact m.sub_mem hxm (m.mul_mem_left _ ht_mem)
    exact hm_max.ne_top ((Ideal.eq_top_iff_one m).mpr h1m)

  have h1_mem : (1 : A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) ∈
      I • (⊤ : Submodule (A ⧸ Ideal.span {t ^ N}) _) := by rw [hIT]; trivial
  have h1_m : (1 : A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) ∈
      m • (⊤ : Submodule (A ⧸ Ideal.span {t ^ N}) _) :=
    Submodule.smul_mono_left hIm h1_mem
  have hm₀_top : m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
      (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hqT_1 : qT 1 ∈ m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
        (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) := by
      refine Submodule.smul_induction_on
        (p := fun z ↦ qT z ∈ m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
          (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))))
        h1_m (fun r hr z _ ↦ ?_)
        (fun z₁ z₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      have hcomm : qT (r • z) = qR r • qT z := by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [Algebra.smul_def, Algebra.smul_def]
        change qT (Ideal.Quotient.mk _ (algebraMap A A' a) * Ideal.Quotient.mk _ b) =
          Ideal.Quotient.mk _ (algebraMap A A' a) * Ideal.Quotient.mk _ b
        rw [map_mul]; rfl
      rw [hcomm]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem qR hr) trivial
    rw [map_one] at hqT_1
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmul_mem : ∀ z ∈ m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
        (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))),
        Ideal.Quotient.mk _ b * z ∈ m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
          (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) := by
      intro z hz
      refine Submodule.smul_induction_on hz
        (fun r₀ hr₀ w _ ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      rw [Algebra.smul_def r₀ w, mul_left_comm, ← Algebra.smul_def r₀ (Ideal.Quotient.mk _ b * w)]
      exact Submodule.smul_mem_smul hr₀ trivial
    simpa only [mul_one] using hmul_mem 1 hqT_1
  exact ((Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).mp hff1).2 m₀ hm₀_ne_top hm₀_top

end LiftFaithfullyFlat

end DirectSummand
end

section
-- untilting flat maps
open Ideal MvPolynomial
open scoped nonZeroDivisors

universe u

namespace DirectSummand

section AndreLemmaMain

variable {p : ℕ} [Fact p.Prime]
theorem exists_perfectoid_of_perfect_complete {A S : Type u} [CommRing A]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]
    (hAp : IsSMulRegular A (p : A)) {ξ : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A p) = Ideal.span {ξ})
    [CommRing S] [Nontrivial S] [CharP S p] [PerfectRing S p] [Algebra (PreTilt A p) S]
    (hS_reg : IsSMulRegular S (algebraMap (PreTilt A p) S (ξ.coeff 0)))
    (hS_comp : IsAdicComplete (Ideal.span {algebraMap (PreTilt A p) S (ξ.coeff 0)}) S)
    (hS_ff : Module.FaithfullyFlat (PreTilt A p ⧸ Ideal.span {ξ.coeff 0})
      (S ⧸ (Ideal.span {ξ.coeff 0}).map (algebraMap (PreTilt A p) S))) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Nontrivial A') (_ : Algebra A A')
      (_ : TauCeti.Perfectoid.IsIntegralPerfectoid p A') (_ : Fact ¬IsUnit (p : A'))
      (mkS : WittVector p S →+* A') (τ : S ≃+* PreTilt A' p),
      IsSMulRegular A' (p : A') ∧
      mkS (WittVector.map (algebraMap (PreTilt A p) S) ξ) = 0 ∧
      (∀ w : WittVector p (PreTilt A p),
        mkS (WittVector.map (algebraMap (PreTilt A p) S) w) =
          algebraMap A A' (WittVector.fontaineTheta A p w)) ∧
      (∀ s : S, (τ s).untilt = mkS (WittVector.teichmuller p s)) ∧
      (∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
        (A' ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A A'))) := by
  let S₀ := PreTilt A p
  let ξ₀ : S₀ := ξ.coeff 0
  let ι_S : S₀ →+* S := algebraMap S₀ S
  let tS : S := ι_S ξ₀
  obtain ⟨_, hξ_dist, eA, heA_mk⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_converse_of_ker_fontaineTheta_eq_span hξ
  let ξ' : WittVector p S := WittVector.map ι_S ξ
  have hξ'_coeff0 : ξ'.coeff 0 = tS := WittVector.map_coeff ι_S ξ 0
  have hξ'_dist : ξ'.IsDistinguished := by
    rw [WittVector.isDistinguished_iff, WittVector.map_coeff]
    exact (WittVector.isDistinguished_iff.mp hξ_dist).map ι_S
  have hξ'_rad : ξ'.coeff 0 ∈ (Ideal.span {tS}).radical := by
    rw [hξ'_coeff0]; exact Ideal.le_radical (Ideal.subset_span rfl)
  let A' := WittVector p S ⧸ Ideal.span {ξ'}
  have hA'_perf : TauCeti.Perfectoid.IsIntegralPerfectoid p A' :=
    hξ'_dist.isIntegralPerfectoid_quotient hξ'_rad
  have hA'_notUnit : Fact ¬IsUnit (p : A') :=
    hξ'_dist.fact_not_isUnit_natCast_quotient hξ'_rad
  have hA'_nt : Nontrivial A' := by
    have : Nontrivial (ModP A' p) := inferInstance
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (ModP A' p)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨⟨a, b, fun hab ↦ hxy (by rw [hab])⟩⟩
  have hA'_reg : IsSMulRegular A' (p : A') := by
    have hteich_nzd :
        Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.teichmuller p tS) ∈ A'⁰ :=
      hξ'_dist.mk_teichmuller_mem_nonZeroDivisors hξ'_rad
        (nonZeroDivisorsLeft_eq_nonZeroDivisors (M₀ := S) ▸
          hS_reg.isLeftRegular.mem_nonZeroDivisorsLeft)
    obtain ⟨u', hu'⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ'_dist
    have hrel : Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.teichmuller p tS) =
        -(Ideal.Quotient.mk (Ideal.span {ξ'}) (u' : WittVector p S)) * (p : A') := by
      have h0 : Ideal.Quotient.mk (Ideal.span {ξ'})
          (WittVector.teichmuller p tS + (p : WittVector p S) * (u' : WittVector p S)) = 0 := by
        rw [← hξ'_coeff0, ← hu']
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [map_add, map_mul, map_natCast, add_eq_zero_iff_eq_neg] at h0
      rw [h0, neg_mul, mul_comm]
    intro x y hxy
    have hp0 : (p : A') * (x - y) = 0 := by
      rw [mul_sub, sub_eq_zero]
      simpa only [smul_eq_mul] using hxy
    suffices x - y = 0 from sub_eq_zero.mp this
    refine mem_nonZeroDivisors_iff_left.mp hteich_nzd (x - y) ?_
    rw [hrel, mul_assoc, hp0, mul_zero]
  let mapAA' : A →+* A' :=
    (Ideal.Quotient.lift (Ideal.span {ξ})
      ((Ideal.Quotient.mk (Ideal.span {ξ'})).comp (WittVector.map ι_S))
      fun w hw ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hw
        rw [RingHom.comp_apply, map_mul, map_mul]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl :
          ξ' ∈ Ideal.span {ξ'})).symm ▸ by rw [zero_mul]).comp eA.symm.toRingHom
  let _ : Algebra A A' := mapAA'.toAlgebra
  have hmapAA'_theta (w : WittVector p S₀) :
      algebraMap A A' (WittVector.fontaineTheta A p w) =
        Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.map ι_S w) := by
    change mapAA' (WittVector.fontaineTheta A p w) = _
    rw [← heA_mk w]
    simp only [mapAA', RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.symm_apply_apply]
    rfl
  have hff1 : Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A)})
      (A' ⧸ (Ideal.span {(p : A)}).map (algebraMap A A')) := by
    have hmap_p : (Ideal.span {(p : A)}).map (algebraMap A A') = Ideal.span {(p : A')} := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    have hmap_ξ₀ : Ideal.span {ξ'.coeff 0} = (Ideal.span {ξ₀}).map ι_S := by
      rw [Ideal.map_span, Set.image_singleton, hξ'_coeff0]
    let eModA : (A ⧸ Ideal.span {(p : A)}) ≃+* (S₀ ⧸ Ideal.span {ξ₀}) :=
      (Ideal.quotientEquiv _ _ eA.symm (by
        rw [Ideal.map_span, Set.image_singleton, map_natCast])).trans hξ_dist.modPQuotientEquiv
    let eModA' : (A' ⧸ (Ideal.span {(p : A)}).map (algebraMap A A')) ≃+*
        (S ⧸ (Ideal.span {ξ₀}).map ι_S) :=
      (Ideal.quotEquivOfEq hmap_p).trans
        (hξ'_dist.modPQuotientEquiv.trans (Ideal.quotEquivOfEq hmap_ξ₀))
    refine faithfullyFlat_of_ringEquiv eModA.symm eModA'.symm (fun r₀ ↦ ?_) hS_ff
    apply eModA'.injective
    rw [eModA'.apply_symm_apply]
    obtain ⟨r, rfl⟩ := eModA.surjective r₀
    rw [eModA.symm_apply_apply]
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨w, rfl⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
      (p := p) (A := A) a
    have hL : eModA' (algebraMap (A ⧸ Ideal.span {(p : A)}) _
        (Ideal.Quotient.mk (Ideal.span {(p : A)}) (WittVector.fontaineTheta A p w))) =
        Ideal.Quotient.mk ((Ideal.span {ξ₀}).map ι_S) (ι_S (w.coeff 0)) := by
      have h1 : algebraMap (A ⧸ Ideal.span {(p : A)})
          (A' ⧸ (Ideal.span {(p : A)}).map (algebraMap A A'))
          (Ideal.Quotient.mk (Ideal.span {(p : A)}) (WittVector.fontaineTheta A p w)) =
          Ideal.Quotient.mk _ (Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.map ι_S w)) := by
        rw [← hmapAA'_theta w]; rfl
      rw [h1]
      change Ideal.quotEquivOfEq hmap_ξ₀ (hξ'_dist.modPQuotientEquiv
        (Ideal.Quotient.mk (Ideal.span {(p : A')})
          (Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.map ι_S w)))) = _
      rw [hξ'_dist.modPQuotientEquiv_mk_mk]
      change Ideal.Quotient.mk ((Ideal.span {ξ₀}).map ι_S) ((WittVector.map ι_S w).coeff 0) = _
      rw [WittVector.map_coeff]
    have hR : eModA (Ideal.Quotient.mk (Ideal.span {(p : A)}) (WittVector.fontaineTheta A p w)) =
        Ideal.Quotient.mk (Ideal.span {ξ₀}) (w.coeff 0) := by
      have heA_symm : eA.symm (WittVector.fontaineTheta A p w) =
          Ideal.Quotient.mk (Ideal.span {ξ}) w := by
        rw [← heA_mk w, RingEquiv.symm_apply_apply]
      change hξ_dist.modPQuotientEquiv
        (Ideal.Quotient.mk (Ideal.span {(p : WittVector p S₀ ⧸ Ideal.span {ξ})})
          (eA.symm (WittVector.fontaineTheta A p w))) = _
      rw [heA_symm, hξ_dist.modPQuotientEquiv_mk_mk]
    rw [hL, hR]
    rfl
  have hff_all : ∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
      (A' ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A A')) :=
    faithfullyFlat_mod_pow_of_faithfullyFlat_mod_one hAp
      (by simpa only [map_natCast] using hA'_reg) hff1
  let τ : S ≃+* PreTilt A' p := hξ'_dist.preTiltQuotientEquiv hξ'_rad
  exact ⟨A', inferInstance, hA'_nt, inferInstance, hA'_perf, hA'_notUnit,
    Ideal.Quotient.mk (Ideal.span {ξ'}), τ, hA'_reg,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
    fun w ↦ (hmapAA'_theta w).symm,
    fun s ↦ hξ'_dist.untilt_preTiltQuotientEquiv hξ'_rad s,
    hff_all⟩

end AndreLemmaMain
end DirectSummand
end

namespace DirectSummand
set_option maxHeartbeats 1200000 in
theorem untiltFlat : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Nontrivial A] [Fact ¬ IsUnit (p : A)]
    [IsAdicComplete (Ideal.span {(p : A)}) A],
    IsSMulRegular A (p : A) → ((∃ t : A, t^p ∣ (p : A) ∧ IsAdicComplete (Ideal.span {t}) A) ∧
    (Function.Surjective fun x : ModP A p ↦ x ^ p) ∧
    (RingHom.ker (WittVector.fontaineTheta A p)).IsPrincipal) →
    let T := PreTilt A p
    let h := WittVector.fontaineTheta A p
    ∃ ξ : WittVector p T, IsUnit (ξ.coeff 1) ∧ IsSMulRegular T (ξ.coeff 0) ∧
    Nontrivial (T ⧸ Ideal.span {ξ.coeff 0}) ∧ Function.Surjective h ∧
    ∀ (S : Type) [CommRing S] [Nontrivial S] [CharP S p] [PerfectRing S p] [Algebra T S],
    let ι := algebraMap T S
    IsSMulRegular S (ι (ξ.coeff 0)) →
    IsAdicComplete (Ideal.span {ι (ξ.coeff 0)}) S →
    Module.FaithfullyFlat (T ⧸ Ideal.span {ξ.coeff 0})
      (S ⧸ (Ideal.span {ξ.coeff 0}).map ι) →
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra A B)
      (_ : Fact ¬ IsUnit (p : B)) (_ : IsAdicComplete (Ideal.span {(p : B)}) B)
      (mk : WittVector p S →+* B) (τ : S ≃+* PreTilt B p),
    IsSMulRegular B (p : B) ∧ ((∃ t : B, t^p ∣ (p : B) ∧ IsAdicComplete (Ideal.span {t}) B) ∧
    (Function.Surjective fun x : ModP B p ↦ x ^ p) ∧
    (RingHom.ker (WittVector.fontaineTheta B p)).IsPrincipal) ∧
    mk (WittVector.map ι ξ) = 0 ∧
    (∀ w, mk (WittVector.map ι w) = algebraMap A B (h w)) ∧
    (∀ s, (τ s).untilt = mk (WittVector.teichmuller p s)) ∧
    ∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
      (B ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A B)) := by
  intro p _ A _ _ _ _ hAp hp S₀ h
  have : TauCeti.Perfectoid.IsIntegralPerfectoid p A :=
    ⟨hp.1,hp.2.1,fun _ _ ↦ hp.2.2⟩
  obtain ⟨ξ, hξ⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta
    (p := p) (A := A)
  obtain ⟨_, hξ_dist, eA, _⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_converse_of_ker_fontaineTheta_eq_span hξ
  have hξ₀_reg : IsSMulRegular S₀ (ξ.coeff 0) :=
    isSMulRegular_coeff_zero_of_ker_fontaineTheta hAp hξ
  let ξ₀ : S₀ := ξ.coeff 0
  let R₀ := S₀ ⧸ Ideal.span {ξ₀}
  have hR₀_nt : Nontrivial R₀ := by
    have : Nontrivial (ModP A p) := inferInstance
    let eMod : ModP (WittVector p S₀ ⧸ Ideal.span {ξ}) p ≃+* R₀ :=
      hξ_dist.modPQuotientEquiv
    let hModA : ModP (WittVector p S₀ ⧸ Ideal.span {ξ}) p ≃+* ModP A p :=
      Ideal.quotientEquiv _ _ eA (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
    exact (hModA.symm.trans eMod).symm.toEquiv.nontrivial

  refine ⟨ξ,hξ_dist,hξ₀_reg,hR₀_nt,
    TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta,?_⟩
  intro S _ _ _ _ _ ι hreg hcomp hff
  obtain ⟨B,_,_,_,hB,_,mk,τ,hr,h0,hh,he,hf⟩ :=
    exists_perfectoid_of_perfect_complete hAp hξ hreg hcomp hff
  exact ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,mk,τ,hr,
    ⟨hB.exists_adic_element,hB.frobenius_surjective,hB.theta_kernel_principal Fact.out inferInstance⟩,
    h0,hh,he,hf⟩
end DirectSummand

theorem OMA.solution : OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R2_H3_R1_H2_R1_H2_R1.H3 := DirectSummand.untiltFlat
