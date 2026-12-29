import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H3_R1_H2_R1
import Mathlib

-- 改编自 lefttosolve2/open-math-agents (Apache-2.0)
-- proofs/SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R2.H3.R1.H2.R1.H3.lean
/-!
部分引理移植自 Google DeepMind Formal Papers 的 PaperLib 和 Tau Ceti，已按当前 Mathlib 版本改写。
Copyright (c) 2026 The PaperLib contributors and the Tau Ceti contributors.
Apache License 2.0. Sources
https://github.com/google-deepmind/formal-papers/tree/e40841e338ca701766205118b02a9f4339ceef94/PaperLib
https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti
-/

section
-- Syzygy criterion adapted from @Oceanswave, lefttosolve2/open-math-agents R1.H2.R1.H2.R1.H3 (Apache-2.0).
universe u v

open RingTheory.Sequence

namespace AlgebraModification

section Helpers

variable {R : Type u} [CommRing R]

theorem mem_ofList_smul_top_iff {B : Type v} [CommRing B] [Algebra R B]
    (ys : List R) (b : B) :
    b ∈ (Ideal.ofList ys • (⊤ : Submodule R B)) ↔
      ∃ r : Fin ys.length → B, b = ∑ j : Fin ys.length, algebraMap R B ys[j] * r j := by
  rw [Ideal.smul_top_eq_map]
  change b ∈ Ideal.map (algebraMap R B) (Ideal.ofList ys) ↔ _
  rw [Ideal.map_ofList, Ideal.ofList]
  have hset : {r | r ∈ ys.map (algebraMap R B)} =
      Set.range (fun j : Fin ys.length ↦ algebraMap R B ys[j]) := by
    ext r
    simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨ys[j], List.getElem_mem j.isLt, rfl⟩
  rw [hset, Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, Finset.sum_congr rfl fun j _ ↦ mul_comm _ _⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, Finset.sum_congr rfl fun j _ ↦ mul_comm _ _⟩

theorem mem_ofList_take_smul_top_iff {B : Type v} [CommRing B] [Algebra R B]
    (x : List R) (k : Fin x.length) (b : B) :
    b ∈ (Ideal.ofList (x.take k.val) • (⊤ : Submodule R B)) ↔
      ∃ r : Fin k.val → B,
        b = ∑ j : Fin k.val, algebraMap R B (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r j := by
  have hlen : (x.take k.val).length = k.val := List.length_take_of_le (le_of_lt k.isLt)
  let e : Fin (x.take k.val).length ≃ Fin k.val := Fin.castOrderIso hlen |>.toEquiv
  rw [mem_ofList_smul_top_iff]
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨fun j ↦ r (e.symm j), ?_⟩
    refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).trans rfl
    have heq : (x.take k.val)[i] = x.get ⟨(e i).val, lt_trans (e i).isLt k.isLt⟩ := by
      simp [e, List.getElem_take]
    simp only [Equiv.symm_apply_apply, heq]
  · rintro ⟨r, rfl⟩
    refine ⟨fun i ↦ r (e i), ?_⟩
    refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
    have heq : (x.take k.val)[i] = x.get ⟨(e i).val, lt_trans (e i).isLt k.isLt⟩ := by
      simp [e, List.getElem_take]
    rw [heq]

theorem isWeaklyRegular_iff_syzygy {C : Type v} [CommRing C] [Algebra R C] (x : List R) :
    IsWeaklyRegular C x ↔
      ∀ (k : Fin x.length) (a : C) (r : Fin k.val → C),
        algebraMap R C x[k] * a =
          ∑ j : Fin k.val, algebraMap R C (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r j →
        ∃ q : Fin k.val → C,
          a = ∑ j : Fin k.val, algebraMap R C (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * q j := by
  rw [isWeaklyRegular_iff_Fin]
  constructor
  · intro h k a r hrel
    have hsmul : x[k] • (Submodule.Quotient.mk a :
        C ⧸ (Ideal.ofList (x.take k.val) • (⊤ : Submodule R C))) = 0 := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        Algebra.smul_def (A := C), hrel]
      exact (mem_ofList_take_smul_top_iff x k _).mpr ⟨r, rfl⟩
    have ha0 : (Submodule.Quotient.mk a :
        C ⧸ (Ideal.ofList (x.take k.val) • (⊤ : Submodule R C))) = 0 :=
      @h k _ 0 (by simpa only [smul_zero] using hsmul)
    rw [Submodule.Quotient.mk_eq_zero] at ha0
    exact (mem_ofList_take_smul_top_iff x k a).mp ha0
  · intro h k q₁ q₂ hq
    have hdiff : x[k] • (q₁ - q₂) = 0 := by
      dsimp only at hq
      rw [smul_sub, hq, sub_self]
    apply sub_eq_zero.mp
    induction hqd : q₁ - q₂ using Submodule.Quotient.induction_on with | H a =>
    rw [hqd, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Algebra.smul_def (A := C), mem_ofList_take_smul_top_iff] at hdiff
    obtain ⟨r, hr⟩ := hdiff
    obtain ⟨q', hq'⟩ := h k a r hr
    rw [Submodule.Quotient.mk_eq_zero, mem_ofList_take_smul_top_iff]
    exact ⟨q', hq'⟩

end Helpers
end AlgebraModification
end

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
-- completion
open Ideal MvPolynomial
open scoped TensorProduct

universe u

namespace DirectSummand

section PrismLimitAndPerfection

variable {p : ℕ} [Fact p.Prime] {S₀ : Type u} [CommRing S₀]
noncomputable def principalCompletion {S₁ : Type u} [CommRing S₁] (t : S₁) :
    Subring (∀ k : ℕ, S₁ ⧸ Ideal.span {t ^ k}) where
  carrier := { x | ∀ k : ℕ, Ideal.Quotient.factor
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t (Nat.le_succ k))) (x (k + 1)) = x k }
  zero_mem' := fun _ ↦ by simp
  one_mem' := fun _ ↦ by simp
  add_mem' := fun hx hy k ↦ by simp [hx k, hy k]
  neg_mem' := fun hx k ↦ by simp [hx k]
  mul_mem' := fun hx hy k ↦ by simp [hx k, hy k]

noncomputable def toPrincipalCompletion {S₁ : Type u} [CommRing S₁] (t : S₁) :
    S₁ →+* principalCompletion t where
  toFun s := ⟨fun k ↦ Ideal.Quotient.mk (Ideal.span {t ^ k}) s, fun _ ↦ rfl⟩
  map_one' := Subtype.ext (funext fun _ ↦ by simp)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ by simp)
  map_zero' := Subtype.ext (funext fun _ ↦ by simp)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ by simp)

noncomputable def principalCompletionProj {S₁ : Type u} [CommRing S₁] (t : S₁) (k : ℕ) :
    principalCompletion t →+* S₁ ⧸ Ideal.span {t ^ k} :=
  (Pi.evalRingHom (fun k ↦ S₁ ⧸ Ideal.span {t ^ k}) k).comp (principalCompletion t).subtype

lemma principalCompletion_properties {S₁ : Type u} [CommRing S₁] [CharP S₁ p] [PerfectRing S₁ p]
    {t : S₁} (ht : IsSMulRegular S₁ t) [Nontrivial (S₁ ⧸ Ideal.span {t})] :
    let S := principalCompletion t
    let tS : S := toPrincipalCompletion t t
    Nontrivial S ∧ CharP S p ∧ PerfectRing S p ∧ IsSMulRegular S tS ∧
    IsAdicComplete (Ideal.span {tS}) S ∧
    (∀ k : ℕ, Function.Surjective (principalCompletionProj t k) ∧
      RingHom.ker (principalCompletionProj t k) = Ideal.span {tS ^ k}) := by
  dsimp only
  let S := principalCompletion t
  let tS : S := toPrincipalCompletion t t
  let fac {m n : ℕ} (h : m ≤ n) : (S₁ ⧸ Ideal.span {t ^ n}) →+* (S₁ ⧸ Ideal.span {t ^ m}) :=
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t h))
  have hcompat_le : ∀ {m n : ℕ} (h : m ≤ n) (x : S), fac h (x.1 n) = x.1 m := by
    intro m n h x
    induction h with
    | refl =>
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x.1 m)
      rw [← hs]; rfl
    | @step n hmn ih =>
      rw [← ih, ← x.2 n]
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x.1 (n + 1))
      rw [← hs]; rfl

  have hproj : ∀ k : ℕ, Function.Surjective (principalCompletionProj t k) ∧
      RingHom.ker (principalCompletionProj t k) = Ideal.span {tS ^ k} := by
    intro k
    constructor
    · intro y
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨toPrincipalCompletion t s, rfl⟩
    · apply le_antisymm
      · intro x hx
        rw [RingHom.mem_ker] at hx
        have hdiv : ∀ n : ℕ, ∃ s : S₁,
            Ideal.Quotient.mk (Ideal.span {t ^ (n + k)}) (t ^ k * s) = x.1 (n + k) := by
          intro n
          obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.1 (n + k))
          have h0 : fac (Nat.le_add_left k n) (x.1 (n + k)) = 0 := by
            rw [hcompat_le (Nat.le_add_left k n) x]; exact hx
          rw [← ha] at h0
          change Ideal.Quotient.mk (Ideal.span {t ^ k}) a = 0 at h0
          obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
          exact ⟨s, by rw [← hs, ha]⟩
        let y : S := ⟨fun n ↦ Ideal.Quotient.mk (Ideal.span {t ^ n}) (Classical.choose (hdiv n)),
          fun n ↦ by
            change Ideal.Quotient.mk (Ideal.span {t ^ n}) (Classical.choose (hdiv (n + 1))) =
              Ideal.Quotient.mk (Ideal.span {t ^ n}) (Classical.choose (hdiv n))
            have hstep := hcompat_le (show n + k ≤ (n + 1) + k by omega) x
            rw [← Classical.choose_spec (hdiv (n + 1)), ← Classical.choose_spec (hdiv n)] at hstep
            change Ideal.Quotient.mk (Ideal.span {t ^ (n + k)})
                (t ^ k * Classical.choose (hdiv (n + 1))) =
              Ideal.Quotient.mk (Ideal.span {t ^ (n + k)})
                (t ^ k * Classical.choose (hdiv n)) at hstep
            rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
              Ideal.mem_span_singleton] at hstep ⊢
            obtain ⟨c, hc⟩ := hstep
            refine ⟨c, ?_⟩
            have hc' : t ^ k * (Classical.choose (hdiv (n + 1)) - Classical.choose (hdiv n)) =
                t ^ k * (t ^ n * c) := by
              rw [mul_sub, hc, ← mul_assoc, ← pow_add, add_comm]
            exact ht.pow k (by simpa only [smul_eq_mul] using hc')⟩
        rw [Ideal.mem_span_singleton]
        refine ⟨y, Subtype.ext (funext fun n ↦ ?_)⟩
        rw [Subring.coe_mul, Subring.coe_pow, Pi.mul_apply, Pi.pow_apply]
        change x.1 n = Ideal.Quotient.mk (Ideal.span {t ^ n}) t ^ k *
            Ideal.Quotient.mk (Ideal.span {t ^ n}) (Classical.choose (hdiv n))
        rw [← map_pow, ← map_mul]
        have hstep := hcompat_le (Nat.le_add_right n k) x
        rw [← Classical.choose_spec (hdiv n)] at hstep
        exact hstep.symm
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow]
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) t ^ k = 0
        rw [← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

  have hnt : Nontrivial S := by
    have hsurj1 := (hproj 1).1
    obtain ⟨a, b, hab⟩ := exists_pair_ne (S₁ ⧸ Ideal.span {t})
    have heq1 : Ideal.span {t ^ 1} = Ideal.span {t} := by rw [pow_one]
    obtain ⟨x, hx⟩ := hsurj1 (Ideal.quotEquivOfEq heq1.symm a)
    obtain ⟨y, hy⟩ := hsurj1 (Ideal.quotEquivOfEq heq1.symm b)
    exact ⟨⟨x, y, fun hxy ↦
      hab ((Ideal.quotEquivOfEq heq1.symm).injective (by rw [← hx, ← hy, hxy]))⟩⟩
  have hchar : CharP S p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
      (by rw [← map_natCast (toPrincipalCompletion t), CharP.cast_eq_zero S₁ p, map_zero])

  have hreg : IsSMulRegular S tS := by
    intro x y hxy
    have h0 : tS * (x - y) = 0 := by
      rw [mul_sub, sub_eq_zero]
      simpa only [smul_eq_mul] using hxy
    suffices x - y = 0 from sub_eq_zero.mp this
    refine Subtype.ext (funext fun k ↦ ?_)
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((x - y).1 (k + 1))
    have h1 : Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t * a) = 0 := by
      rw [map_mul, ha]
      exact congrArg (fun z : S ↦ z.1 (k + 1)) h0
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    have ha_dvd : t ^ k ∣ a := ⟨c, ht (by simpa only [smul_eq_mul, pow_succ', mul_assoc] using hc)⟩
    rw [← (x - y).2 k, ← ha]
    change Ideal.Quotient.mk (Ideal.span {t ^ k}) a = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ha_dvd)

  have hperf : PerfectRing S p := by
    have hdvd_pow_p : ∀ (k : ℕ) (a : S₁), t ^ (p * k) ∣ a ^ p → t ^ k ∣ a := by
      intro k a ha
      obtain ⟨b, hb⟩ := ha
      obtain ⟨c, hc⟩ := surjective_frobenius S₁ p b
      rw [frobenius_def] at hc
      refine ⟨c, injective_frobenius S₁ p ?_⟩
      rw [frobenius_def, frobenius_def, mul_pow, ← pow_mul, mul_comm k p, hc, hb]
    have hbi : Function.Bijective (frobenius S p) := by
      constructor
      · intro x y hxy
        have h0 : (x - y) ^ p = 0 := by rw [sub_pow_char]; exact sub_eq_zero.mpr hxy
        suffices x - y = 0 from sub_eq_zero.mp this
        refine Subtype.ext (funext fun k ↦ ?_)
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((x - y).1 (p * k))
        have hap : Ideal.Quotient.mk (Ideal.span {t ^ (p * k)}) (a ^ p) = 0 := by
          rw [map_pow, ha]
          exact congrArg (fun z : S ↦ z.1 (p * k)) h0
        have ha_dvd : t ^ k ∣ a :=
          hdvd_pow_p k a (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hap))
        rw [← hcompat_le (Nat.le_mul_of_pos_left k (Fact.out : p.Prime).pos) (x - y), ← ha]
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) a = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ha_dvd)
      · intro x
        let yk (k : ℕ) : S₁ := Classical.choose (Ideal.Quotient.mk_surjective (x.1 (p * k)))
        have hyk (k : ℕ) : Ideal.Quotient.mk (Ideal.span {t ^ (p * k)}) (yk k) = x.1 (p * k) :=
          Classical.choose_spec (Ideal.Quotient.mk_surjective (x.1 (p * k)))
        let zk (k : ℕ) : S₁ := (_root_.frobeniusEquiv S₁ p).symm (yk k)
        have hzk_p (k : ℕ) : (zk k) ^ p = yk k := frobeniusEquiv_symm_pow_p S₁ p (yk k)
        let z : S := ⟨fun k ↦ Ideal.Quotient.mk (Ideal.span {t ^ k}) (zk k), fun k ↦ by
          change Ideal.Quotient.mk (Ideal.span {t ^ k}) (zk (k + 1)) =
            Ideal.Quotient.mk (Ideal.span {t ^ k}) (zk k)
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          refine hdvd_pow_p k (zk (k + 1) - zk k) ?_
          rw [sub_pow_char, hzk_p, hzk_p]
          have hstep := hcompat_le (Nat.mul_le_mul_left p (Nat.le_succ k)) x
          rw [← hyk (k + 1), ← hyk k] at hstep
          change Ideal.Quotient.mk (Ideal.span {t ^ (p * k)}) (yk (k + 1)) =
            Ideal.Quotient.mk (Ideal.span {t ^ (p * k)}) (yk k) at hstep
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
            Ideal.mem_span_singleton] at hstep
          exact hstep⟩
        refine ⟨z, Subtype.ext (funext fun k ↦ ?_)⟩
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) (zk k) ^ p = x.1 k
        rw [← map_pow, hzk_p]
        have hstep := hcompat_le (Nat.le_mul_of_pos_left k (Fact.out : p.Prime).pos) x
        rw [← hyk k] at hstep
        exact hstep
    exact ⟨hbi⟩

  have hcomp : IsAdicComplete (Ideal.span {tS}) S := by
    have : IsHausdorff (Ideal.span {tS}) S := ⟨fun x hx ↦ by
      refine Subtype.ext (funext fun k ↦ ?_)
      have hk := hx k
      rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow] at hk
      rw [← (hproj k).2] at hk
      exact hk⟩
    have : IsPrecomplete (Ideal.span {tS}) S := ⟨fun f hf ↦ by
      let L : S := ⟨fun k ↦ (f k).1 k, fun k ↦ by
        have hfk := hf (Nat.le_succ k)
        rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
          ← (hproj k).2, RingHom.mem_ker, map_sub, sub_eq_zero] at hfk
        rw [(f (k + 1)).2 k]
        exact hfk.symm⟩
      refine ⟨L, fun k ↦ ?_⟩
      rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
        ← (hproj k).2, RingHom.mem_ker, map_sub, sub_eq_zero]
      rfl⟩
    exact {}
  exact ⟨hnt, hchar, hperf, hreg, hcomp, hproj⟩

end PrismLimitAndPerfection
end DirectSummand
end

section
-- FractionTower
open Ideal
open scoped nonZeroDivisors

universe u

namespace DirectSummand

section RegularAndWittHelpers

private lemma regular_pair_of_perfect_complete {p : ℕ} [Fact p.Prime] {S' : Type u}
    [CommRing S'] [CharP S' p] [PerfectRing S' p] {w g : S'}
    (hw_reg : IsSMulRegular S' w) (hw_comp : IsAdicComplete (Ideal.span {w}) S')
    (hg_mod : IsSMulRegular (S' ⧸ Ideal.span {w}) (Ideal.Quotient.mk (Ideal.span {w}) g)) :
    ∀ k m : ℕ,
      let w_k := (_root_.frobeniusEquiv S' p).symm^[k] w
      let g_k := (_root_.frobeniusEquiv S' p).symm^[k] g
      IsSMulRegular S' g_k ∧
      IsSMulRegular (S' ⧸ Ideal.span {g_k})
        (Ideal.Quotient.mk (Ideal.span {g_k}) (w_k ^ m)) := by
  have hg_reg : IsSMulRegular S' g := by
    intro x y hxy
    suffices h0 : x - y = 0 from sub_eq_zero.mp h0
    have hmul : g * (x - y) = 0 := by rw [mul_sub, sub_eq_zero]; exact hxy
    have hpow : ∀ n : ℕ, x - y ∈ (Ideal.span {w}) ^ n := by
      intro n
      induction n with
      | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | succ n ih =>
        rw [Ideal.span_singleton_pow] at ih ⊢
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp ih
        have hgz : g * z = 0 := by
          apply hw_reg.pow n
          change w ^ n * (g * z) = w ^ n * 0
          rw [mul_zero, mul_left_comm, ← hz, hmul]
        have hmkz : Ideal.Quotient.mk (Ideal.span {w}) z = 0 := by
          apply hg_mod
          change Ideal.Quotient.mk (Ideal.span {w}) g * Ideal.Quotient.mk (Ideal.span {w}) z =
            Ideal.Quotient.mk (Ideal.span {w}) g * 0
          rw [mul_zero, ← map_mul, hgz, map_zero]
        obtain ⟨z', hz'⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmkz)
        refine Ideal.mem_span_singleton.mpr ⟨z', ?_⟩
        rw [hz, hz', pow_succ, mul_assoc]
    exact IsHausdorff.eq_iff_smodEq (I := Ideal.span {w}) |>.mpr (fun n ↦ by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      exact hpow n)
  have hw_mod_g : IsSMulRegular (S' ⧸ Ideal.span {g}) (Ideal.Quotient.mk (Ideal.span {g}) w) := by
    intro a b hab
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hmem : w * (x - y) ∈ Ideal.span {g} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, mul_sub, sub_eq_zero]
      exact hab
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    have hmkc : Ideal.Quotient.mk (Ideal.span {w}) c = 0 := by
      apply hg_mod
      change Ideal.Quotient.mk (Ideal.span {w}) g * Ideal.Quotient.mk (Ideal.span {w}) c =
        Ideal.Quotient.mk (Ideal.span {w}) g * 0
      rw [mul_zero, ← map_mul, ← hc, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl : w ∈ Ideal.span {w}), zero_mul]
    obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmkc)
    have hxy : x - y = g * c' := by
      apply hw_reg
      change w * (x - y) = w * (g * c')
      rw [hc, hc']; ring
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c', hxy⟩)
  have hiter_pow : ∀ (n : ℕ) (s : S'),
      ((_root_.frobeniusEquiv S' p).symm^[n] s) ^ (p ^ n) = s := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [Function.iterate_succ_apply', pow_succ', pow_mul, frobeniusEquiv_symm_pow_p, ih]
  intro k m
  dsimp only
  set w_k := (_root_.frobeniusEquiv S' p).symm^[k] w
  set g_k := (_root_.frobeniusEquiv S' p).symm^[k] g
  have hgk_reg : IsSMulRegular S' g_k := by
    have hpow : g_k ^ (p ^ k) = g := hiter_pow k g
    have hp_pos : 0 < p ^ k := Nat.pow_pos (Fact.out : p.Prime).pos
    intro x y hxy
    apply hg_reg
    change g * x = g * y
    rw [← hpow]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hp_pos
    rw [ht, pow_succ, mul_assoc, mul_assoc]
    exact congrArg (g_k ^ t * ·) hxy
  have hwk_mod : IsSMulRegular (S' ⧸ Ideal.span {g_k})
      (Ideal.Quotient.mk (Ideal.span {g_k}) w_k) := by
    let e : S' ≃+* S' := (_root_.frobeniusEquiv S' p) ^ k
    have he_eq : ∀ s : S', e s = s ^ (p ^ k) := by
      intro s
      change ((_root_.frobeniusEquiv S' p) ^ k) s = s ^ (p ^ k)
      clear w_k g_k hgk_reg
      induction k with
      | zero => simp
      | succ n ih =>
        rw [pow_succ']
        change (_root_.frobeniusEquiv S' p) (((_root_.frobeniusEquiv S' p) ^ n) s) =
          s ^ (p ^ (n + 1))
        rw [ih]
        change (s ^ (p ^ n)) ^ p = s ^ (p ^ (n + 1))
        rw [← pow_mul, pow_succ]
    have he_g : e g_k = g := by rw [he_eq, hiter_pow]
    have he_w : e w_k = w := by rw [he_eq, hiter_pow]
    have hmap_span : Ideal.span {g} = (Ideal.span {g_k}).map e.toRingHom := by
      rw [Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, he_g]
    let eQ : (S' ⧸ Ideal.span {g_k}) ≃+* (S' ⧸ Ideal.span {g}) :=
      Ideal.quotientEquiv _ _ e hmap_span
    intro a b hab
    apply eQ.injective
    apply hw_mod_g
    have hmul : eQ (Ideal.Quotient.mk (Ideal.span {g_k}) w_k) =
        Ideal.Quotient.mk (Ideal.span {g}) w := by
      change Ideal.Quotient.mk (Ideal.span {g}) (e w_k) = _
      rw [he_w]
    change Ideal.Quotient.mk (Ideal.span {g}) w * eQ a =
      Ideal.Quotient.mk (Ideal.span {g}) w * eQ b
    rw [← hmul, ← map_mul, ← map_mul]
    exact congrArg eQ hab
  refine ⟨hgk_reg, ?_⟩
  rw [map_pow]
  exact hwk_mod.pow m

private lemma exists_modPPow_hom_from_witt {p : ℕ} [Fact p.Prime] {A C S_m : Type u}
    [CommRing A] [TauCeti.Perfectoid.IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]
    [CommRing C] [CommRing S_m] [CharP S_m p] [PerfectRing S_m p]
    (φ : A →+* C) (ι : PreTilt A p →+* S_m)
    (f : S_m →+* C ⧸ Ideal.span {(p : C)})
    (hf : ∀ s : PreTilt A p, f (ι s) = Ideal.Quotient.mk (Ideal.span {(p : C)}) (φ s.untilt))
    (n : ℕ) :
    ∃ Φ : WittVector p S_m →+* C ⧸ Ideal.span {(p : C)} ^ (n + 1),
      ∀ v : WittVector p (PreTilt A p),
        Φ (WittVector.map ι v) =
          Ideal.Quotient.mk (Ideal.span {(p : C)} ^ (n + 1))
            (φ (WittVector.fontaineTheta A p v)) := by
  let 𝔭A : Ideal A := Ideal.span {(p : A)}
  let 𝔭C : Ideal C := Ideal.span {(p : C)}
  let Φ : WittVector p S_m →+* C ⧸ 𝔭C ^ (n + 1) :=
    (WittVector.ghostComponentModPPow (p := p) n).comp
      ((WittVector.map f).comp
        (WittVector.map (((_root_.frobeniusEquiv S_m p).symm : S_m →+* S_m) ^ n)))
  refine ⟨Φ, fun v ↦ ?_⟩
  let φMod : A ⧸ 𝔭A →+* C ⧸ 𝔭C :=
    Ideal.quotientMap 𝔭C φ fun a ha ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [Ideal.mem_comap, map_mul, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  let φModPow : A ⧸ 𝔭A ^ (n + 1) →+* C ⧸ 𝔭C ^ (n + 1) :=
    Ideal.quotientMap (𝔭C ^ (n + 1)) φ fun a ha ↦ by
      rw [Ideal.span_singleton_pow] at ha
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [Ideal.mem_comap, Ideal.span_singleton_pow, map_mul, map_pow, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hcomm_frob : ∀ (k : ℕ) (s : PreTilt A p),
      (((_root_.frobeniusEquiv S_m p).symm : S_m →+* S_m) ^ k) (ι s) =
        ι ((((_root_.frobeniusEquiv (PreTilt A p) p).symm : PreTilt A p →+* PreTilt A p) ^ k)
          s) := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      rw [pow_succ', pow_succ']
      change (_root_.frobeniusEquiv S_m p).symm
          ((((_root_.frobeniusEquiv S_m p).symm : S_m →+* S_m) ^ k) (ι s)) =
        ι ((_root_.frobeniusEquiv (PreTilt A p) p).symm
          ((((_root_.frobeniusEquiv (PreTilt A p) p).symm :
            PreTilt A p →+* PreTilt A p) ^ k) s))
      rw [ih]
      apply (_root_.frobeniusEquiv S_m p).injective
      rw [RingEquiv.apply_symm_apply]
      change ι _ = (ι _) ^ p
      rw [← map_pow, frobeniusEquiv_symm_pow_p]
  have hf_coeff0 : ∀ s : PreTilt A p, f (ι s) = φMod (PreTilt.coeff 0 s) := by
    intro s
    rw [hf s]
    have hcoeff : PreTilt.coeff 0 s = Ideal.Quotient.mk 𝔭A s.untilt := by
      rw [← WittVector.fontaineTheta_teichmuller (R := A) (p := p) s,
        WittVector.mk_fontaineTheta, WittVector.teichmuller_coeff_zero]
    rw [hcoeff]
    rfl
  have hmap_eq : (WittVector.map f)
      (WittVector.map (((_root_.frobeniusEquiv S_m p).symm : S_m →+* S_m) ^ n)
        (WittVector.map ι v)) =
      WittVector.map φMod
        (WittVector.map (PreTilt.coeff 0)
          (WittVector.map (((_root_.frobeniusEquiv (PreTilt A p) p).symm :
            PreTilt A p →+* PreTilt A p) ^ n) v)) := by
    ext i
    simp only [WittVector.map_coeff]
    rw [hcomm_frob n (v.coeff i), hf_coeff0]
  have hnat : ∀ w : WittVector p (A ⧸ 𝔭A),
      WittVector.ghostComponentModPPow (p := p) n (WittVector.map φMod w) =
        φModPow (WittVector.ghostComponentModPPow (p := p) n w) := by
    intro w
    obtain ⟨y, rfl⟩ := WittVector.map_surjective _ Ideal.Quotient.mk_surjective w
    have hcomp : WittVector.map φMod (WittVector.map (Ideal.Quotient.mk 𝔭A) y) =
        WittVector.map (Ideal.Quotient.mk 𝔭C) (WittVector.map φ y) := by
      ext i; simp only [WittVector.map_coeff]; rfl
    have hgh : WittVector.ghostComponent n (WittVector.map φ y) =
        φ (WittVector.ghostComponent n y) := by
      simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, WittVector.map_coeff,
        map_sum, map_mul, map_pow, map_natCast]
    rw [hcomp, WittVector.ghostComponentModPPow_map_mk, WittVector.ghostComponentModPPow_map_mk,
      hgh]
    rfl
  change WittVector.ghostComponentModPPow (p := p) n
    ((WittVector.map f)
      (WittVector.map (((_root_.frobeniusEquiv S_m p).symm : S_m →+* S_m) ^ n)
        (WittVector.map ι v))) = _
  rw [hmap_eq, hnat]
  have htheta : WittVector.ghostComponentModPPow (p := p) n
      (WittVector.map (PreTilt.coeff 0)
        (WittVector.map ((_root_.frobeniusEquiv (PreTilt A p) p).symm ^ n :
          PreTilt A p →+* PreTilt A p) v)) =
      Ideal.Quotient.mk (𝔭A ^ (n + 1)) (WittVector.fontaineTheta A p v) :=
    (WittVector.mk_pow_fontaineTheta n v).symm
  rw [htheta]
  rfl

end RegularAndWittHelpers

section FractionTower

abbrev FracStage {K : Type u} [CommRing K] (a b : ℕ → K) (k : ℕ) : Type u :=
  Polynomial K ⧸ Ideal.span {Polynomial.C (a k) * Polynomial.X - Polynomial.C (b k)}

lemma pow_p_iter_eq {K : Type u} [CommRing K] (p : ℕ) (a : ℕ → K)
    (ha : ∀ k, a (k + 1) ^ p = a k) :
    ∀ (i j : ℕ), i ≤ j → a j ^ (p ^ (j - i)) = a i := by
  intro i j hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', pow_mul, show i + (d + 1) = (i + d) + 1 by omega, ha, ih]

noncomputable def fracTrans {K : Type u} [CommRing K] (p : ℕ) (a b : ℕ → K)
    (ha : ∀ k, a (k + 1) ^ p = a k) (hb : ∀ k, b (k + 1) ^ p = b k) {i j : ℕ}
    (hij : i ≤ j) :
    FracStage a b i →+* FracStage a b j :=
  Ideal.Quotient.lift _
    (Polynomial.eval₂RingHom ((Ideal.Quotient.mk _).comp Polynomial.C)
      (Ideal.Quotient.mk _ (Polynomial.X ^ (p ^ (j - i)))))
    fun f hf ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
      rw [map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X]
      have h0 : Ideal.Quotient.mk
          (Ideal.span {Polynomial.C (a j) * Polynomial.X - Polynomial.C (b j)})
          (Polynomial.C (a i) * Polynomial.X ^ (p ^ (j - i)) - Polynomial.C (b i)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        have hrew : Polynomial.C (a i) * Polynomial.X ^ (p ^ (j - i)) - Polynomial.C (b i) =
            (Polynomial.C (a j) * Polynomial.X) ^ (p ^ (j - i)) -
              (Polynomial.C (b j)) ^ (p ^ (j - i)) := by
          rw [mul_pow, ← map_pow, ← map_pow, pow_p_iter_eq p a ha i j hij,
            pow_p_iter_eq p b hb i j hij]
        rw [hrew]
        exact sub_dvd_pow_sub_pow _ _ _
      change (Ideal.Quotient.mk _ (Polynomial.C (a i)) *
        Ideal.Quotient.mk _ (Polynomial.X ^ (p ^ (j - i))) -
        Ideal.Quotient.mk _ (Polynomial.C (b i))) * _ = 0
      rw [← map_mul, ← map_sub, h0, zero_mul]

@[simp]
lemma fracTrans_mk_C {K : Type u} [CommRing K] (p : ℕ) (a b : ℕ → K)
    (ha : ∀ k, a (k + 1) ^ p = a k) (hb : ∀ k, b (k + 1) ^ p = b k) {i j : ℕ} (hij : i ≤ j)
    (c : K) :
    fracTrans p a b ha hb hij (Ideal.Quotient.mk _ (Polynomial.C c)) =
      Ideal.Quotient.mk _ (Polynomial.C c) := by
  simp [fracTrans]

@[simp]
lemma fracTrans_mk_X {K : Type u} [CommRing K] (p : ℕ) (a b : ℕ → K)
    (ha : ∀ k, a (k + 1) ^ p = a k) (hb : ∀ k, b (k + 1) ^ p = b k) {i j : ℕ}
    (hij : i ≤ j) :
    fracTrans p a b ha hb hij (Ideal.Quotient.mk _ Polynomial.X) =
      Ideal.Quotient.mk _ (Polynomial.X ^ (p ^ (j - i))) := by
  simp [fracTrans]

lemma fracTrans_directed {K : Type u} [CommRing K] (p : ℕ) (a b : ℕ → K)
    (ha : ∀ k, a (k + 1) ^ p = a k) (hb : ∀ k, b (k + 1) ^ p = b k) :
    DirectedSystem (FracStage a b) (fun _ _ h ↦ fracTrans p a b ha hb h) where
  map_self i x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, fracTrans_mk_C,
        fracTrans_mk_X, Nat.sub_self, pow_zero, pow_one]
  map_map k j i hij hjk x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, fracTrans_mk_C,
        fracTrans_mk_X, ← pow_mul]
      rw [← mul_assoc, ← pow_add, show k - j + (j - i) = k - i by omega]

private lemma ker_eval_frac_eq_span {K : Type u} [CommRing K] {a b : K}
    (hb_mod : IsSMulRegular (K ⧸ Ideal.span {a}) (Ideal.Quotient.mk (Ideal.span {a}) b))
    {L : Type u} [CommRing L] (φ : K →+* L) (hφ_inj : Function.Injective φ) (u : L)
    (hu : φ a * u = φ b) (f : Polynomial K) (hf : Polynomial.eval₂ φ u f = 0) :
    f ∈ Ideal.span {Polynomial.C a * Polynomial.X - Polynomial.C b} := by
  have hstrong : ∀ (d : ℕ) (f : Polynomial K), f.natDegree ≤ d →
      Polynomial.eval₂ φ u f = 0 →
      f ∈ Ideal.span {Polynomial.C a * Polynomial.X - Polynomial.C b} := by
    intro d
    induction d with
    | zero =>
      intro f hdeg hf0
      have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hdeg
      rw [hfC, Polynomial.eval₂_C] at hf0
      have hc0 : f.coeff 0 = 0 := hφ_inj (by rw [hf0, map_zero])
      rw [hfC, hc0, map_zero]
      exact Ideal.zero_mem _
    | succ d ih =>
      intro f hdeg hf0
      let hom : K := ∑ i ∈ Finset.range (d + 2), f.coeff i * b ^ i * a ^ (d + 1 - i)
      have hhom_L : φ hom = φ a ^ (d + 1) * Polynomial.eval₂ φ u f := by
        rw [Polynomial.eval₂_eq_sum_range' φ (Nat.lt_succ_of_le hdeg), Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow_a : φ a ^ (d + 1) = φ a ^ (d + 1 - i) * φ a ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hi_le]
        rw [map_mul, map_mul, map_pow, map_pow, hpow_a]
        calc φ (f.coeff i) * φ b ^ i * φ a ^ (d + 1 - i)
            = φ (f.coeff i) * (φ a * u) ^ i * φ a ^ (d + 1 - i) := by rw [hu]
          _ = φ a ^ (d + 1 - i) * φ a ^ i * (φ (f.coeff i) * u ^ i) := by rw [mul_pow]; ring
      have hhom_zero : hom = 0 := hφ_inj (by rw [hhom_L, hf0, mul_zero, map_zero])
      have ha_dvd_lead : a ∣ f.coeff (d + 1) * b ^ (d + 1) := by
        have hsplit : hom = (∑ i ∈ Finset.range (d + 1), f.coeff i * b ^ i * a ^ (d + 1 - i)) +
            f.coeff (d + 1) * b ^ (d + 1) := by
          dsimp only [hom]
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        have hsum_dvd :
            a ∣ ∑ i ∈ Finset.range (d + 1), f.coeff i * b ^ i * a ^ (d + 1 - i) := by
          refine Finset.dvd_sum fun i hi ↦ ?_
          have hpos : 1 ≤ d + 1 - i := by
            have := Finset.mem_range.mp hi; omega
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hpos
          rw [ht, pow_succ]
          exact dvd_mul_of_dvd_right (dvd_mul_left a _) _
        obtain ⟨s, hs⟩ := hsum_dvd
        refine ⟨-s, ?_⟩
        rw [hhom_zero, hs] at hsplit
        linear_combination -hsplit
      have ha_dvd_c : a ∣ f.coeff (d + 1) := by
        have hmk : Ideal.Quotient.mk (Ideal.span {a}) (b ^ (d + 1)) *
            Ideal.Quotient.mk (Ideal.span {a}) (f.coeff (d + 1)) = 0 := by
          rw [← map_mul, mul_comm, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          exact ha_dvd_lead
        have hreg_pow : IsSMulRegular (K ⧸ Ideal.span {a})
            (Ideal.Quotient.mk (Ideal.span {a}) (b ^ (d + 1))) := by
          rw [map_pow]; exact hb_mod.pow (d + 1)
        have hmk0 : Ideal.Quotient.mk (Ideal.span {a}) (f.coeff (d + 1)) = 0 :=
          hreg_pow (by dsimp only; rw [smul_eq_mul, smul_eq_mul, mul_zero]; exact hmk)
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
      obtain ⟨c, hc⟩ := ha_dvd_c
      let g := (Polynomial.C a * Polynomial.X - Polynomial.C b) *
        (Polynomial.C c * Polynomial.X ^ d)
      let f' := f - g
      have hf'_deg : f'.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
        rw [Polynomial.coeff_sub]
        have hgi : g.coeff i = a * c * (if i = d + 1 then 1 else 0) -
            b * c * (if i = d then 1 else 0) := by
          have hg_exp : g = Polynomial.C (a * c) * Polynomial.X ^ (d + 1) -
              Polynomial.C (b * c) * Polynomial.X ^ d := by
            dsimp only [g]
            rw [sub_mul, map_mul, map_mul, pow_succ]
            ring
          rw [hg_exp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | hgt
        · have hne : d + 1 ≠ d := Nat.succ_ne_self d
          simp only [hgi, ↓reduceIte, hne, mul_one, mul_zero, sub_zero, hc, sub_self]
        · have hf_i : f.coeff i = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt)
          have hne1 : i ≠ d + 1 := ne_of_gt hgt
          have hne2 : i ≠ d := ne_of_gt hi
          simp only [hf_i, hgi, hne1, hne2, ↓reduceIte, mul_zero, sub_self]
      have hf'_eval : Polynomial.eval₂ φ u f' = 0 := by
        dsimp only [f', g]
        rw [Polynomial.eval₂_sub, hf0, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C,
          hu, sub_self, zero_mul, sub_zero]
      have hf'_mem : f' ∈ Ideal.span {Polynomial.C a * Polynomial.X - Polynomial.C b} :=
        ih f' hf'_deg hf'_eval
      have hg_mem : g ∈ Ideal.span {Polynomial.C a * Polynomial.X - Polynomial.C b} :=
        Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      have hf_eq : f = f' + g := by dsimp only [f']; ring
      rw [hf_eq]
      exact Ideal.add_mem _ hf'_mem hg_mem
  exact hstrong f.natDegree f le_rfl hf

private lemma exists_perfectoid_untilt_of_perfect_complete {p : ℕ} [Fact p.Prime] {A S : Type u}
    [CommRing A] [TauCeti.Perfectoid.IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]
    {ξ : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A p) = Ideal.span {ξ})
    [CommRing S] [Nontrivial S] [CharP S p] [PerfectRing S p] (ι : PreTilt A p →+* S)
    (hS_reg : IsSMulRegular S (ι (ξ.coeff 0)))
    (hS_comp : IsAdicComplete (Ideal.span {ι (ξ.coeff 0)}) S) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Nontrivial A') (_ : Algebra A A')
      (_ : TauCeti.Perfectoid.IsIntegralPerfectoid p A') (_ : Fact ¬IsUnit (p : A'))
      (mkS : WittVector p S →+* A'),
      IsSMulRegular A' (p : A') ∧
      Function.Surjective mkS ∧
      RingHom.ker mkS = Ideal.span {WittVector.map ι ξ} ∧
      (∀ v : WittVector p (PreTilt A p),
        mkS (WittVector.map ι v) = algebraMap A A' (WittVector.fontaineTheta A p v)) := by
  let S₀ := PreTilt A p
  let tS : S := ι (ξ.coeff 0)
  have : IsAdicComplete (Ideal.span {tS}) S := hS_comp
  obtain ⟨_, hξ_dist, eA, heA_mk⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_converse_of_ker_fontaineTheta_eq_span hξ
  let ξ' : WittVector p S := WittVector.map ι ξ
  have hξ'_coeff0 : ξ'.coeff 0 = tS := WittVector.map_coeff ι ξ 0
  have hξ'_dist : ξ'.IsDistinguished := by
    rw [WittVector.isDistinguished_iff, WittVector.map_coeff]
    exact (WittVector.isDistinguished_iff.mp hξ_dist).map ι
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
      ((Ideal.Quotient.mk (Ideal.span {ξ'})).comp (WittVector.map ι))
      fun w hw ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hw
        rw [RingHom.comp_apply, map_mul, map_mul]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl :
          ξ' ∈ Ideal.span {ξ'})).symm ▸ by rw [zero_mul]).comp eA.symm.toRingHom
  let _ : Algebra A A' := mapAA'.toAlgebra
  have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {ξ'})) = Ideal.span {ξ'} :=
    Ideal.mk_ker
  refine ⟨A', inferInstance, hA'_nt, inferInstance, hA'_perf, hA'_notUnit,
    Ideal.Quotient.mk (Ideal.span {ξ'}), hA'_reg, Ideal.Quotient.mk_surjective, hker,
    fun v ↦ ?_⟩
  change Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.map ι v) =
    mapAA' (WittVector.fontaineTheta A p v)
  rw [← heA_mk v]
  simp only [mapAA', RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply]
  rfl

lemma untilt_frob_symm_pow {p : ℕ} [Fact p.Prime] {A' : Type u} [CommRing A']
    [TauCeti.Perfectoid.IsIntegralPerfectoid p A'] [Fact ¬IsUnit (p : A')]
    (s : PreTilt A' p) (k : ℕ) :
    (((_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k + 1] s).untilt) ^ p =
      ((_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k] s).untilt := by
  rw [← map_pow, Function.iterate_succ_apply', frobeniusEquiv_symm_pow_p]

lemma untilt_frob_symm_pow_pow {p : ℕ} [Fact p.Prime] {A' : Type u} [CommRing A']
    [TauCeti.Perfectoid.IsIntegralPerfectoid p A'] [Fact ¬IsUnit (p : A')]
    (s : PreTilt A' p) (m k : ℕ) :
    ((((_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k + 1] s).untilt) ^ m) ^ p =
      (((_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k] s).untilt) ^ m := by
  rw [← pow_mul, mul_comm m p, pow_mul, untilt_frob_symm_pow]

private lemma fracTower_charP_properties {p : ℕ} [Fact p.Prime] {S' : Type u}
    [CommRing S'] [CharP S' p] [PerfectRing S' p]
    {w g_tilt : S'} (hw_reg : IsSMulRegular S' w) (hw_comp : IsAdicComplete (Ideal.span {w}) S')
    (hS'w_nt : Nontrivial (S' ⧸ Ideal.span {w}))
    (hg_mod : IsSMulRegular (S' ⧸ Ideal.span {w}) (Ideal.Quotient.mk (Ideal.span {w}) g_tilt))
    {m : ℕ} (hm : 1 ≤ m)
    {g_k w_k : ℕ → S'}
    (hg_k : g_k = fun k ↦ (_root_.frobeniusEquiv S' p).symm^[k] g_tilt)
    (hw_k : w_k = fun k ↦ (_root_.frobeniusEquiv S' p).symm^[k] w)
    (hgk_pow : ∀ k, g_k (k + 1) ^ p = g_k k)
    (hwk_pow : ∀ k, ((w_k (k + 1)) ^ m) ^ p = (w_k k) ^ m) :
    let T_m := Ring.DirectLimit (FracStage g_k (fun k ↦ (w_k k) ^ m))
      (fun _ _ h ↦ fracTrans p g_k (fun k ↦ (w_k k) ^ m) hgk_pow hwk_pow h)
    let ι_Tm : S' →+* T_m :=
      (Ring.DirectLimit.of (FracStage g_k (fun k ↦ (w_k k) ^ m))
        (fun _ _ h ↦ fracTrans p g_k (fun k ↦ (w_k k) ^ m) hgk_pow hwk_pow h) 0).comp
        ((Ideal.Quotient.mk _).comp Polynomial.C)
    CharP T_m p ∧ PerfectRing T_m p ∧ IsSMulRegular T_m (ι_Tm w) ∧ ¬ IsUnit (ι_Tm w) := by
  subst hg_k hw_k
  intro T_m ι_Tm
  have hreg_all := regular_pair_of_perfect_complete hw_reg hw_comp hg_mod
  have : DirectedSystem (FracStage (fun k ↦ (_root_.frobeniusEquiv S' p).symm^[k] g_tilt)
      (fun k ↦ ((_root_.frobeniusEquiv S' p).symm^[k] w) ^ m))
      (fun _ _ h ↦ fracTrans p _ _ hgk_pow hwk_pow h) :=
    fracTrans_directed p _ _ hgk_pow hwk_pow
  let g_k (k : ℕ) : S' := (_root_.frobeniusEquiv S' p).symm^[k] g_tilt
  let w_k (k : ℕ) : S' := (_root_.frobeniusEquiv S' p).symm^[k] w
  let ofTm (k : ℕ) : FracStage g_k (fun k ↦ (w_k k) ^ m) k →+* T_m :=
    Ring.DirectLimit.of _ _ k
  have hι_Tm_stage : ∀ (k : ℕ) (s : S'),
      ofTm k (Ideal.Quotient.mk _ (Polynomial.C s)) = ι_Tm s := fun k s ↦ by
    have h0k : (0 : ℕ) ≤ k := Nat.zero_le k
    dsimp only [ι_Tm, RingHom.comp_apply, ofTm]
    rw [← Ring.DirectLimit.of_f (G := FracStage g_k (fun j ↦ (w_k j) ^ m))
      (f := fun _ _ h ↦ fracTrans p g_k (fun j ↦ (w_k j) ^ m) hgk_pow hwk_pow h) h0k,
      fracTrans_mk_C]

  let Lg := Localization.Away g_tilt
  have hg_reg : IsSMulRegular S' g_tilt := (hreg_all 0 m).1
  have hsub_nzd : Submonoid.powers g_tilt ≤ S'⁰ := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_left.mpr fun x hx ↦
      hg_reg.pow n (by simpa only [smul_eq_mul, mul_zero] using hx)
  have hLg_inj : Function.Injective (algebraMap S' Lg) := IsLocalization.injective Lg hsub_nzd
  have hgk_unit_Lg : ∀ k : ℕ, IsUnit (algebraMap S' Lg (g_k k)) := fun k ↦ by
    have hg_u : IsUnit (algebraMap S' Lg g_tilt) := IsLocalization.Away.algebraMap_isUnit g_tilt
    have hpow : (algebraMap S' Lg (g_k k)) ^ (p ^ k) = algebraMap S' Lg g_tilt := by
      have h1 := pow_p_iter_eq p g_k hgk_pow 0 k (Nat.zero_le k)
      rw [Nat.sub_zero] at h1
      rw [← map_pow, h1]
      rfl
    exact isUnit_of_dvd_unit
      (dvd_pow_self _ (Nat.ne_of_gt (Nat.one_le_pow k p (Fact.out : p.Prime).pos)))
      (hpow.symm ▸ hg_u)
  let invGk (k : ℕ) : Lg := ((hgk_unit_Lg k).unit⁻¹ : Lgˣ)
  have hinvGk : ∀ k : ℕ, algebraMap S' Lg (g_k k) * invGk k = 1 := fun k ↦ by
    dsimp only [invGk]
    exact (hgk_unit_Lg k).mul_val_inv
  let toLgStage (k : ℕ) : FracStage g_k (fun j ↦ (w_k j) ^ m) k →+* Lg :=
    Ideal.Quotient.lift _
      (Polynomial.eval₂RingHom (algebraMap S' Lg) (algebraMap S' Lg ((w_k k) ^ m) * invGk k))
      fun f hf ↦ by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
        rw [map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X]
        have hcancel : algebraMap S' Lg (g_k k) * (algebraMap S' Lg ((w_k k) ^ m) * invGk k) =
            algebraMap S' Lg ((w_k k) ^ m) := by
          rw [mul_left_comm, hinvGk, mul_one]
        rw [hcancel, sub_self, zero_mul]
  have htoLg_compat : ∀ (i j : ℕ) (hij : i ≤ j) (x : FracStage g_k (fun k ↦ (w_k k) ^ m) i),
      toLgStage j (fracTrans p g_k (fun k ↦ (w_k k) ^ m) hgk_pow hwk_pow hij x) =
        toLgStage i x := by
    intro i j hij x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, fracTrans_mk_C,
        fracTrans_mk_X]
      have hC : ∀ k, toLgStage k (Ideal.Quotient.mk _ (Polynomial.C c)) = algebraMap S' Lg c :=
        fun _ ↦ by simp [toLgStage]
      rw [hC j, hC i]
      congr 2
      have hX : ∀ k, toLgStage k (Ideal.Quotient.mk _ Polynomial.X) =
          algebraMap S' Lg ((w_k k) ^ m) * invGk k := fun _ ↦ by simp [toLgStage]
      rw [hX j, hX i]
      apply (hgk_unit_Lg i).mul_left_cancel
      have hgi_pow : algebraMap S' Lg (g_k i) = algebraMap S' Lg (g_k j) ^ (p ^ (j - i)) := by
        rw [← map_pow, pow_p_iter_eq p g_k hgk_pow i j hij]
      have hwi_pow : algebraMap S' Lg ((w_k i) ^ m) =
          algebraMap S' Lg ((w_k j) ^ m) ^ (p ^ (j - i)) := by
        rw [← map_pow, pow_p_iter_eq p (fun k ↦ (w_k k) ^ m) hwk_pow i j hij]
      have hL : algebraMap S' Lg (g_k j) ^ (p ^ (j - i)) *
          (algebraMap S' Lg ((w_k j) ^ m) * invGk j) ^ (p ^ (j - i)) =
          algebraMap S' Lg ((w_k j) ^ m) ^ (p ^ (j - i)) := by
        rw [← mul_pow, mul_left_comm, hinvGk, mul_one]
      have hR : algebraMap S' Lg (g_k i) * (algebraMap S' Lg ((w_k i) ^ m) * invGk i) =
          algebraMap S' Lg ((w_k i) ^ m) := by
        rw [mul_left_comm, hinvGk, mul_one]
      rw [hR, hgi_pow, hL, hwi_pow]
  let toLg : T_m →+* Lg := Ring.DirectLimit.lift _ _ Lg toLgStage htoLg_compat
  have htoLg_inj : Function.Injective toLg := by
    refine (injective_iff_map_eq_zero toLg).mpr fun x hx ↦ ?_
    obtain ⟨k, y, rfl⟩ := Ring.DirectLimit.exists_of x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hf0 : Polynomial.eval₂ (algebraMap S' Lg)
        (algebraMap S' Lg ((w_k k) ^ m) * invGk k) f = 0 := by
      have h1 := hx
      dsimp only [toLg] at h1
      rw [Ring.DirectLimit.lift_of] at h1
      dsimp only [toLgStage] at h1
      rw [Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom] at h1
      exact h1
    have hmul_u : algebraMap S' Lg (g_k k) * (algebraMap S' Lg ((w_k k) ^ m) * invGk k) =
        algebraMap S' Lg ((w_k k) ^ m) := by
      rw [mul_left_comm, hinvGk, mul_one]
    have hmem := ker_eval_frac_eq_span (hreg_all k m).2
      (algebraMap S' Lg) hLg_inj _ hmul_u f hf0
    let gen : Polynomial S' := Polynomial.C (g_k k) * Polynomial.X - Polynomial.C ((w_k k) ^ m)
    have hmk0 : Ideal.Quotient.mk (Ideal.span {gen}) f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [hmk0, map_zero]
  have hLg_charP : CharP Lg p := ⟨fun n ↦ by
    rw [← map_natCast (algebraMap S' Lg), ← map_zero (algebraMap S' Lg), hLg_inj.eq_iff,
      CharP.cast_eq_zero_iff S' p]⟩
  have hTm_charP : CharP T_m p := ⟨fun n ↦ by
    rw [← htoLg_inj.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff Lg p]⟩
  have hTm_perf : PerfectRing T_m p := by
    have hLg_red : ∀ x : Lg, x ^ p = 0 → x = 0 := by
      intro x hx
      obtain ⟨⟨a, ⟨_, N, rfl⟩⟩, hsurj⟩ :=
        IsLocalization.surj (Submonoid.powers g_tilt) x
      dsimp only at hsurj
      have hap : a ^ p = 0 := hLg_inj (by
        rw [map_pow, map_zero, ← hsurj, mul_pow, hx, zero_mul])
      have ha0 : a = 0 := injective_frobenius S' p (by rw [frobenius_def, frobenius_def, hap,
        zero_pow (Fact.out : p.Prime).ne_zero])
      have hxu : x * algebraMap S' Lg g_tilt ^ N = 0 := by
        rw [← map_pow, hsurj, ha0, map_zero]
      exact ((IsLocalization.Away.algebraMap_isUnit (S := Lg) g_tilt).pow N).mul_right_cancel
        (by rw [zero_mul]; exact hxu)
    have hbi : Function.Bijective (frobenius T_m p) := by
      constructor
      · intro x y hxy
        rw [frobenius_def, frobenius_def] at hxy
        have h0 : (toLg (x - y)) ^ p = 0 := by
          rw [← map_pow, sub_pow_char, sub_eq_zero.mpr hxy, map_zero]
        exact sub_eq_zero.mp (htoLg_inj (by rw [map_zero]; exact hLg_red _ h0))
      · intro x
        obtain ⟨k, y, rfl⟩ := Ring.DirectLimit.exists_of x
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
        induction f using Polynomial.induction_on' with
        | add f₁ f₂ h₁ h₂ =>
          obtain ⟨a₁, ha₁⟩ := h₁
          obtain ⟨a₂, ha₂⟩ := h₂
          exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂, ← map_add, ← map_add]⟩
        | monomial n c =>
          obtain ⟨d, hd⟩ := surjective_frobenius S' p c
          rw [frobenius_def] at hd
          refine ⟨ι_Tm d * (ofTm (k + 1) (Ideal.Quotient.mk _ Polynomial.X)) ^ n, ?_⟩
          rw [frobenius_def, mul_pow, ← map_pow, hd, ← hι_Tm_stage k c, ← pow_mul,
            mul_comm n p, pow_mul]
          have hstep : ofTm (k + 1) (Ideal.Quotient.mk _ Polynomial.X) ^ p =
              ofTm k (Ideal.Quotient.mk _ Polynomial.X) := by
            have hle : k ≤ k + 1 := Nat.le_succ k
            rw [← map_pow, ← map_pow,
              ← Ring.DirectLimit.of_f (G := FracStage g_k (fun j ↦ (w_k j) ^ m))
              (f := fun _ _ h ↦ fracTrans p g_k (fun j ↦ (w_k j) ^ m) hgk_pow hwk_pow h) hle,
              fracTrans_mk_X, Nat.add_sub_cancel_left, pow_one]
          rw [hstep, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
            Polynomial.C_mul_X_pow_eq_monomial]
    exact ⟨hbi⟩
  have hTm_w_reg : IsSMulRegular T_m (ι_Tm w) := by
    intro x y hxy
    apply htoLg_inj
    have hcomp : toLg (ι_Tm w) = algebraMap S' Lg w := by
      dsimp only [ι_Tm, RingHom.comp_apply, ofTm, toLg]
      rw [Ring.DirectLimit.lift_of]
      dsimp only [toLgStage]
      rw [Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    have hw_Lg_reg : IsSMulRegular Lg (algebraMap S' Lg w) := by
      intro a b hab
      obtain ⟨⟨s₁, ⟨_, N₁, rfl⟩⟩, hs₁⟩ :=
        IsLocalization.surj (Submonoid.powers g_tilt) a
      obtain ⟨⟨s₂, ⟨_, N₂, rfl⟩⟩, hs₂⟩ :=
        IsLocalization.surj (Submonoid.powers g_tilt) b
      dsimp only at hs₁ hs₂
      have heq_S : g_tilt ^ N₂ * s₁ = g_tilt ^ N₁ * s₂ := by
        apply hw_reg
        apply hLg_inj
        change algebraMap S' Lg (w * (g_tilt ^ N₂ * s₁)) =
          algebraMap S' Lg (w * (g_tilt ^ N₁ * s₂))
        rw [map_mul, map_mul, map_mul, map_mul, ← hs₁, ← hs₂]
        have hab' : algebraMap S' Lg w * a = algebraMap S' Lg w * b := hab
        calc algebraMap S' Lg w *
              (algebraMap S' Lg (g_tilt ^ N₂) * (a * algebraMap S' Lg (g_tilt ^ N₁)))
            = (algebraMap S' Lg w * a) * algebraMap S' Lg (g_tilt ^ N₂) *
                algebraMap S' Lg (g_tilt ^ N₁) := by ring
          _ = (algebraMap S' Lg w * b) * algebraMap S' Lg (g_tilt ^ N₂) *
                algebraMap S' Lg (g_tilt ^ N₁) := by rw [hab']
          _ = algebraMap S' Lg w * (algebraMap S' Lg (g_tilt ^ N₁) *
                (b * algebraMap S' Lg (g_tilt ^ N₂))) := by ring
      have hu12 : IsUnit (algebraMap S' Lg (g_tilt ^ N₁) * algebraMap S' Lg (g_tilt ^ N₂)) := by
        rw [map_pow, map_pow]
        exact ((IsLocalization.Away.algebraMap_isUnit (S := Lg) g_tilt).pow N₁).mul
          ((IsLocalization.Away.algebraMap_isUnit (S := Lg) g_tilt).pow N₂)
      apply hu12.mul_right_cancel
      have h1 := congrArg (algebraMap S' Lg) heq_S
      rw [map_mul, map_mul, ← hs₁, ← hs₂] at h1
      calc a * (algebraMap S' Lg (g_tilt ^ N₁) * algebraMap S' Lg (g_tilt ^ N₂))
          = algebraMap S' Lg (g_tilt ^ N₂) * (a * algebraMap S' Lg (g_tilt ^ N₁)) := by ring
        _ = algebraMap S' Lg (g_tilt ^ N₁) * (b * algebraMap S' Lg (g_tilt ^ N₂)) := h1
        _ = b * (algebraMap S' Lg (g_tilt ^ N₁) * algebraMap S' Lg (g_tilt ^ N₂)) := by ring
    apply hw_Lg_reg
    change algebraMap S' Lg w * toLg x = algebraMap S' Lg w * toLg y
    rw [← hcomp, ← map_mul, ← map_mul]
    exact congrArg toLg hxy
  have hTm_w_notUnit : ¬ IsUnit (ι_Tm w) := by
    rintro ⟨u, hu⟩
    obtain ⟨k₀, y₀, hy₀⟩ := Ring.DirectLimit.exists_of ((u⁻¹ : T_mˣ) : T_m)
    have hzero : ofTm k₀ (Ideal.Quotient.mk _ (Polynomial.C w) * y₀ - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hι_Tm_stage k₀ w, hy₀, ← hu, Units.mul_inv, sub_self]
    obtain ⟨k₁, hk₀₁, hk₁⟩ := Ring.DirectLimit.of.zero_exact hzero
    have hk_eq : Ideal.Quotient.mk _ (Polynomial.C w) *
        fracTrans p g_k (fun j ↦ (w_k j) ^ m) hgk_pow hwk_pow hk₀₁ y₀ = 1 := by
      rw [map_sub, map_one, map_mul, fracTrans_mk_C] at hk₁
      exact sub_eq_zero.mp hk₁

    let eval0 : FracStage g_k (fun j ↦ (w_k j) ^ m) k₁ →+* S' ⧸ Ideal.span {w_k k₁} :=
      Ideal.Quotient.lift _
        (Polynomial.eval₂RingHom (Ideal.Quotient.mk (Ideal.span {w_k k₁})) 0)
        fun f hf ↦ by
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
          rw [map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub,
            Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C,
            Polynomial.eval₂_X, mul_zero, zero_sub, map_pow,
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl :
              w_k k₁ ∈ Ideal.span {w_k k₁}),
            zero_pow (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hm)), neg_zero, zero_mul]
    have h01 : (0 : S' ⧸ Ideal.span {w_k k₁}) = 1 := by
      have h1 := congrArg eval0 hk_eq
      rw [map_mul, map_one] at h1
      have hw0 : eval0 (Ideal.Quotient.mk _ (Polynomial.C w)) = 0 := by
        dsimp only [eval0]
        rw [Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        have hw_pow : w = (w_k k₁) ^ (p ^ k₁) := by
          have h := pow_p_iter_eq p w_k (fun j ↦ by
            dsimp only [w_k]; rw [Function.iterate_succ_apply', frobeniusEquiv_symm_pow_p])
            0 k₁ (Nat.zero_le k₁)
          rw [Nat.sub_zero] at h
          exact h.symm
        rw [hw_pow, map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl :
          w_k k₁ ∈ Ideal.span {w_k k₁}),
          zero_pow (Nat.ne_of_gt (Nat.pow_pos (Fact.out : p.Prime).pos))]
      rw [hw0, zero_mul] at h1
      exact h1
    let e : S' ≃+* S' := (_root_.frobeniusEquiv S' p) ^ k₁
    have he_w : e (w_k k₁) = w := by
      have he_eq : ∀ s : S', e s = s ^ (p ^ k₁) := by
        intro s
        change ((_root_.frobeniusEquiv S' p) ^ k₁) s = s ^ (p ^ k₁)
        clear h01 hk_eq hk₁ hk₀₁ eval0
        induction k₁ with
        | zero => simp
        | succ n ih =>
          rw [pow_succ']
          change (_root_.frobeniusEquiv S' p) (((_root_.frobeniusEquiv S' p) ^ n) s) =
            s ^ (p ^ (n + 1))
          rw [ih]
          change (s ^ (p ^ n)) ^ p = s ^ (p ^ (n + 1))
          rw [← pow_mul, pow_succ]
      rw [he_eq]
      have h := pow_p_iter_eq p w_k (fun j ↦ by
        dsimp only [w_k]; rw [Function.iterate_succ_apply', frobeniusEquiv_symm_pow_p])
        0 k₁ (Nat.zero_le k₁)
      rw [Nat.sub_zero] at h
      exact h
    let eQ : (S' ⧸ Ideal.span {w_k k₁}) ≃+* (S' ⧸ Ideal.span {w}) :=
      Ideal.quotientEquiv _ _ e (by
        rw [Ideal.map_span, Set.image_singleton]
        change Ideal.span {w} = Ideal.span {e (w_k k₁)}
        rw [he_w])
    have : (0 : S' ⧸ Ideal.span {w}) = 1 := by
      rw [← map_zero eQ, h01, map_one]
    exact zero_ne_one this
  exact ⟨hTm_charP, hTm_perf, hTm_w_reg, hTm_w_notUnit⟩

private lemma exists_charP_fraction_limit {p : ℕ} [Fact p.Prime] {A' : Type u}
    [CommRing A'] [TauCeti.Perfectoid.IsIntegralPerfectoid p A']
    [Fact ¬IsUnit (p : A')] (hA'p : IsSMulRegular A' (p : A'))
    {ξ : WittVector p (PreTilt A' p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A' p) = Ideal.span {ξ})
    {g_tilt : PreTilt A' p}
    (hg_mod : IsSMulRegular (PreTilt A' p ⧸ Ideal.span {ξ.coeff 0})
      (Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) g_tilt))
    {m : ℕ} (hm : 1 ≤ m) :
    let w_k (k : ℕ) : PreTilt A' p :=
      (_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k] (ξ.coeff 0)
    let g_k (k : ℕ) : PreTilt A' p :=
      (_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k] g_tilt
    let ϖ_k (k : ℕ) : A' := (w_k k).untilt
    let g_r (k : ℕ) : A' := (g_k k).untilt
    let C_inf := Ring.DirectLimit (FracStage g_r (fun k ↦ (ϖ_k k) ^ m))
      (fun _ _ h ↦ fracTrans p g_r (fun k ↦ (ϖ_k k) ^ m)
        (untilt_frob_symm_pow g_tilt) (untilt_frob_symm_pow_pow (ξ.coeff 0) m) h)
    let ι_C : A' →+* C_inf :=
      (Ring.DirectLimit.of (FracStage g_r (fun k ↦ (ϖ_k k) ^ m))
        (fun _ _ h ↦ fracTrans p g_r (fun k ↦ (ϖ_k k) ^ m)
          (untilt_frob_symm_pow g_tilt) (untilt_frob_symm_pow_pow (ξ.coeff 0) m) h) 0).comp
        ((Ideal.Quotient.mk _).comp Polynomial.C)
    ∃ (T_m : Type u) (_ : CommRing T_m) (_ : CharP T_m p) (_ : PerfectRing T_m p)
      (ι_Tm : PreTilt A' p →+* T_m) (X0 : T_m)
      (f₀ : T_m →+* C_inf ⧸ Ideal.span {(p : C_inf)}),
      IsSMulRegular T_m (ι_Tm (ξ.coeff 0)) ∧
      ¬ IsUnit (ι_Tm (ξ.coeff 0)) ∧
      ι_Tm g_tilt * X0 = (ι_Tm (ξ.coeff 0)) ^ m ∧
      ∀ s : PreTilt A' p,
        f₀ (ι_Tm s) = Ideal.Quotient.mk (Ideal.span {(p : C_inf)}) (ι_C s.untilt) := by
  intro w_k g_k ϖ_k g_r C_inf ι_C
  have hgr_pow : ∀ k, g_r (k + 1) ^ p = g_r k := untilt_frob_symm_pow g_tilt
  have hϖm_pow : ∀ k, ((ϖ_k (k + 1)) ^ m) ^ p = (ϖ_k k) ^ m :=
    untilt_frob_symm_pow_pow (ξ.coeff 0) m
  let S' := PreTilt A' p
  let w : S' := ξ.coeff 0
  obtain ⟨hw_comp, hξ_dist, eA', _⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_converse_of_ker_fontaineTheta_eq_span hξ
  have hw_reg : IsSMulRegular S' w :=
    isSMulRegular_coeff_zero_of_ker_fontaineTheta hA'p hξ
  have hS'w_nt : Nontrivial (S' ⧸ Ideal.span {w}) := by
    have : Nontrivial (ModP A' p) := inferInstance
    let eMod : ModP (WittVector p S' ⧸ Ideal.span {ξ}) p ≃+* S' ⧸ Ideal.span {w} :=
      hξ_dist.modPQuotientEquiv
    let hModA : ModP (WittVector p S' ⧸ Ideal.span {ξ}) p ≃+* ModP A' p :=
      Ideal.quotientEquiv _ _ eA' (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
    exact (hModA.symm.trans eMod).symm.toEquiv.nontrivial
  have hgk_pow : ∀ k, g_k (k + 1) ^ p = g_k k := fun k ↦ by
    dsimp only [g_k]; rw [Function.iterate_succ_apply', frobeniusEquiv_symm_pow_p]
  have hwk_pow : ∀ k, ((w_k (k + 1)) ^ m) ^ p = (w_k k) ^ m := fun k ↦ by
    dsimp only [w_k]; rw [← pow_mul, mul_comm m p, pow_mul, Function.iterate_succ_apply',
      frobeniusEquiv_symm_pow_p]
  have : DirectedSystem (FracStage g_k (fun k ↦ (w_k k) ^ m))
      (fun _ _ h ↦ fracTrans p g_k (fun k ↦ (w_k k) ^ m) hgk_pow hwk_pow h) :=
    fracTrans_directed p g_k (fun k ↦ (w_k k) ^ m) hgk_pow hwk_pow
  have : DirectedSystem (FracStage g_r (fun k ↦ (ϖ_k k) ^ m))
      (fun _ _ h ↦ fracTrans p g_r (fun k ↦ (ϖ_k k) ^ m) hgr_pow hϖm_pow h) :=
    fracTrans_directed p g_r (fun k ↦ (ϖ_k k) ^ m) hgr_pow hϖm_pow
  let T_m := Ring.DirectLimit (FracStage g_k (fun k ↦ (w_k k) ^ m))
    (fun _ _ h ↦ fracTrans p g_k (fun k ↦ (w_k k) ^ m) hgk_pow hwk_pow h)
  let ofTm (k : ℕ) : FracStage g_k (fun k ↦ (w_k k) ^ m) k →+* T_m :=
    Ring.DirectLimit.of _ _ k
  let ι_Tm : S' →+* T_m := (ofTm 0).comp ((Ideal.Quotient.mk _).comp Polynomial.C)
  obtain ⟨hTm_charP, hTm_perf, hTm_w_reg, hTm_w_notUnit⟩ :=
    fracTower_charP_properties hw_reg hw_comp hS'w_nt hg_mod hm rfl rfl hgk_pow hwk_pow
  let X0 : T_m := ofTm 0 (Ideal.Quotient.mk _ Polynomial.X)
  have hmul_Tm : ι_Tm g_tilt * X0 = (ι_Tm w) ^ m := by
    change ofTm 0 (Ideal.Quotient.mk _ (Polynomial.C (g_k 0))) *
        ofTm 0 (Ideal.Quotient.mk _ Polynomial.X) =
      (ofTm 0 (Ideal.Quotient.mk _ (Polynomial.C (w_k 0)))) ^ m
    rw [← map_mul, ← map_mul, ← map_pow, ← map_pow, ← map_pow]
    congr 1
    apply Ideal.Quotient.eq.mpr
    exact Ideal.subset_span rfl
  let ofC (k : ℕ) : FracStage g_r (fun j ↦ (ϖ_k j) ^ m) k →+* C_inf :=
    Ring.DirectLimit.of _ _ k
  have hι_C_stage : ∀ (k : ℕ) (x : A'),
      ofC k (Ideal.Quotient.mk _ (Polynomial.C x)) = ι_C x := fun k x ↦ by
    have h0k : (0 : ℕ) ≤ k := Nat.zero_le k
    dsimp only [ι_C, RingHom.comp_apply, ofC]
    rw [← Ring.DirectLimit.of_f (G := FracStage g_r (fun j ↦ (ϖ_k j) ^ m))
      (f := fun _ _ h ↦ fracTrans p g_r (fun j ↦ (ϖ_k j) ^ m) hgr_pow hϖm_pow h) h0k,
      fracTrans_mk_C]
  let mkCp : C_inf →+* C_inf ⧸ Ideal.span {(p : C_inf)} := Ideal.Quotient.mk _
  let φ_S : S' →+* C_inf ⧸ Ideal.span {(p : C_inf)} :=
    (Ideal.quotientMap (Ideal.span {(p : C_inf)}) ι_C fun a ha ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [Ideal.mem_comap, map_mul, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)).comp (PreTilt.coeff 0)
  have hφ_S_eq : ∀ s : S', φ_S s = mkCp (ι_C s.untilt) := fun s ↦ by
    have hc : PreTilt.coeff 0 s = Ideal.Quotient.mk (Ideal.span {(p : A')}) s.untilt := by
      rw [← WittVector.fontaineTheta_teichmuller (R := A') (p := p) s,
        WittVector.mk_fontaineTheta, WittVector.teichmuller_coeff_zero]
    dsimp only [φ_S, RingHom.comp_apply]
    rw [hc]; rfl
  let fStage (k : ℕ) :
      FracStage g_k (fun j ↦ (w_k j) ^ m) k →+* C_inf ⧸ Ideal.span {(p : C_inf)} :=
    Ideal.Quotient.lift _
      (Polynomial.eval₂RingHom φ_S (mkCp (ofC k (Ideal.Quotient.mk _ Polynomial.X))))
      fun q hq ↦ by
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
        have hwm : ((w_k k) ^ m).untilt = (ϖ_k k) ^ m := map_pow _ _ _
        rw [map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X,
          hφ_S_eq, hφ_S_eq, hwm, ← hι_C_stage k (g_r k), ← hι_C_stage k ((ϖ_k k) ^ m),
          ← map_mul, ← map_sub, ← map_mul, ← map_sub, ← map_mul, ← map_sub]
        have h0 : Ideal.Quotient.mk
            (Ideal.span {Polynomial.C (g_r k) * Polynomial.X - Polynomial.C ((ϖ_k k) ^ m)})
            (Polynomial.C (g_r k) * Polynomial.X - Polynomial.C ((ϖ_k k) ^ m)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [h0, map_zero, map_zero, zero_mul]
  have hfStage_compat : ∀ (i j : ℕ) (hij : i ≤ j)
      (x : FracStage g_k (fun k ↦ (w_k k) ^ m) i),
      fStage j (fracTrans p g_k (fun k ↦ (w_k k) ^ m) hgk_pow hwk_pow hij x) = fStage i x := by
    intro i j hij x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, fracTrans_mk_C,
        fracTrans_mk_X]
      have hC : ∀ k, fStage k (Ideal.Quotient.mk _ (Polynomial.C c)) = φ_S c :=
        fun _ ↦ by simp [fStage]
      have hX : ∀ k, fStage k (Ideal.Quotient.mk _ Polynomial.X) =
          mkCp (ofC k (Ideal.Quotient.mk _ Polynomial.X)) := fun _ ↦ by simp [fStage]
      rw [hC j, hC i, hX j, hX i]
      congr 2
      rw [← map_pow, ← map_pow, ← map_pow]
      have hof := Ring.DirectLimit.of_f (G := FracStage g_r (fun k ↦ (ϖ_k k) ^ m))
        (f := fun _ _ h ↦ fracTrans p g_r (fun k ↦ (ϖ_k k) ^ m) hgr_pow hϖm_pow h) hij
        (Ideal.Quotient.mk _ Polynomial.X)
      rw [fracTrans_mk_X] at hof
      rw [hof]
  let f₀ : T_m →+* C_inf ⧸ Ideal.span {(p : C_inf)} :=
    Ring.DirectLimit.lift _ _ _ fStage hfStage_compat
  have hf₀_compat : ∀ s : S', f₀ (ι_Tm s) = mkCp (ι_C s.untilt) := fun s ↦ by
    dsimp only [f₀, ι_Tm, RingHom.comp_apply, ofTm]
    rw [Ring.DirectLimit.lift_of]
    dsimp only [fStage]
    rw [Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact hφ_S_eq s
  exact ⟨T_m, inferInstance, hTm_charP, hTm_perf, ι_Tm, X0, f₀,
    hTm_w_reg, hTm_w_notUnit, hmul_Tm, hf₀_compat⟩

private lemma exists_complete_charP_of_limit {p : ℕ} [Fact p.Prime] {A' C T_m : Type u}
    [CommRing A'] [TauCeti.Perfectoid.IsIntegralPerfectoid p A'] [Fact ¬IsUnit (p : A')]
    {ξ : WittVector p (PreTilt A' p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A' p) = Ideal.span {ξ})
    {g_tilt : PreTilt A' p} {m : ℕ}
    [CommRing C] (ι_C : A' →+* C)
    [CommRing T_m] [CharP T_m p] [PerfectRing T_m p]
    (ι_Tm : PreTilt A' p →+* T_m) (X0 : T_m)
    (f₀ : T_m →+* C ⧸ Ideal.span {(p : C)})
    (hTm_w_reg : IsSMulRegular T_m (ι_Tm (ξ.coeff 0)))
    (hTm_w_notUnit : ¬ IsUnit (ι_Tm (ξ.coeff 0)))
    (hmul_Tm : ι_Tm g_tilt * X0 = (ι_Tm (ξ.coeff 0)) ^ m)
    (hf₀_compat : ∀ s : PreTilt A' p,
      f₀ (ι_Tm s) = Ideal.Quotient.mk (Ideal.span {(p : C)}) (ι_C s.untilt)) :
    ∃ (S_m : Type u) (_ : CommRing S_m) (_ : Nontrivial S_m) (_ : CharP S_m p)
      (_ : PerfectRing S_m p) (ι_Sm : PreTilt A' p →+* S_m) (U0 : S_m)
      (f : S_m →+* C ⧸ Ideal.span {(p : C)}),
      IsSMulRegular S_m (ι_Sm (ξ.coeff 0)) ∧
      IsAdicComplete (Ideal.span {ι_Sm (ξ.coeff 0)}) S_m ∧
      ι_Sm g_tilt * U0 = (ι_Sm (ξ.coeff 0)) ^ m ∧
      ∀ s : PreTilt A' p,
        f (ι_Sm s) = Ideal.Quotient.mk (Ideal.span {(p : C)}) (ι_C s.untilt) := by
  let w : PreTilt A' p := ξ.coeff 0
  have : Nontrivial (T_m ⧸ Ideal.span {ι_Tm w}) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
      rw [Ideal.span_singleton_eq_top] at htop
      exact hTm_w_notUnit htop
  let S_m := principalCompletion (ι_Tm w)
  obtain ⟨hSm_nt, hSm_charP, hSm_perf, hSm_reg, hSm_comp, _⟩ :=
    principalCompletion_properties (p := p) (S₁ := T_m) (t := ι_Tm w) hTm_w_reg
  let toSm : T_m →+* S_m := toPrincipalCompletion (ι_Tm w)
  let ι_Sm : PreTilt A' p →+* S_m := toSm.comp ι_Tm
  let U0 : S_m := toSm X0
  have hmul_Sm : ι_Sm g_tilt * U0 = (ι_Sm w) ^ m :=
    (map_mul toSm _ _).symm.trans ((congrArg toSm hmul_Tm).trans (map_pow toSm _ _))
  have hf₀_w : f₀ (ι_Tm w) = 0 := by
    rw [hf₀_compat w, Ideal.Quotient.eq_zero_iff_mem]
    have hξ_dist : ξ.IsDistinguished :=
      TauCeti.Perfectoid.IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hξ
    obtain ⟨u, hu⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ_dist
    have hθξ : WittVector.fontaineTheta A' p ξ = 0 :=
      RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)
    have h2 := congrArg (WittVector.fontaineTheta A' p) hu
    rw [hθξ, map_add, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast] at h2
    have hw_eq : w.untilt =
        -(WittVector.fontaineTheta A' p (u : WittVector p (PreTilt A' p))) * (p : A') := by
      linear_combination -h2
    rw [hw_eq, map_mul ι_C, map_natCast ι_C]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  let f₁ : (T_m ⧸ Ideal.span {ι_Tm w ^ 1}) →+* C ⧸ Ideal.span {(p : C)} :=
    Ideal.Quotient.lift (Ideal.span {ι_Tm w ^ 1}) f₀ fun x hx ↦ by
      rw [pow_one] at hx
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_mul, hf₀_w, zero_mul]
  let f : S_m →+* C ⧸ Ideal.span {(p : C)} :=
    f₁.comp (principalCompletionProj (ι_Tm w) 1)
  have hf_compat : ∀ s : PreTilt A' p,
      f (ι_Sm s) = Ideal.Quotient.mk (Ideal.span {(p : C)}) (ι_C s.untilt) := fun s ↦ by
    have hproj : principalCompletionProj (ι_Tm w) 1 (toSm (ι_Tm s)) =
        Ideal.Quotient.mk (Ideal.span {ι_Tm w ^ 1}) (ι_Tm s) := rfl
    change f₁ (principalCompletionProj (ι_Tm w) 1 (toSm (ι_Tm s))) = _
    rw [hproj]
    dsimp only [f₁]
    rw [Ideal.Quotient.lift_mk]
    exact hf₀_compat s
  exact ⟨S_m, inferInstance, hSm_nt, hSm_charP, hSm_perf, ι_Sm, U0, f,
    hSm_reg, hSm_comp, hmul_Sm, hf_compat⟩

private lemma exists_perfectoid_with_mod_map_of_limit {p : ℕ} [Fact p.Prime] {A' C T_m : Type u}
    [CommRing A'] [TauCeti.Perfectoid.IsIntegralPerfectoid p A'] [Fact ¬IsUnit (p : A')]
    {ξ : WittVector p (PreTilt A' p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A' p) = Ideal.span {ξ})
    {g_tilt : PreTilt A' p} {m M : ℕ} (hM : 1 ≤ M)
    [CommRing C] (ι_C : A' →+* C)
    [CommRing T_m] [CharP T_m p] [PerfectRing T_m p]
    (ι_Tm : PreTilt A' p →+* T_m) (X0 : T_m)
    (f₀ : T_m →+* C ⧸ Ideal.span {(p : C)})
    (hTm_w_reg : IsSMulRegular T_m (ι_Tm (ξ.coeff 0)))
    (hTm_w_notUnit : ¬ IsUnit (ι_Tm (ξ.coeff 0)))
    (hmul_Tm : ι_Tm g_tilt * X0 = (ι_Tm (ξ.coeff 0)) ^ m)
    (hf₀_compat : ∀ s : PreTilt A' p,
      f₀ (ι_Tm s) = Ideal.Quotient.mk (Ideal.span {(p : C)}) (ι_C s.untilt)) :
    ∃ (A'_m : Type u) (_ : CommRing A'_m) (_ : Nontrivial A'_m) (_ : Algebra A' A'_m)
      (_ : TauCeti.Perfectoid.IsIntegralPerfectoid p A'_m) (_ : Fact ¬IsUnit (p : A'_m))
      (u₀ : A'_m) (ψ : A'_m →+* C ⧸ Ideal.span {(p : C)} ^ M),
      IsSMulRegular A'_m (p : A'_m) ∧
      algebraMap A' A'_m g_tilt.untilt * u₀ = (algebraMap A' A'_m (ξ.coeff 0).untilt) ^ m ∧
      (∀ x : A', ψ (algebraMap A' A'_m x) =
        Ideal.Quotient.mk (Ideal.span {(p : C)} ^ M) (ι_C x)) := by
  obtain ⟨S_m, _, _, _, _, ι_Sm, U0, f, hSm_reg, hSm_comp, hmul_Sm, hf_compat⟩ :=
    exists_complete_charP_of_limit hξ ι_C ι_Tm X0 f₀ hTm_w_reg hTm_w_notUnit hmul_Tm hf₀_compat
  obtain ⟨A'_m, _, hA'm_nt, _, hA'm_perf, hA'm_notUnit, mkS, hA'm_reg, hmkS_surj, hmkS_ker,
    hmkS_theta⟩ := exists_perfectoid_untilt_of_perfect_complete hξ ι_Sm hSm_reg hSm_comp
  let u₀ : A'_m := mkS (WittVector.teichmuller p U0)
  have hu₀_eq : algebraMap A' A'_m g_tilt.untilt * u₀ =
      (algebraMap A' A'_m (ξ.coeff 0).untilt) ^ m := by
    have hg_eval : algebraMap A' A'_m g_tilt.untilt =
        mkS (WittVector.teichmuller p (ι_Sm g_tilt)) := by
      rw [← WittVector.fontaineTheta_teichmuller (R := A') (p := p) g_tilt, ← hmkS_theta,
        WittVector.map_teichmuller]
    have hw_eval : algebraMap A' A'_m (ξ.coeff 0).untilt =
        mkS (WittVector.teichmuller p (ι_Sm (ξ.coeff 0))) := by
      rw [← WittVector.fontaineTheta_teichmuller (R := A') (p := p) (ξ.coeff 0), ← hmkS_theta,
        WittVector.map_teichmuller]
    rw [hg_eval, hw_eval, ← map_mul, ← map_pow, ← map_mul (WittVector.teichmuller p),
      ← map_pow (WittVector.teichmuller p), hmul_Sm]
  obtain ⟨Φ, hΦ⟩ := exists_modPPow_hom_from_witt ι_C ι_Sm f hf_compat (M - 1)
  have hM_eq : (M - 1) + 1 = M := Nat.sub_add_cancel hM
  let eM : (C ⧸ Ideal.span {(p : C)} ^ ((M - 1) + 1)) ≃+*
      (C ⧸ Ideal.span {(p : C)} ^ M) := Ideal.quotEquivOfEq (by rw [hM_eq])
  let Φ' : WittVector p S_m →+* C ⧸ Ideal.span {(p : C)} ^ M := eM.toRingHom.comp Φ
  have hΦ'_eq : ∀ v : WittVector p (PreTilt A' p),
      Φ' (WittVector.map ι_Sm v) =
        Ideal.Quotient.mk (Ideal.span {(p : C)} ^ M) (ι_C (WittVector.fontaineTheta A' p v)) :=
    fun v ↦ by
      simp only [Φ', RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hΦ v]
      exact Ideal.quotEquivOfEq_mk (by rw [hM_eq]) _
  have hker_le : RingHom.ker mkS ≤ RingHom.ker Φ' := by
    rw [hmkS_ker, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hΦ'_eq ξ]
    have hθξ : WittVector.fontaineTheta A' p ξ = 0 :=
      RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)
    rw [hθξ, map_zero, map_zero]
  let ψ : A'_m →+* C ⧸ Ideal.span {(p : C)} ^ M :=
    RingHom.liftOfSurjective mkS hmkS_surj ⟨Φ', hker_le⟩
  refine ⟨A'_m, inferInstance, hA'm_nt, inferInstance, hA'm_perf, hA'm_notUnit, u₀, ψ,
    hA'm_reg, hu₀_eq, fun x ↦ ?_⟩
  obtain ⟨v, rfl⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
    (p := p) (A := A') x
  rw [← hmkS_theta v]
  exact (RingHom.liftOfSurjective_comp_apply mkS hmkS_surj ⟨Φ', hker_le⟩ _).trans (hΦ'_eq v)

theorem exists_invert_g_perfectoid_with_mod_map {p : ℕ} [Fact p.Prime] {A' : Type u}
    [CommRing A'] [TauCeti.Perfectoid.IsIntegralPerfectoid p A']
    [Fact ¬IsUnit (p : A')] (hA'p : IsSMulRegular A' (p : A'))
    {ξ : WittVector p (PreTilt A' p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A' p) = Ideal.span {ξ})
    {g_tilt : PreTilt A' p}
    (hg_mod : IsSMulRegular (PreTilt A' p ⧸ Ideal.span {ξ.coeff 0})
      (Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) g_tilt))
    {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) :
    let w_k (k : ℕ) : PreTilt A' p :=
      (_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k] (ξ.coeff 0)
    let g_k (k : ℕ) : PreTilt A' p :=
      (_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k] g_tilt
    let ϖ_k (k : ℕ) : A' := (w_k k).untilt
    let g_r (k : ℕ) : A' := (g_k k).untilt
    let C_inf := Ring.DirectLimit (FracStage g_r (fun k ↦ (ϖ_k k) ^ m))
      (fun _ _ h ↦ fracTrans p g_r (fun k ↦ (ϖ_k k) ^ m)
        (untilt_frob_symm_pow g_tilt) (untilt_frob_symm_pow_pow (ξ.coeff 0) m) h)
    let ι_C : A' →+* C_inf :=
      (Ring.DirectLimit.of (FracStage g_r (fun k ↦ (ϖ_k k) ^ m))
        (fun _ _ h ↦ fracTrans p g_r (fun k ↦ (ϖ_k k) ^ m)
          (untilt_frob_symm_pow g_tilt) (untilt_frob_symm_pow_pow (ξ.coeff 0) m) h) 0).comp
        ((Ideal.Quotient.mk _).comp Polynomial.C)
    ∃ (A'_m : Type u) (_ : CommRing A'_m) (_ : Nontrivial A'_m) (_ : Algebra A' A'_m)
      (_ : TauCeti.Perfectoid.IsIntegralPerfectoid p A'_m) (_ : Fact ¬IsUnit (p : A'_m))
      (u₀ : A'_m) (ψ : A'_m →+* C_inf ⧸ Ideal.span {(p : C_inf)} ^ M),
      IsSMulRegular A'_m (p : A'_m) ∧
      algebraMap A' A'_m g_tilt.untilt * u₀ = (algebraMap A' A'_m (ξ.coeff 0).untilt) ^ m ∧
      (∀ x : A', ψ (algebraMap A' A'_m x) =
        Ideal.Quotient.mk (Ideal.span {(p : C_inf)} ^ M) (ι_C x)) := by
  intro w_k g_k ϖ_k g_r C_inf ι_C
  obtain ⟨T_m, _, _, _, ι_Tm, X0, f₀, hTm_w_reg, hTm_w_notUnit, hmul_Tm, hf₀_compat⟩ :=
    exists_charP_fraction_limit hA'p hξ hg_mod hm
  exact exists_perfectoid_with_mod_map_of_limit hξ hM ι_C ι_Tm X0 f₀
    hTm_w_reg hTm_w_notUnit hmul_Tm hf₀_compat

end FractionTower

end DirectSummand
end

section
-- elimination
open Ideal IsLocalRing
universe u
namespace DirectSummand
theorem fracLimit_elim_mem_ideal (p : ℕ) {A' : Type u} [CommRing A']
    (a_seq b_seq : ℕ → A') (ha_pow : ∀ k, a_seq (k + 1) ^ p = a_seq k)
    (hb_pow : ∀ k, b_seq (k + 1) ^ p = b_seq k)
    [DirectedSystem (FracStage a_seq b_seq)
      (fun _ _ h ↦ fracTrans p a_seq b_seq ha_pow hb_pow h)]
    (J' : Ideal A') (y_target : A') (r : ℕ) (hb_r_mem : b_seq r ∈ J')
    (hmem_Cinf :
      let ι_C : A' →+* Ring.DirectLimit (FracStage a_seq b_seq)
          (fun _ _ h ↦ fracTrans p a_seq b_seq ha_pow hb_pow h) :=
        (Ring.DirectLimit.of (FracStage a_seq b_seq)
          (fun _ _ h ↦ fracTrans p a_seq b_seq ha_pow hb_pow h) 0).comp
          ((Ideal.Quotient.mk _).comp Polynomial.C)
      ι_C y_target ∈ J'.map ι_C) :
    a_seq r * y_target ∈ J' := by
  let C_inf := Ring.DirectLimit (FracStage a_seq b_seq)
    (fun _ _ h ↦ fracTrans p a_seq b_seq ha_pow hb_pow h)
  let ofC (k : ℕ) : FracStage a_seq b_seq k →+* C_inf := Ring.DirectLimit.of _ _ k
  let ι_C : A' →+* C_inf := (ofC 0).comp ((Ideal.Quotient.mk _).comp Polynomial.C)
  have hι_C_stage : ∀ (k : ℕ) (x : A'),
      ofC k (Ideal.Quotient.mk _ (Polynomial.C x)) = ι_C x := fun k x ↦ by
    have h0k : (0 : ℕ) ≤ k := Nat.zero_le k
    dsimp only [ι_C, RingHom.comp_apply, ofC]
    rw [← Ring.DirectLimit.of_f (G := FracStage a_seq b_seq)
      (f := fun _ _ h ↦ fracTrans p a_seq b_seq ha_pow hb_pow h) h0k, fracTrans_mk_C]
  have hmem_Cinf' : ι_C y_target ∈ J'.map ι_C := hmem_Cinf
  rw [Ideal.map, Submodule.mem_span_set] at hmem_Cinf'
  obtain ⟨cC, hcC_supp, hcC_sum⟩ := hmem_Cinf'
  have hex_stage : ∀ x : cC.support, ∃ (k : ℕ) (y : FracStage a_seq b_seq k),
      ofC k y = cC x.1 := fun x ↦ Ring.DirectLimit.exists_of (cC x.1)
  choose k_x y_x hy_x using hex_stage
  let k₀ : ℕ := max r (Finset.univ.sup k_x)
  have hr_k₀ : r ≤ k₀ := le_max_left _ _
  have hkx_le : ∀ x : cC.support, k_x x ≤ k₀ :=
    fun x ↦ le_trans (Finset.le_sup (Finset.mem_univ x)) (le_max_right _ _)
  let y_k₀ (x : cC.support) : FracStage a_seq b_seq k₀ :=
    fracTrans p a_seq b_seq ha_pow hb_pow (hkx_le x) (y_x x)
  have hy_k₀ : ∀ x : cC.support, ofC k₀ (y_k₀ x) = cC x.1 := fun x ↦ by
    rw [← hy_x x]
    exact Ring.DirectLimit.of_f (G := FracStage a_seq b_seq)
      (f := fun _ _ h ↦ fracTrans p a_seq b_seq ha_pow hb_pow h) (hkx_le x) (y_x x)
  choose j_x hj_x hxj using fun x : cC.support ↦ hcC_supp x.2
  have hzero_Cinf : ofC k₀ (Ideal.Quotient.mk _ (Polynomial.C y_target) -
      ∑ x : cC.support, y_k₀ x * Ideal.Quotient.mk _ (Polynomial.C (j_x x))) = 0 := by
    rw [map_sub, hι_C_stage, map_sum]
    have hsum :
        (∑ x : cC.support, ofC k₀ (y_k₀ x * Ideal.Quotient.mk _ (Polynomial.C (j_x x)))) =
        ι_C y_target := by
      rw [← hcC_sum, Finsupp.sum, ← Finset.sum_coe_sort cC.support]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_mul, hy_k₀ x, hι_C_stage, hxj x, smul_eq_mul]
    rw [hsum, sub_self]
  obtain ⟨k, hk₀k, hk_zero⟩ := Ring.DirectLimit.of.zero_exact hzero_Cinf
  have hrk : r ≤ k := hr_k₀.trans hk₀k
  let y_k (x : cC.support) : FracStage a_seq b_seq k :=
    fracTrans p a_seq b_seq ha_pow hb_pow hk₀k (y_k₀ x)
  have hk_eq : Ideal.Quotient.mk _ (Polynomial.C y_target) =
      ∑ x : cC.support, y_k x * Ideal.Quotient.mk _ (Polynomial.C (j_x x)) := by
    rw [map_sub, fracTrans_mk_C, map_sum, sub_eq_zero] at hk_zero
    rw [hk_zero]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul, fracTrans_mk_C]
  choose P_x hP_x using fun x : cC.support ↦ Ideal.Quotient.mk_surjective (y_k x)
  let fPoly : Polynomial A' := ∑ x : cC.support, P_x x * Polynomial.C (j_x x)
  have hfPoly_coeff : ∀ i : ℕ, fPoly.coeff i ∈ J' := fun i ↦ by
    dsimp only [fPoly]
    rw [Polynomial.finsetSum_coeff]
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    rw [Polynomial.coeff_mul_C]
    exact J'.mul_mem_left _ (hj_x x)
  have hdiff_mem : Polynomial.C y_target - fPoly ∈
      Ideal.span {Polynomial.C (a_seq k) * Polynomial.X - Polynomial.C (b_seq k)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hk_eq]
    dsimp only [fPoly]
    rw [map_sum]
    have hsum : (∑ x : cC.support,
        Ideal.Quotient.mk _ (P_x x * Polynomial.C (j_x x))) =
        ∑ x : cC.support, y_k x * Ideal.Quotient.mk _ (Polynomial.C (j_x x)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_mul, hP_x x]
    rw [hsum, sub_self]
  obtain ⟨qPoly, hqPoly⟩ := Ideal.mem_span_singleton.mp hdiff_mem
  let a_k : A' := a_seq k
  let b_k : A' := b_seq k
  have hpoly_eq : Polynomial.C y_target =
      fPoly + (Polynomial.C a_k * Polynomial.X - Polynomial.C b_k) * qPoly := by
    linear_combination hqPoly
  have hind : ∀ n : ℕ, a_k ^ n * y_target + b_k ^ (n + 1) * qPoly.coeff n ∈ J' := by
    intro n
    induction n with
    | zero =>
      have h0 := congrArg (fun P : Polynomial A' ↦ P.coeff 0) hpoly_eq
      simp only [Polynomial.coeff_C_zero, Polynomial.coeff_add, sub_mul, Polynomial.coeff_sub,
        mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero, zero_sub] at h0
      have hrew : a_k ^ 0 * y_target + b_k ^ 1 * qPoly.coeff 0 = fPoly.coeff 0 := by
        rw [pow_zero, one_mul, pow_one]; linear_combination h0
      rw [hrew]
      exact hfPoly_coeff 0
    | succ n ih =>
      have hsucc := congrArg (fun P : Polynomial A' ↦ P.coeff (n + 1)) hpoly_eq
      have hC0 : (Polynomial.C y_target).coeff (n + 1) = 0 := Polynomial.coeff_C_succ
      rw [hC0, Polynomial.coeff_add, sub_mul, Polynomial.coeff_sub, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] at hsucc
      have hstep : b_k * qPoly.coeff (n + 1) - a_k * qPoly.coeff n = fPoly.coeff (n + 1) := by
        linear_combination hsucc
      have hcomb : a_k ^ (n + 1) * y_target + b_k ^ (n + 2) * qPoly.coeff (n + 1) =
          a_k * (a_k ^ n * y_target + b_k ^ (n + 1) * qPoly.coeff n) +
            b_k ^ (n + 1) * (b_k * qPoly.coeff (n + 1) - a_k * qPoly.coeff n) := by ring
      rw [hcomb, hstep]
      exact J'.add_mem (J'.mul_mem_left _ ih) (J'.mul_mem_left _ (hfPoly_coeff (n + 1)))
  have hspec := hind (p ^ (k - r))
  have ha_pow' : a_k ^ (p ^ (k - r)) = a_seq r := pow_p_iter_eq p a_seq ha_pow r k hrk
  have hb_pow_mem : b_k ^ (p ^ (k - r)) ∈ J' := by
    rw [pow_p_iter_eq p b_seq hb_pow r k hrk]
    exact hb_r_mem
  have hb_succ_mem : b_k ^ (p ^ (k - r) + 1) * qPoly.coeff (p ^ (k - r)) ∈ J' := by
    rw [pow_succ, mul_assoc]
    exact J'.mul_mem_right _ hb_pow_mem
  have hfinal := J'.sub_mem hspec hb_succ_mem
  rwa [add_sub_cancel_right, ha_pow'] at hfinal
end DirectSummand
end

section
-- integral closure
open Ideal MvPolynomial
open scoped nonZeroDivisors

universe u

namespace DirectSummand

section PerfectoidIntegralClosure

variable {p : ℕ} [Fact p.Prime]

lemma pow_p_dvd_imp_dvd_of_perfectoid {B : Type u} [CommRing B]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p B] [Fact ¬IsUnit (p : B)]
    (hBp : IsSMulRegular B (p : B)) {ξ : WittVector p (PreTilt B p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta B p) = Ideal.span {ξ})
    {k : ℕ} (hk : 1 ≤ k) {y : B} {r : ℕ} :
    let ϖ : B := ((_root_.frobeniusEquiv (PreTilt B p) p).symm^[k] (ξ.coeff 0)).untilt
    ϖ ^ (p * r) ∣ y ^ p → ϖ ^ r ∣ y := by
  intro ϖ
  let S := PreTilt B p
  let t : S := (_root_.frobeniusEquiv S p).symm^[k] (ξ.coeff 0)
  have ht_pow : t ^ (p ^ k) = ξ.coeff 0 := by
    have hgen : ∀ (n : ℕ) (s : S), ((_root_.frobeniusEquiv S p).symm^[n] s) ^ (p ^ n) = s := by
      intro n
      induction n with
      | zero => intro s; simp
      | succ n ih =>
        intro s
        rw [Function.iterate_succ_apply', pow_succ', pow_mul, frobeniusEquiv_symm_pow_p, ih]
    exact hgen k (ξ.coeff 0)
  obtain ⟨_, hξ_dist, eB, heB_mk⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_converse_of_ker_fontaineTheta_eq_span hξ
  obtain ⟨u, hu⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ_dist
  have hθξ : WittVector.fontaineTheta B p ξ = 0 :=
    RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)
  have hϖ_pow : ϖ ^ (p ^ k) = -(WittVector.fontaineTheta B p (u : WittVector p S)) * (p : B) := by
    have h1 : ϖ ^ (p ^ k) = (ξ.coeff 0).untilt := by
      rw [← map_pow, ht_pow]
    have h2 := congrArg (WittVector.fontaineTheta B p) hu
    rw [hθξ, map_add, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast] at h2
    rw [h1]
    linear_combination -h2
  have huB : IsUnit (-(WittVector.fontaineTheta B p (u : WittVector p S))) :=
    (u.isUnit.map (WittVector.fontaineTheta B p)).neg
  obtain ⟨uB, huB_eq⟩ := huB
  have hp_eq : (p : B) = (uB⁻¹ : Bˣ) * ϖ ^ (p ^ k) := by
    rw [hϖ_pow, ← huB_eq, ← mul_assoc, Units.inv_mul, one_mul]
  have hϖ_dvd_p : ϖ ∣ (p : B) := by
    rw [hp_eq]
    have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
    exact dvd_mul_of_dvd_right (dvd_pow_self ϖ (Nat.ne_of_gt hpos)) _
  have hϖ_reg : IsSMulRegular B ϖ := by
    intro a b hab
    have hpow : ϖ ^ (p ^ k) * (a - b) = 0 := by
      have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
      rw [show ϖ ^ (p ^ k) = ϖ ^ (p ^ k - 1) * ϖ by rw [← pow_succ, Nat.sub_add_cancel hpos],
        mul_assoc, mul_sub]
      have h0 : ϖ * a - ϖ * b = 0 := sub_eq_zero.mpr (by simpa only [smul_eq_mul] using hab)
      rw [h0, mul_zero]
    rw [hϖ_pow, ← huB_eq, mul_assoc] at hpow
    have hp0 : (p : B) * (a - b) = 0 := uB.isUnit.mul_right_eq_zero.mp hpow
    exact sub_eq_zero.mp (hBp (by simpa only [smul_eq_mul, mul_zero] using hp0))

  have hstep1 : ∀ z : B, ϖ ^ p ∣ z ^ p → ϖ ∣ z := by
    intro z hz
    obtain ⟨w, hw⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
      (p := p) (A := B) z
    let s : S := w.coeff 0

    let eMod : (B ⧸ Ideal.span {(p : B)}) ≃+* (S ⧸ Ideal.span {ξ.coeff 0}) :=
      (Ideal.quotientEquiv _ _ eB.symm (by
        rw [Ideal.map_span, Set.image_singleton, map_natCast])).trans hξ_dist.modPQuotientEquiv
    have heMod_theta : ∀ v : WittVector p S,
        eMod (Ideal.Quotient.mk (Ideal.span {(p : B)}) (WittVector.fontaineTheta B p v)) =
          Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) (v.coeff 0) := fun v ↦ by
      have hv : eB.symm (WittVector.fontaineTheta B p v) =
          Ideal.Quotient.mk (Ideal.span {ξ}) v := by
        rw [← heB_mk v, RingEquiv.symm_apply_apply]
      change hξ_dist.modPQuotientEquiv
        (Ideal.Quotient.mk (Ideal.span {(p : WittVector p S ⧸ Ideal.span {ξ})})
          (eB.symm (WittVector.fontaineTheta B p v))) = _
      rw [hv, hξ_dist.modPQuotientEquiv_mk_mk]
    have heMod_untilt : ∀ a : S,
        eMod (Ideal.Quotient.mk (Ideal.span {(p : B)}) a.untilt) =
          Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) a := fun a ↦ by
      rw [← WittVector.fontaineTheta_teichmuller, heMod_theta, WittVector.teichmuller_coeff_zero]
    obtain ⟨q, hq⟩ := hz
    obtain ⟨wq, hwq⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
      (p := p) (A := B) q
    have hmod_eq : Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) (s ^ p) =
        Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) (t ^ p * wq.coeff 0) := by
      have h1 := congrArg (fun b : B ↦ eMod (Ideal.Quotient.mk (Ideal.span {(p : B)}) b)) hq
      rw [map_pow, map_mul, map_pow, map_pow, map_mul, map_pow, ← hw, ← hwq, heMod_theta w,
        heMod_untilt t, heMod_theta wq] at h1
      simpa only [map_pow, map_mul] using h1
    have hsub_mem : s ^ p - t ^ p * wq.coeff 0 ∈ Ideal.span {ξ.coeff 0} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hmod_eq, sub_self])
    obtain ⟨d, hd_eq⟩ := Ideal.mem_span_singleton.mp hsub_mem
    have hpk_ge : p ≤ p ^ k := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hk
    have hsp : s ^ p = t ^ p * (wq.coeff 0 + t ^ (p ^ k - p) * d) := by
      have htpk : ξ.coeff 0 = t ^ p * t ^ (p ^ k - p) := by
        rw [← ht_pow, ← pow_add, Nat.add_sub_cancel' hpk_ge]
      rw [htpk] at hd_eq
      linear_combination hd_eq
    obtain ⟨e, he⟩ := surjective_frobenius S p (wq.coeff 0 + t ^ (p ^ k - p) * d)
    have hse : s = t * e := by
      apply injective_frobenius S p
      rw [frobenius_def, frobenius_def, mul_pow, hsp]
      change t ^ p * (wq.coeff 0 + t ^ (p ^ k - p) * d) = t ^ p * (frobenius S p e)
      rw [he]
    have hmod_z : Ideal.Quotient.mk (Ideal.span {(p : B)}) z =
        Ideal.Quotient.mk (Ideal.span {(p : B)}) (ϖ * e.untilt) := by
      apply eMod.injective
      rw [← hw, heMod_theta w, map_mul, map_mul, heMod_untilt t, heMod_untilt e,
        ← map_mul, ← hse]
    have hz_sub : z - ϖ * e.untilt ∈ Ideal.span {(p : B)} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hmod_z, sub_self])
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hz_sub
    have hz_eq : z = ϖ * e.untilt + (p : B) * c := by linear_combination hc
    rw [hz_eq]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hϖ_dvd_p _)

  induction r generalizing y with
  | zero =>
    intro _
    rw [pow_zero]
    exact one_dvd y
  | succ r ih =>
    intro hdiv
    have hdiv1 : ϖ ^ p ∣ y ^ p :=
      dvd_trans (pow_dvd_pow ϖ (Nat.le_mul_of_pos_right p (Nat.succ_pos r))) hdiv
    obtain ⟨y', rfl⟩ := hstep1 y hdiv1
    have hdiv' : ϖ ^ (p * r) ∣ y' ^ p := by
      obtain ⟨c, hc⟩ := hdiv
      refine ⟨c, ?_⟩
      apply hϖ_reg.pow p
      change ϖ ^ p * y' ^ p = ϖ ^ p * (ϖ ^ (p * r) * c)
      rw [← mul_pow, hc, ← mul_assoc, ← pow_add, show p + p * r = p * (r + 1) by ring]
    obtain ⟨y'', hy''⟩ := ih hdiv'
    exact ⟨y'', by rw [hy'', pow_succ', mul_assoc]⟩

lemma pow_p_pow_dvd_imp_dvd_of_perfectoid {B : Type u} [CommRing B]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p B] [Fact ¬IsUnit (p : B)]
    (hBp : IsSMulRegular B (p : B)) {ξ : WittVector p (PreTilt B p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta B p) = Ideal.span {ξ})
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {y : B} {r : ℕ} :
    let ϖ : B := ((_root_.frobeniusEquiv (PreTilt B p) p).symm^[k] (ξ.coeff 0)).untilt
    ϖ ^ (p ^ n * r) ∣ y ^ (p ^ n) → ϖ ^ r ∣ y := by
  intro ϖ
  induction n generalizing r y with
  | zero =>
    intro h
    simpa only [pow_zero, one_mul, pow_one] using h
  | succ n ih =>
    intro h
    have h1 : ϖ ^ (p ^ n * (p * r)) ∣ (y ^ p) ^ (p ^ n) := by
      rw [← pow_mul, mul_comm p (p ^ n), ← pow_succ, ← mul_assoc, ← pow_succ]
      exact h
    exact pow_p_dvd_imp_dvd_of_perfectoid hBp hξ hk (ih h1)

theorem untilt_mul_mem_of_isIntegral_away_p {B : Type u} [CommRing B] [Nontrivial B]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p B] [Fact ¬IsUnit (p : B)]
    (hBp : IsSMulRegular B (p : B)) {ξ : WittVector p (PreTilt B p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta B p) = Ideal.span {ξ})
    {k : ℕ} (hk : 1 ≤ k) {z : Localization.Away (p : B)} (hz : IsIntegral B z) :
    let ϖ : B := ((_root_.frobeniusEquiv (PreTilt B p) p).symm^[k] (ξ.coeff 0)).untilt
    ∃ b : B, algebraMap B (Localization.Away (p : B)) b =
      algebraMap B (Localization.Away (p : B)) ϖ * z := by
  intro ϖ
  let L := Localization.Away (p : B)
  let S := PreTilt B p
  let t : S := (_root_.frobeniusEquiv S p).symm^[k] (ξ.coeff 0)
  have ht_pow : t ^ (p ^ k) = ξ.coeff 0 := by
    have hgen : ∀ (n : ℕ) (s : S), ((_root_.frobeniusEquiv S p).symm^[n] s) ^ (p ^ n) = s := by
      intro n
      induction n with
      | zero => intro s; simp
      | succ n ih =>
        intro s
        rw [Function.iterate_succ_apply', pow_succ', pow_mul, frobeniusEquiv_symm_pow_p, ih]
    exact hgen k (ξ.coeff 0)
  have hξ_dist : ξ.IsDistinguished :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hξ
  obtain ⟨u, hu⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ_dist
  have hθξ : WittVector.fontaineTheta B p ξ = 0 :=
    RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)
  have hϖ_pow : ϖ ^ (p ^ k) = -(WittVector.fontaineTheta B p (u : WittVector p S)) * (p : B) := by
    have h1 : ϖ ^ (p ^ k) = (ξ.coeff 0).untilt := by rw [← map_pow, ht_pow]
    have h2 := congrArg (WittVector.fontaineTheta B p) hu
    rw [hθξ, map_add, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast] at h2
    rw [h1]; linear_combination -h2
  have huB : IsUnit (-(WittVector.fontaineTheta B p (u : WittVector p S))) :=
    (u.isUnit.map (WittVector.fontaineTheta B p)).neg
  obtain ⟨uB, huB_eq⟩ := huB
  have hsub_nzd : Submonoid.powers (p : B) ≤ B⁰ := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_left.mpr fun a ha ↦
      hBp.pow n (by simpa only [smul_eq_mul, mul_zero] using ha)
  have hinj : Function.Injective (algebraMap B L) :=
    IsLocalization.injective L hsub_nzd
  have hϖ_unit_L : IsUnit (algebraMap B L ϖ) := by
    have hp_unit : IsUnit (algebraMap B L (p : B)) :=
      IsLocalization.Away.algebraMap_isUnit (p : B)
    have hpow_unit : IsUnit (algebraMap B L ϖ ^ (p ^ k)) := by
      rw [← map_pow, hϖ_pow, ← huB_eq, map_mul]
      exact (uB.isUnit.map (algebraMap B L)).mul hp_unit
    exact isUnit_of_dvd_unit
      (dvd_pow_self _ (Nat.ne_of_gt (Nat.one_le_pow k p (Fact.out : p.Prime).pos)))
      hpow_unit

  obtain ⟨⟨c₀, ⟨_, N, rfl⟩⟩, hsurj⟩ :=
    IsLocalization.surj (Submonoid.powers (p : B)) z
  have hz_denom : ∃ c : B, algebraMap B L c = algebraMap B L (ϖ ^ (N * p ^ k)) * z := by
    refine ⟨(uB : B) ^ N * c₀, ?_⟩
    rw [mul_comm N (p ^ k), pow_mul, hϖ_pow, ← huB_eq, mul_pow, map_mul, map_mul, map_pow,
      mul_assoc, mul_comm _ z, hsurj]
  obtain ⟨c₁, hc₁⟩ := hz_denom
  let m : ℕ := N * p ^ k

  obtain ⟨P, hP_monic, hP_eval⟩ := hz
  let d : ℕ := P.natDegree
  have hspan : ∀ j : ℕ, ∃ r : Fin d → B,
      z ^ j = ∑ i : Fin d, algebraMap B L (r i) * z ^ (i : ℕ) := by
    cases hd_eq : d with
    | zero =>
      exfalso
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic hd_eq
      rw [hP1, Polynomial.eval₂_one] at hP_eval
      exact one_ne_zero (hinj (by rw [map_one, map_zero, hP_eval]))
    | succ d' =>
      have hzd : z ^ (d' + 1) =
          ∑ i : Fin (d' + 1), algebraMap B L (-P.coeff i) * z ^ (i : ℕ) := by
        have hdeg : P.natDegree = d' + 1 := hd_eq
        have heval : Polynomial.eval₂ (algebraMap B L) z P =
            (∑ i : Fin (d' + 1), algebraMap B L (P.coeff i) * z ^ (i : ℕ)) + z ^ (d' + 1) := by
          rw [Polynomial.eval₂_eq_sum_range, hdeg, Finset.sum_range_succ, ← hdeg,
            hP_monic.coeff_natDegree, map_one, one_mul, hdeg, ← Fin.sum_univ_eq_sum_range]
        rw [hP_eval] at heval
        have : z ^ (d' + 1) =
            -(∑ i : Fin (d' + 1), algebraMap B L (P.coeff i) * z ^ (i : ℕ)) :=
          eq_neg_of_add_eq_zero_right heval.symm
        rw [this, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_neg, neg_mul]
      intro j
      induction j with
      | zero =>
        refine ⟨fun i ↦ if i.val = 0 then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single (0 : Fin (d' + 1))]
        · simp
        · intro i _ hi
          have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [hi0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      | succ j ih =>
        obtain ⟨r, hr⟩ := ih
        let r' : Fin (d' + 1) → B := fun i ↦
          (if h : 0 < i.val then r ⟨i.val - 1, by omega⟩ else 0) +
            r (Fin.last d') * (-P.coeff i.val)
        refine ⟨r', ?_⟩
        rw [pow_succ, hr, Finset.sum_mul]
        have hsplit : (∑ i : Fin (d' + 1), algebraMap B L (r i) * z ^ (i : ℕ) * z) =
            (∑ i : Fin (d' + 1), if h : 0 < i.val then
              algebraMap B L (r ⟨i.val - 1, by omega⟩) * z ^ (i : ℕ) else 0) +
            algebraMap B L (r (Fin.last d')) * z ^ (d' + 1) := by
          have hrew : ∀ i : Fin (d' + 1), algebraMap B L (r i) * z ^ (i : ℕ) * z =
              algebraMap B L (r i) * z ^ (i.val + 1) := fun i ↦ by rw [mul_assoc, ← pow_succ]
          simp_rw [hrew]
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add,
            Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, Fin.val_last, Fin.val_castSucc]
          exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ rfl)
        rw [hsplit, hzd, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [r', map_add, map_mul, add_mul, mul_assoc]
        split_ifs <;> simp
  let s : ℕ := max 1 (d * m)
  have hs_pos : 1 ≤ s := le_max_left 1 (d * m)
  have hpow_clear : ∀ j : ℕ, ∃ c : B, algebraMap B L c = algebraMap B L (ϖ ^ s) * z ^ j := by
    intro j
    obtain ⟨r, hr⟩ := hspan j
    have hi_clear : ∀ i : Fin d, ∃ ci : B,
        algebraMap B L ci = algebraMap B L (ϖ ^ s) * z ^ (i : ℕ) := by
      intro i
      have hle : i.val * m ≤ s :=
        le_trans (Nat.mul_le_mul_right m (le_of_lt i.isLt)) (le_max_right _ _)
      refine ⟨ϖ ^ (s - i.val * m) * c₁ ^ i.val, ?_⟩
      rw [map_mul, map_pow, map_pow, hc₁, mul_pow, map_pow, ← pow_mul, ← mul_assoc,
        ← pow_add, mul_comm m i.val, Nat.sub_add_cancel hle, ← map_pow]
    choose ci hci using hi_clear
    refine ⟨∑ i : Fin d, r i * ci i, ?_⟩
    rw [hr, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, hci i]
    ring

  obtain ⟨b, hb⟩ := hpow_clear 1
  rw [pow_one] at hb
  obtain ⟨c, hc⟩ := hpow_clear (p ^ s)
  have hps_ge : s ≤ p ^ s := by
    calc s ≤ 2 ^ s := le_of_lt Nat.lt_two_pow_self
      _ ≤ p ^ s := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le s
  have hmul_eq : b ^ (p ^ s) = ϖ ^ (s * p ^ s - s) * c := by
    apply hinj
    rw [map_pow, hb, mul_pow, map_mul, hc, ← map_pow, ← pow_mul, ← mul_assoc,
      ← map_mul, ← pow_add]
    congr 2
    have hs1 : s ≤ s * p ^ s := Nat.le_mul_of_pos_right s (Nat.pow_pos (Fact.out : p.Prime).pos)
    rw [Nat.sub_add_cancel hs1]
  have hdiv_pow : ϖ ^ (p ^ s * (s - 1)) ∣ b ^ (p ^ s) := by
    rw [hmul_eq]
    refine dvd_mul_of_dvd_left (pow_dvd_pow ϖ ?_) c
    have : p ^ s * (s - 1) = s * p ^ s - p ^ s := by
      rw [mul_comm, Nat.mul_sub_right_distrib, one_mul]
    omega
  obtain ⟨b', hb'⟩ := pow_p_pow_dvd_imp_dvd_of_perfectoid hBp hξ hk s hdiv_pow
  refine ⟨b', ?_⟩
  have hunit_pow : IsUnit (algebraMap B L (ϖ ^ (s - 1))) := by
    rw [map_pow]; exact hϖ_unit_L.pow (s - 1)
  apply hunit_pow.mul_left_cancel
  rw [← map_mul, ← hb', hb, ← mul_assoc, ← map_mul, ← pow_succ, Nat.sub_add_cancel hs_pos]

end PerfectoidIntegralClosure

end DirectSummand
end

section
-- MixedConductor
open Ideal IsLocalRing RingTheory.Sequence
open scoped nonZeroDivisors TensorProduct Pointwise

universe u

namespace BigCohenMacaulay

namespace MixedConductor

section RegularityAndFlat

theorem faithfullyFlat_mod_p_pow_trans {R A₀ A' : Type u} [CommRing R] [CommRing A₀]
    [CommRing A'] [Algebra R A₀] [Algebra A₀ A'] [Algebra R A'] [IsScalarTower R A₀ A']
    {p : ℕ}
    (h1 : ∀ N : ℕ, Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)))
    (h2 : ∀ N : ℕ, Module.FaithfullyFlat (A₀ ⧸ Ideal.span {(p : A₀) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A'))) :
    ∀ N : ℕ, Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A')) := by
  intro N
  have hmap1 :
      (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀) = Ideal.span {(p : A₀) ^ N} := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  have hmap2 : (Ideal.span {(p : R) ^ N}).map (algebraMap R A') =
      (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A') := by
    rw [← hmap1, Ideal.map_map, ← IsScalarTower.algebraMap_eq R A₀ A']
  let e1 : (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)) ≃+*
      (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) := Ideal.quotEquivOfEq hmap1
  let e2 : (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) ≃+*
      (A' ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A')) := Ideal.quotEquivOfEq hmap2.symm
  let _ : Algebra (R ⧸ Ideal.span {(p : R) ^ N}) (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) :=
    (e1.toRingHom.comp (algebraMap _ _)).toAlgebra
  have h1' : Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) :=
    _root_.DirectSummand.faithfullyFlat_of_ringEquiv (RingEquiv.refl _) e1 (fun _ ↦ rfl) (h1 N)
  let _ : Algebra (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) :=
    ((algebraMap (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) _).comp
      (algebraMap (R ⧸ Ideal.span {(p : R) ^ N}) _)).toAlgebra
  have : IsScalarTower (R ⧸ Ideal.span {(p : R) ^ N}) (A₀ ⧸ Ideal.span {(p : A₀) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have h12 : Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) :=
    Module.FaithfullyFlat.trans _ (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) _
  refine _root_.DirectSummand.faithfullyFlat_of_ringEquiv
    (RingEquiv.refl _) e2 (fun r ↦ ?_) h12
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  change e2 (algebraMap (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) _
    (e1 (algebraMap (R ⧸ Ideal.span {(p : R) ^ N}) _ (Ideal.Quotient.mk _ x)))) = _
  have hstep1 : algebraMap (R ⧸ Ideal.span {(p : R) ^ N})
      (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)) (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (algebraMap R A₀ x) := by
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R (R ⧸ Ideal.span {(p : R) ^ N}),
      IsScalarTower.algebraMap_apply R A₀, Ideal.Quotient.algebraMap_eq]
  have hstep2 : e1 (Ideal.Quotient.mk _ (algebraMap R A₀ x)) =
      Ideal.Quotient.mk _ (algebraMap R A₀ x) := Ideal.quotEquivOfEq_mk hmap1 _
  have hstep3 : algebraMap (A₀ ⧸ Ideal.span {(p : A₀) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A'))
      (Ideal.Quotient.mk _ (algebraMap R A₀ x)) =
      Ideal.Quotient.mk _ (algebraMap R A' x) := by
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply A₀ (A₀ ⧸ Ideal.span {(p : A₀) ^ N}),
      IsScalarTower.algebraMap_apply A₀ A', Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R A₀ A']
  have hstep4 : algebraMap (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A'))
      (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap R A' x) := by
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R (R ⧸ Ideal.span {(p : R) ^ N}),
      IsScalarTower.algebraMap_apply R A', Ideal.Quotient.algebraMap_eq]
  rw [hstep1, hstep2, hstep3, RingEquiv.refl_apply, hstep4]
  exact Ideal.quotEquivOfEq_mk hmap2.symm _

theorem isSMulRegular_algebraMap_of_flat {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Flat A B] {g : A} (hg : IsSMulRegular A g) :
    IsSMulRegular B (algebraMap A B g) := by
  have hlin : Function.Injective (LinearMap.mulLeft A g) := hg
  have hlt : Function.Injective (LinearMap.lTensor B (LinearMap.mulLeft A g)) :=
    Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.mulLeft A g) hlin
  intro b₁ b₂ hb
  have h1 :
      (TensorProduct.rid A B) ((LinearMap.lTensor B (LinearMap.mulLeft A g)) (b₁ ⊗ₜ[A] 1)) =
      (TensorProduct.rid A B)
        ((LinearMap.lTensor B (LinearMap.mulLeft A g)) (b₂ ⊗ₜ[A] 1)) := by
    simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, mul_one,
      TensorProduct.rid_tmul, Algebra.smul_def]
    exact hb
  have h2 := (TensorProduct.rid A B).injective h1
  have h3 := hlt h2
  have h4 := congrArg (TensorProduct.rid A B) h3
  simpa only [TensorProduct.rid_tmul, one_smul] using h4

theorem isSMulRegular_mod_p_pow_of_isSMulRegular_mod_p {R : Type u} [CommRing R]
    {p : ℕ} (hp : IsSMulRegular R (p : R)) {g : R}
    (hg : IsSMulRegular (R ⧸ Ideal.span {(p : R)}) g) (K : ℕ) :
    IsSMulRegular (R ⧸ Ideal.span {(p : R) ^ K}) g := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro q hq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk (Ideal.span {(p : R) ^ K}) (g * x) = 0 at hq
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  induction K generalizing x with
  | zero =>
    rw [pow_zero]
    exact one_dvd x
  | succ K ih =>
    obtain ⟨y, hy⟩ := hq
    have hx_mem : (p : R) ∣ x := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      apply hg.right_eq_zero_of_smul
      change Ideal.Quotient.mk (Ideal.span {(p : R)}) (g * x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hy, pow_succ']
      exact ⟨(p : R) ^ K * y, by ring⟩
    obtain ⟨x', rfl⟩ := hx_mem
    have hgx' : (p : R) ^ K ∣ g * x' := by
      refine ⟨y, hp ?_⟩
      change (p : R) * (g * x') = (p : R) * ((p : R) ^ K * y)
      calc (p : R) * (g * x') = g * ((p : R) * x') := by ring
        _ = (p : R) ^ (K + 1) * y := hy
        _ = (p : R) * ((p : R) ^ K * y) := by rw [pow_succ', mul_assoc]
    obtain ⟨z, rfl⟩ := ih x' hgx'
    exact ⟨z, by rw [pow_succ', mul_assoc]⟩

theorem isSMulRegular_of_isSMulRegular_mod_p_pow {B : Type u} [CommRing B] {p : ℕ}
    (hhaus : IsHausdorff (Ideal.span {(p : B)}) B) {g : B}
    (hg : ∀ K : ℕ, IsSMulRegular (B ⧸ Ideal.span {(p : B) ^ K}) g) :
    IsSMulRegular B g := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro b hb
  change g * b = 0 at hb
  apply hhaus.haus
  intro n
  rw [SModEq.zero, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
    Submodule.restrictScalars_self, Ideal.span_singleton_pow, ← Ideal.Quotient.eq_zero_iff_mem]
  apply (hg n).right_eq_zero_of_smul
  change Ideal.Quotient.mk (Ideal.span {(p : B) ^ n}) (g * b) = 0
  rw [hb, map_zero]

private noncomputable def projBelowOne {k : Type*} [CommRing k] {d : ℕ}
    (l : ℕ) (f : MvPowerSeries (Fin d) k) : MvPowerSeries (Fin d) k :=
  fun α ↦ if ∀ j : Fin d, j.val < l → α j < 1 then MvPowerSeries.coeff α f else 0

private lemma coeff_projBelowOne {k : Type*} [CommRing k] {d : ℕ}
    (l : ℕ) (f : MvPowerSeries (Fin d) k) (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α (projBelowOne l f) =
      if ∀ j : Fin d, j.val < l → α j < 1 then MvPowerSeries.coeff α f else 0 :=
  rfl

private noncomputable def quotXOne {k : Type*} [CommRing k] {d : ℕ}
    (j : Fin d) (f : MvPowerSeries (Fin d) k) : MvPowerSeries (Fin d) k :=
  fun β ↦
    if ∀ t : Fin d, t.val < j.val → β t < 1 then
      MvPowerSeries.coeff (β + Finsupp.single j 1) f
    else 0

private lemma coeff_quotXOne {k : Type*} [CommRing k] {d : ℕ}
    (j : Fin d) (f : MvPowerSeries (Fin d) k) (β : Fin d →₀ ℕ) :
    MvPowerSeries.coeff β (quotXOne j f) =
      if ∀ t : Fin d, t.val < j.val → β t < 1 then
        MvPowerSeries.coeff (β + Finsupp.single j 1) f
      else 0 :=
  rfl

private lemma coeff_X_mul_one {k : Type*} [CommRing k] {d : ℕ}
    (j : Fin d) (g : MvPowerSeries (Fin d) k) (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α ((MvPowerSeries.X j : MvPowerSeries (Fin d) k) * g) =
      if 1 ≤ α j then MvPowerSeries.coeff (α - Finsupp.single j 1) g else 0 := by
  have hX : (MvPowerSeries.X j : MvPowerSeries (Fin d) k) =
      MvPowerSeries.monomial (Finsupp.single j 1) (1 : k) := by
    rw [← pow_one (MvPowerSeries.X j : MvPowerSeries (Fin d) k), MvPowerSeries.X_pow_eq]
  rw [hX, MvPowerSeries.coeff_monomial_mul, one_mul]
  have hle : Finsupp.single j (1 : ℕ) ≤ α ↔ 1 ≤ α j := by
    constructor
    · intro h; simpa using h j
    · intro h i
      by_cases hi : i = j
      · subst hi; simpa using h
      · simp [hi]
  simp only [hle]

private lemma projBelowOne_add_sum_quotXOne {k : Type*} [CommRing k] {d : ℕ}
    (l : Fin d) (f : MvPowerSeries (Fin d) k) :
    f = projBelowOne l.val f +
      ∑ j : Fin l.val,
        (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ : MvPowerSeries (Fin d) k) *
          quotXOne ⟨j.val, lt_trans j.isLt l.isLt⟩ f := by
  classical
  ext α
  rw [map_add, coeff_projBelowOne]
  simp_rw [map_sum, coeff_X_mul_one]
  by_cases hlt : ∀ j : Fin d, j.val < l.val → α j < 1
  · have hproj :
        (if ∀ j : Fin d, j.val < l.val → α j < 1 then MvPowerSeries.coeff α f else 0) =
          MvPowerSeries.coeff α f :=
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    have hzero : ∀ j : Fin l.val,
        (if 1 ≤ α ⟨j.val, lt_trans j.isLt l.isLt⟩ then
          MvPowerSeries.coeff (α - Finsupp.single ⟨j.val, lt_trans j.isLt l.isLt⟩ 1)
            (quotXOne ⟨j.val, lt_trans j.isLt l.isLt⟩ f)
        else 0) = 0 := by
      intro j
      have hj : α ⟨j.val, lt_trans j.isLt l.isLt⟩ < 1 := hlt _ j.isLt
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hj)
    rw [hproj, Finset.sum_eq_zero (fun j _ ↦ hzero j), add_zero]
  · have hproj :
        (if ∀ j : Fin d, j.val < l.val → α j < 1 then MvPowerSeries.coeff α f else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt
    rw [hproj, zero_add]
    push Not at hlt
    obtain ⟨j₀, hj₀_lt, hj₀_le⟩ := hlt
    have hex : ∃ n : ℕ, n < l.val ∧ ∃ hn : n < d, 1 ≤ α ⟨n, hn⟩ :=
      ⟨j₀.val, hj₀_lt, j₀.isLt, hj₀_le⟩
    let n₀ : ℕ := Nat.find hex
    have hn₀_spec := Nat.find_spec hex
    have hn₀_lt : n₀ < l.val := hn₀_spec.1
    obtain ⟨hn₀_d, hn₀_le⟩ := hn₀_spec.2
    let jstar : Fin l.val := ⟨n₀, hn₀_lt⟩
    let j₀' : Fin d := ⟨n₀, hn₀_d⟩
    let α' : Fin d →₀ ℕ := α - Finsupp.single j₀' (1 : ℕ)
    rw [Finset.sum_eq_single jstar]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn₀_le h)]
      symm
      change MvPowerSeries.coeff α' (quotXOne j₀' f) = MvPowerSeries.coeff α f
      rw [coeff_quotXOne]
      have hmin : ∀ t : Fin d, t.val < n₀ → α' t < 1 := by
        intro t ht
        have hne : t ≠ j₀' := fun h ↦ ne_of_lt ht (congrArg Fin.val h)
        have hcoord : α' t = α t := by
          dsimp only [α']
          simp [Finsupp.tsub_apply, hne.symm]
        rw [hcoord]
        by_contra hge
        exact Nat.find_min hex ht ⟨lt_trans ht hn₀_lt, t.isLt, not_lt.mp hge⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmin h)]
      have hadd : α' + Finsupp.single j₀' (1 : ℕ) = α := by
        ext i
        dsimp only [α']
        by_cases hi : i = j₀'
        · rw [hi, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          exact Nat.sub_add_cancel hn₀_le
        · simp [hi]
      rw [hadd]
    · intro j _ hj_ne
      by_cases hM : 1 ≤ α ⟨j.val, lt_trans j.isLt l.isLt⟩
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hM h), coeff_quotXOne]
        have hj_gt : n₀ < j.val := by
          by_contra hle
          have hlt_j : j.val < n₀ := Nat.lt_of_le_of_ne (not_lt.mp hle)
            (fun h ↦ hj_ne (Fin.ext h))
          exact Nat.find_min hex hlt_j ⟨j.isLt, lt_trans j.isLt l.isLt, hM⟩
        rw [ite_eq_right_iff]
        intro hfalse
        let jd : Fin d := ⟨j.val, lt_trans j.isLt l.isLt⟩
        have hne : j₀' ≠ jd := fun h ↦ ne_of_lt hj_gt (congrArg Fin.val h)
        have hlt_n₀ := hfalse j₀' hj_gt
        have hsub : (α - Finsupp.single jd (1 : ℕ)) j₀' = α j₀' := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne, Nat.sub_zero]
        rw [hsub] at hlt_n₀
        exact absurd hn₀_le (not_le_of_gt hlt_n₀)
      · exact ite_eq_right_iff.mpr (fun h ↦ absurd h hM)
    · intro hmem
      exact absurd (Finset.mem_univ jstar) hmem

private lemma mvPowerSeries_X_regular {k : Type*} [CommRing k] {d : ℕ}
    (l : Fin d) (a : MvPowerSeries (Fin d) k)
    (r : Fin l.val → MvPowerSeries (Fin d) k)
    (hsyz : (MvPowerSeries.X l : MvPowerSeries (Fin d) k) * a =
      ∑ j : Fin l.val,
        (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ : MvPowerSeries (Fin d) k) * r j) :
    ∃ q : Fin l.val → MvPowerSeries (Fin d) k,
      a = ∑ j : Fin l.val,
        (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ : MvPowerSeries (Fin d) k) * q j := by
  let a₀ := projBelowOne l.val a
  let q : Fin l.val → MvPowerSeries (Fin d) k :=
    fun j ↦ quotXOne ⟨j.val, lt_trans j.isLt l.isLt⟩ a
  refine ⟨q, ?_⟩
  have hdecomp : a = a₀ + ∑ j : Fin l.val,
      (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ : MvPowerSeries (Fin d) k) * q j :=
    projBelowOne_add_sum_quotXOne l a
  have ha₀_zero : a₀ = 0 := by
    ext α
    rw [coeff_projBelowOne]
    by_cases hlt : ∀ j : Fin d, j.val < l.val → α j < 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
      have hL : MvPowerSeries.coeff (α + Finsupp.single l (1 : ℕ))
          ((MvPowerSeries.X l : MvPowerSeries (Fin d) k) * a) =
          MvPowerSeries.coeff α a := by
        have hle : (1 : ℕ) ≤ (α + Finsupp.single l (1 : ℕ)) l := by simp
        rw [coeff_X_mul_one, ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
        simp
      have hR : MvPowerSeries.coeff (α + Finsupp.single l (1 : ℕ))
          (∑ j : Fin l.val,
            (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ :
              MvPowerSeries (Fin d) k) * r j) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [coeff_X_mul_one]
        have hj_lt : α ⟨j.val, lt_trans j.isLt l.isLt⟩ < 1 := hlt _ j.isLt
        have hne : (⟨j.val, lt_trans j.isLt l.isLt⟩ : Fin d) ≠ l := fun h ↦
          ne_of_lt j.isLt (congrArg Fin.val h)
        have hcoord : (α + Finsupp.single l (1 : ℕ)) ⟨j.val, lt_trans j.isLt l.isLt⟩ =
            α ⟨j.val, lt_trans j.isLt l.isLt⟩ := by
          rw [Finsupp.add_apply, Finsupp.single_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), add_zero]
        rw [hcoord]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hj_lt)
      have hcoeff := congrArg (MvPowerSeries.coeff (α + Finsupp.single l (1 : ℕ))) hsyz
      rw [hL, hR] at hcoeff
      exact hcoeff
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
      simp
  rw [ha₀_zero, zero_add] at hdecomp
  exact hdecomp

theorem isWeaklyRegular_mvPowerSeries_X (k : Type*) [CommRing k] (d : ℕ) :
    IsWeaklyRegular (MvPowerSeries (Fin d) k)
      (List.ofFn (MvPowerSeries.X : Fin d → MvPowerSeries (Fin d) k)) := by
  rw [AlgebraModification.isWeaklyRegular_iff_syzygy]
  intro l a r hrel
  have hl : l.val < d := by simpa [List.length_ofFn] using l.isLt
  have hrel' : (MvPowerSeries.X ⟨l.val, hl⟩ : MvPowerSeries (Fin d) k) * a =
      ∑ j : Fin l.val,
        (MvPowerSeries.X ⟨j.val, lt_trans j.isLt hl⟩ : MvPowerSeries (Fin d) k) * r j := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply, List.get_eq_getElem,
      Fin.getElem_fin, List.getElem_ofFn] using hrel
  obtain ⟨q, hq⟩ := mvPowerSeries_X_regular ⟨l.val, hl⟩ a r hrel'
  refine ⟨q, ?_⟩
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, List.get_eq_getElem,
    Fin.getElem_fin, List.getElem_ofFn] using hq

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

theorem isWeaklyRegular_cons_p_mvPowerSeries {W : Type u} [CommRing W] {d p : ℕ}
    {B₀ : Type u} [CommRing B₀] [Algebra (MvPowerSeries (Fin d) W) B₀]
    (hBp : IsSMulRegular B₀ (p : B₀))
    (hflat_modp :
      let A₀ := MvPowerSeries (Fin d) W
      let _ : Algebra (A₀ ⧸ Ideal.span {(p : A₀)}) (B₀ ⧸ Ideal.span {(p : B₀)}) :=
        (Ideal.quotientMap (Ideal.span {(p : B₀)}) (algebraMap A₀ B₀) fun r hr ↦ by
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
          rw [Ideal.mem_comap, map_mul, map_natCast]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)).toAlgebra
      Module.Flat (A₀ ⧸ Ideal.span {(p : A₀)}) (B₀ ⧸ Ideal.span {(p : B₀)})) :
    let A₀ := MvPowerSeries (Fin d) W
    IsWeaklyRegular B₀
      (((p : A₀) :: List.ofFn MvPowerSeries.X).map (algebraMap A₀ B₀)) := by
  intro A₀
  let xs : List A₀ := List.ofFn MvPowerSeries.X
  rw [List.map_cons, map_natCast, isWeaklyRegular_cons_iff']
  refine ⟨hBp, ?_⟩
  let eA := mvPowerSeriesModPEquiv W d p
  have hwA_k : IsWeaklyRegular (MvPowerSeries (Fin d) (W ⧸ Ideal.span {(p : W)}))
      (List.ofFn MvPowerSeries.X) := isWeaklyRegular_mvPowerSeries_X _ d
  have hwA_mod : IsWeaklyRegular (A₀ ⧸ Ideal.span {(p : A₀)})
      (xs.map (Ideal.Quotient.mk (Ideal.span {(p : A₀)}))) := by
    refine (eA.symm.toAddEquiv.isWeaklyRegular_congr ?_).mp hwA_k
    have heA_X : ∀ i : Fin d, eA.symm (MvPowerSeries.X i) =
        Ideal.Quotient.mk (Ideal.span {(p : A₀)}) (MvPowerSeries.X i) := fun i ↦ by
      apply eA.injective
      rw [eA.apply_symm_apply]
      ext α
      change MvPowerSeries.coeff α (MvPowerSeries.X i) =
        MvPowerSeries.coeff α
          (eA (Ideal.Quotient.mk (Ideal.span {(p : A₀)}) (MvPowerSeries.X i)))
      have happly : eA (Ideal.Quotient.mk (Ideal.span {(p : A₀)}) (MvPowerSeries.X i)) =
          MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : W)})) (MvPowerSeries.X i) :=
        rfl
      rw [happly, MvPowerSeries.coeff_map, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
      split_ifs <;> simp
    rw [List.forall₂_iff_get]
    refine ⟨by simp [xs], fun n h1 h2 ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn, xs]
    intro q
    let xn : Fin d := ⟨n, by simpa [xs] using h1⟩
    change eA.symm ((MvPowerSeries.X xn) • q) =
      (Ideal.Quotient.mk (Ideal.span {(p : A₀)}) (MvPowerSeries.X xn)) • eA.symm q
    rw [smul_eq_mul, smul_eq_mul, map_mul, heA_X xn]
  let _ : Algebra (A₀ ⧸ Ideal.span {(p : A₀)}) (B₀ ⧸ Ideal.span {(p : B₀)}) :=
    (Ideal.quotientMap (Ideal.span {(p : B₀)}) (algebraMap A₀ B₀) fun r hr ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
      rw [Ideal.mem_comap, map_mul, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)).toAlgebra
  have hflat : Module.Flat (A₀ ⧸ Ideal.span {(p : A₀)}) (B₀ ⧸ Ideal.span {(p : B₀)}) :=
    hflat_modp
  have hwB_mod : IsWeaklyRegular (B₀ ⧸ Ideal.span {(p : B₀)})
      ((xs.map (Ideal.Quotient.mk (Ideal.span {(p : A₀)}))).map
        (algebraMap (A₀ ⧸ Ideal.span {(p : A₀)}) (B₀ ⧸ Ideal.span {(p : B₀)}))) :=
    IsWeaklyRegular.of_flat hwA_mod
  have heq_list :
      (xs.map (Ideal.Quotient.mk (Ideal.span {(p : A₀)}))).map
        (algebraMap (A₀ ⧸ Ideal.span {(p : A₀)}) (B₀ ⧸ Ideal.span {(p : B₀)})) =
      (xs.map (algebraMap A₀ B₀)).map (Ideal.Quotient.mk (Ideal.span {(p : B₀)})) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x _ ↦ rfl
  rw [heq_list] at hwB_mod
  have hspan_eq : ((p : B₀) • (⊤ : Submodule B₀ B₀)) = Ideal.span {(p : B₀)} := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_top_eq_map, Algebra.algebraMap_self,
      Ideal.map_id, Submodule.restrictScalars_self]
  let eQ : QuotSMulTop (p : B₀) B₀ ≃+ (B₀ ⧸ Ideal.span {(p : B₀)}) :=
    (Submodule.quotEquivOfEq _ _ hspan_eq).toAddEquiv
  refine (eQ.symm.isWeaklyRegular_congr ?_).mp hwB_mod
  rw [List.forall₂_iff_get]
  refine ⟨rfl, fun n h1 h2 ↦ ?_⟩
  intro q
  induction q using Submodule.Quotient.induction_on with | H b =>
  dsimp only [eQ, xs]
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
  rfl

end RegularityAndFlat

section CauchyDescent

theorem mem_span_of_forall_mem_span_add_p_pow {B : Type u} [CommRing B] {p : ℕ}
    [hcomp : IsAdicComplete (Ideal.span {(p : B)}) B]
    (hp : IsSMulRegular B (p : B)) {g : B}
    (hg : ∀ K : ℕ, IsSMulRegular (B ⧸ Ideal.span {(p : B) ^ K}) g)
    (a : ℕ) {y : B}
    (hmem : ∀ M : ℕ, a + 1 ≤ M → y ∈ Ideal.span {(p : B) ^ a * g, (p : B) ^ M}) :
    y ∈ Ideal.span {(p : B) ^ a * g} := by
  have hy_div : ∃ y' : B, y = (p : B) ^ a * y' := by
    have h1 := hmem (a + 1) (le_refl _)
    rw [Ideal.mem_span_pair] at h1
    obtain ⟨u, v, huv⟩ := h1
    refine ⟨u * g + v * (p : B), ?_⟩
    calc y = u * ((p : B) ^ a * g) + v * (p : B) ^ (a + 1) := huv.symm
      _ = (p : B) ^ a * (u * g + v * (p : B)) := by rw [pow_succ]; ring
  obtain ⟨y', rfl⟩ := hy_div
  have hy'_mem : ∀ n : ℕ, ∃ d r : B, y' = g * d + (p : B) ^ n * r := by
    intro n
    have hn := hmem (a + max 1 n) (by omega)
    rw [Ideal.mem_span_pair] at hn
    obtain ⟨u, v, huv⟩ := hn
    have heq : (p : B) ^ a * y' = (p : B) ^ a * (g * u + (p : B) ^ max 1 n * v) := by
      calc (p : B) ^ a * y'
          = u * ((p : B) ^ a * g) + v * (p : B) ^ (a + max 1 n) := huv.symm
        _ = (p : B) ^ a * (g * u + (p : B) ^ max 1 n * v) := by rw [pow_add]; ring
    have hy'_eq := hp.pow a heq
    obtain ⟨r, hr⟩ := exists_add_of_le (le_max_right 1 n)
    refine ⟨u, (p : B) ^ r * v, ?_⟩
    rw [hy'_eq, hr, pow_add]
    ring
  choose d r hdr using hy'_mem
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      d m ≡ d n [SMOD (Ideal.span {(p : B)} ^ m • (⊤ : Submodule B B))] := by
    intro m n hmn
    rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
      Submodule.restrictScalars_self, Ideal.span_singleton_pow, SModEq.sub_mem,
      ← Ideal.Quotient.eq_zero_iff_mem]
    apply (hg m).right_eq_zero_of_smul
    change Ideal.Quotient.mk (Ideal.span {(p : B) ^ m}) (g * (d m - d n)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hdiff : g * (d m - d n) = (p : B) ^ n * r n - (p : B) ^ m * r m := by
      linear_combination -(hdr m) + hdr n
    rw [hdiff]
    obtain ⟨k, hk⟩ := exists_add_of_le hmn
    refine ⟨(p : B) ^ k * r n - r m, ?_⟩
    rw [hk, pow_add]
    ring
  obtain ⟨d_inf, hd_inf⟩ := hcomp.prec hcauchy
  have hy'_eq : y' = g * d_inf := by
    rw [← sub_eq_zero]
    apply hcomp.haus
    intro m
    rw [SModEq.zero, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
      Submodule.restrictScalars_self, Ideal.span_singleton_pow]
    have hm := hd_inf m
    rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
      Submodule.restrictScalars_self, Ideal.span_singleton_pow, SModEq.sub_mem] at hm
    have heq : y' - g * d_inf = g * (d m - d_inf) + (p : B) ^ m * r m := by
      linear_combination hdr m
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ g hm)
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
  rw [hy'_eq, Ideal.mem_span_singleton]
  exact ⟨d_inf, by ring⟩

end CauchyDescent

section ConductorClearing

private noncomputable def adjoinQuotEquiv {A₀ R₁ : Type u} [CommRing A₀] [CommRing R₁]
    [Algebra A₀ R₁] {θ : R₁}
    (hF_ker : RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial A₀ →+* R₁) =
      Ideal.span {minpoly A₀ θ}) :
    (Polynomial A₀ ⧸ Ideal.span {minpoly A₀ θ}) ≃+*
      Algebra.adjoin A₀ ({θ} : Set R₁) :=
  let Rθ := Algebra.adjoin A₀ ({θ} : Set R₁)
  let ι_Rθ : Polynomial A₀ →+* Rθ :=
    RingHom.codRestrict (Polynomial.aeval θ).toRingHom Rθ fun P ↦ by
      change Polynomial.aeval θ P ∈ Rθ
      dsimp only [Rθ]
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨P, rfl⟩
  have hι_surj : Function.Surjective ι_Rθ := by
    intro ⟨y, hy⟩
    dsimp only [Rθ] at hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨P, hP⟩ := hy
    exact ⟨P, Subtype.ext hP⟩
  have hker_eq : RingHom.ker ι_Rθ = Ideal.span {minpoly A₀ θ} := by
    ext P
    rw [RingHom.mem_ker, ← hF_ker, RingHom.mem_ker]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  (Ideal.quotEquivOfEq hker_eq.symm).trans (RingHom.quotientKerEquivOfSurjective hι_surj)

private noncomputable def adjoinQuotEv {A₀ B₀ : Type u} [CommRing A₀]
    [CommRing B₀] [Algebra A₀ B₀] (θ_min : Polynomial A₀)
    {α : B₀} (hα : Polynomial.aeval α θ_min = 0) :
    (Polynomial A₀ ⧸ Ideal.span {θ_min}) →+* B₀ :=
  Ideal.Quotient.lift (Ideal.span {θ_min}) (Polynomial.aeval α).toRingHom fun P hP ↦ by
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
    change Polynomial.aeval α (θ_min * Q) = 0
    rw [map_mul, hα, zero_mul]

private noncomputable def adjoinRootHom {A₀ R₁ B₀ : Type u} [CommRing A₀] [CommRing R₁]
    [Algebra A₀ R₁] [CommRing B₀] [Algebra A₀ B₀] {θ : R₁}
    (hF_ker : RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial A₀ →+* R₁) =
      Ideal.span {minpoly A₀ θ})
    {α : B₀} (hα : Polynomial.aeval α (minpoly A₀ θ) = 0) :
    Algebra.adjoin A₀ ({θ} : Set R₁) →+* B₀ :=
  (adjoinQuotEv (minpoly A₀ θ) hα).comp (adjoinQuotEquiv hF_ker).symm.toRingHom

private lemma adjoinRootHom_algebraMap {A₀ R₁ B₀ : Type u} [CommRing A₀] [CommRing R₁]
    [Algebra A₀ R₁] [CommRing B₀] [Algebra A₀ B₀] {θ : R₁}
    (hF_ker : RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial A₀ →+* R₁) =
      Ideal.span {minpoly A₀ θ})
    {α : B₀} (hα : Polynomial.aeval α (minpoly A₀ θ) = 0) (x : A₀) :
    adjoinRootHom hF_ker hα (algebraMap A₀ (Algebra.adjoin A₀ ({θ} : Set R₁)) x) =
      algebraMap A₀ B₀ x := by
  let Rθ := Algebra.adjoin A₀ ({θ} : Set R₁)
  have hmk : (adjoinQuotEquiv hF_ker)
      (Ideal.Quotient.mk (Ideal.span {minpoly A₀ θ}) (Polynomial.C x)) = algebraMap A₀ Rθ x :=
    Subtype.ext (Polynomial.aeval_C θ x)
  have hinv : (adjoinQuotEquiv hF_ker).symm (algebraMap A₀ Rθ x) =
      Ideal.Quotient.mk (Ideal.span {minpoly A₀ θ}) (Polynomial.C x) := by
    apply (adjoinQuotEquiv hF_ker).injective
    rw [(adjoinQuotEquiv hF_ker).apply_symm_apply, hmk]
  change adjoinQuotEv (minpoly A₀ θ) hα
      ((adjoinQuotEquiv hF_ker).symm (algebraMap A₀ Rθ x)) = algebraMap A₀ B₀ x
  rw [hinv, adjoinQuotEv, Ideal.Quotient.lift_mk]
  exact Polynomial.aeval_C α x

private noncomputable def condLocHom {A₀ R₁ B₀ : Type u} [CommRing A₀] [CommRing R₁]
    [Algebra A₀ R₁] [CommRing B₀] [Algebra A₀ B₀] {θ : R₁} {c : A₀}
    (hcond : ∀ s : R₁, algebraMap A₀ R₁ c * s ∈ Algebra.adjoin A₀ ({θ} : Set R₁))
    (φθ : Algebra.adjoin A₀ ({θ} : Set R₁) →+* B₀)
    (hφθ : ∀ x : A₀, φθ (algebraMap A₀ _ x) = algebraMap A₀ B₀ x)
    {L : Type u} [CommRing L] (f : B₀ →+* L)
    (u_c : Lˣ) (hu_c : (u_c : L) = f (algebraMap A₀ B₀ c)) :
    R₁ →+* L :=
  let Rθ := Algebra.adjoin A₀ ({θ} : Set R₁)
  let mkRθ (s : R₁) : Rθ := ⟨algebraMap A₀ R₁ c * s, hcond s⟩
  { toFun := fun s ↦ f (φθ (mkRθ s)) * (u_c⁻¹ : Lˣ)
    map_one' := by
      have h1 : mkRθ 1 = algebraMap A₀ Rθ c := Subtype.ext (mul_one _)
      rw [h1, hφθ, ← hu_c, Units.mul_inv]
    map_zero' := by
      have h0 : mkRθ 0 = 0 := Subtype.ext (mul_zero _)
      rw [h0, map_zero, map_zero, zero_mul]
    map_add' := fun s₁ s₂ ↦ by
      have ha' : mkRθ (s₁ + s₂) = mkRθ s₁ + mkRθ s₂ := Subtype.ext (mul_add _ _ _)
      rw [ha', map_add, map_add, add_mul]
    map_mul' := fun s₁ s₂ ↦ by
      apply u_c.isUnit.mul_left_cancel
      have hmul_sub : mkRθ s₁ * mkRθ s₂ = algebraMap A₀ Rθ c * mkRθ (s₁ * s₂) := by
        apply Subtype.ext
        change (algebraMap A₀ R₁ c * s₁) * (algebraMap A₀ R₁ c * s₂) =
          algebraMap A₀ R₁ c * (algebraMap A₀ R₁ c * (s₁ * s₂))
        ring
      have hφ : f (φθ (mkRθ s₁)) * f (φθ (mkRθ s₂)) =
          (u_c : L) * f (φθ (mkRθ (s₁ * s₂))) := by
        have h1 := congrArg (fun x ↦ f (φθ x)) hmul_sub
        have hcL : f (φθ (algebraMap A₀ Rθ c)) = (u_c : L) := by
          rw [hφθ]; exact hu_c.symm
        rw [map_mul, map_mul, map_mul, map_mul, hcL] at h1
        exact h1
      have hcancel : (u_c : L) * (u_c⁻¹ : Lˣ) = 1 := Units.mul_inv u_c
      calc (u_c : L) * (f (φθ (mkRθ (s₁ * s₂))) * (u_c⁻¹ : Lˣ))
          = ((u_c : L) * f (φθ (mkRθ (s₁ * s₂)))) * (u_c⁻¹ : Lˣ) := by ring
        _ = (f (φθ (mkRθ s₁)) * f (φθ (mkRθ s₂))) * (u_c⁻¹ : Lˣ) := by rw [← hφ]
        _ = ((u_c : L) * (u_c⁻¹ : Lˣ)) * f (φθ (mkRθ s₁)) * f (φθ (mkRθ s₂)) *
            (u_c⁻¹ : Lˣ) := by rw [hcancel, one_mul]
        _ = (u_c : L) * ((f (φθ (mkRθ s₁)) * (u_c⁻¹ : Lˣ)) *
            (f (φθ (mkRθ s₂)) * (u_c⁻¹ : Lˣ))) := by ring }

private lemma condLocHom_apply {A₀ R₁ B₀ : Type u} [CommRing A₀] [CommRing R₁]
    [Algebra A₀ R₁] [CommRing B₀] [Algebra A₀ B₀] {θ : R₁} {c : A₀}
    (hcond : ∀ s : R₁, algebraMap A₀ R₁ c * s ∈ Algebra.adjoin A₀ ({θ} : Set R₁))
    (φθ : Algebra.adjoin A₀ ({θ} : Set R₁) →+* B₀)
    (hφθ : ∀ x : A₀, φθ (algebraMap A₀ _ x) = algebraMap A₀ B₀ x)
    {L : Type u} [CommRing L] (f : B₀ →+* L)
    (u_c : Lˣ) (hu_c : (u_c : L) = f (algebraMap A₀ B₀ c)) (s : R₁) :
    (u_c : L) * condLocHom hcond φθ hφθ f u_c hu_c s =
      f (φθ ⟨algebraMap A₀ R₁ c * s, hcond s⟩) := by
  change (u_c : L) * (f (φθ ⟨algebraMap A₀ R₁ c * s, hcond s⟩) * (u_c⁻¹ : Lˣ)) = _
  rw [mul_comm (f (φθ _)), ← mul_assoc, Units.mul_inv, one_mul]

private lemma condLocHom_algebraMap {A₀ R₁ B₀ : Type u} [CommRing A₀] [CommRing R₁]
    [Algebra A₀ R₁] [CommRing B₀] [Algebra A₀ B₀] {θ : R₁} {c : A₀}
    (hcond : ∀ s : R₁, algebraMap A₀ R₁ c * s ∈ Algebra.adjoin A₀ ({θ} : Set R₁))
    (φθ : Algebra.adjoin A₀ ({θ} : Set R₁) →+* B₀)
    (hφθ : ∀ x : A₀, φθ (algebraMap A₀ _ x) = algebraMap A₀ B₀ x)
    {L : Type u} [CommRing L] (f : B₀ →+* L)
    (u_c : Lˣ) (hu_c : (u_c : L) = f (algebraMap A₀ B₀ c)) (x : A₀) :
    condLocHom hcond φθ hφθ f u_c hu_c (algebraMap A₀ R₁ x) =
      f (algebraMap A₀ B₀ x) := by
  let Rθ := Algebra.adjoin A₀ ({θ} : Set R₁)
  have hx : (⟨algebraMap A₀ R₁ c * algebraMap A₀ R₁ x,
      hcond (algebraMap A₀ R₁ x)⟩ : Rθ) = algebraMap A₀ Rθ (c * x) :=
    Subtype.ext (map_mul (algebraMap A₀ R₁) c x).symm
  change f (φθ ⟨algebraMap A₀ R₁ c * algebraMap A₀ R₁ x, _⟩) * (u_c⁻¹ : Lˣ) = _
  rw [hx, hφθ, map_mul (algebraMap A₀ B₀), map_mul f, ← hu_c,
    mul_comm (u_c : L), mul_assoc, Units.mul_inv, mul_one]

private lemma frob_symm_iterate_pow {K : Type*} [CommRing K] (p : ℕ) [Fact p.Prime]
    [CharP K p] [PerfectRing K p] (n : ℕ) (x : K) :
    ((_root_.frobeniusEquiv K p).symm^[n] x) ^ (p ^ n) = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, frobeniusEquiv_symm_pow_p, ih]

private lemma untilt_varpi_mem_Bm {p : ℕ} [Fact p.Prime]
    {A₀ R₁ B₀ B₀_m : Type u} [CommRing A₀] [CommRing R₁]
    [Algebra A₀ R₁] [Module.Finite A₀ R₁]
    [CommRing B₀] [Algebra A₀ B₀]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p B₀] [Fact ¬IsUnit (p : B₀)]
    {θ : R₁} {g : A₀} {a M r : ℕ} (hr : 1 ≤ r)
    (hcond : ∀ s : R₁,
      algebraMap A₀ R₁ ((p : A₀) ^ a * g) * s ∈ Algebra.adjoin A₀ ({θ} : Set R₁))
    (φθ : Algebra.adjoin A₀ ({θ} : Set R₁) →+* B₀)
    (hφθ : ∀ x : A₀, φθ (algebraMap A₀ _ x) = algebraMap A₀ B₀ x)
    {ξ : WittVector p (PreTilt B₀ p)}
    {g_tilt : PreTilt B₀ p} (hg_tilt : g_tilt.untilt = algebraMap A₀ B₀ g)
    {u_pg : B₀ˣ} (hu_pg : (ξ.coeff 0).untilt = (u_pg : B₀) * (p : B₀))
    [CommRing B₀_m] [Nontrivial B₀_m] [Algebra B₀ B₀_m]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p B₀_m] [Fact ¬IsUnit (p : B₀_m)]
    (hBm_reg : IsSMulRegular B₀_m (p : B₀_m))
    (u₀ : B₀_m) (m : ℕ)
    (hu₀_eq : algebraMap B₀ B₀_m g_tilt.untilt * u₀ =
      algebraMap B₀ B₀_m (ξ.coeff 0).untilt ^ m)
    (s : R₁) :
    let c_B : B₀ := algebraMap A₀ B₀ ((p : A₀) ^ a * g)
    let ϖ_r : B₀ := ((_root_.frobeniusEquiv (PreTilt B₀ p) p).symm^[r] (ξ.coeff 0)).untilt
    let b_s : B₀ := φθ ⟨algebraMap A₀ R₁ ((p : A₀) ^ a * g) * s, hcond s⟩
    algebraMap B₀ B₀_m (ϖ_r * b_s) ∈
      (Ideal.span {c_B, (p : B₀) ^ M}).map (algebraMap B₀ B₀_m) := by
  classical
  intro c_B ϖ_r b_s
  let _ : Algebra A₀ B₀_m := ((algebraMap B₀ B₀_m).comp (algebraMap A₀ B₀)).toAlgebra
  have htower : IsScalarTower A₀ B₀ B₀_m := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let L_m := Localization.Away (p : B₀_m)
  have hBm_nzd : Submonoid.powers (p : B₀_m) ≤ B₀_m⁰ := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_left.mpr fun x hx ↦
      hBm_reg.pow n (by simpa only [smul_eq_mul, mul_zero] using hx)
  have hBm_inj : Function.Injective (algebraMap B₀_m L_m) :=
    IsLocalization.injective L_m hBm_nzd
  have hc_unit_Lm : IsUnit ((algebraMap B₀_m L_m).comp (algebraMap B₀ B₀_m) c_B) := by
    have hp_u : IsUnit (algebraMap B₀_m L_m (p : B₀_m)) :=
      IsLocalization.Away.algebraMap_isUnit (p : B₀_m)
    have hg_u : IsUnit (algebraMap B₀_m L_m (algebraMap B₀ B₀_m g_tilt.untilt)) := by
      have hmul : algebraMap B₀_m L_m (algebraMap B₀ B₀_m g_tilt.untilt) *
          algebraMap B₀_m L_m u₀ =
          (algebraMap B₀_m L_m (algebraMap B₀ B₀_m (ξ.coeff 0).untilt)) ^ m := by
        rw [← map_mul, hu₀_eq, map_pow]
      have hrhs_u :
          IsUnit ((algebraMap B₀_m L_m (algebraMap B₀ B₀_m (ξ.coeff 0).untilt)) ^ m) := by
        rw [hu_pg, map_mul (algebraMap B₀ B₀_m), map_natCast, map_mul (algebraMap B₀_m L_m)]
        exact ((u_pg.isUnit.map (algebraMap B₀ B₀_m)).map
          (algebraMap B₀_m L_m) |>.mul hp_u).pow m
      exact isUnit_of_mul_isUnit_left (hmul.symm ▸ hrhs_u)
    dsimp only [c_B]
    rw [RingHom.comp_apply, map_mul (algebraMap A₀ B₀), map_pow (algebraMap A₀ B₀),
      map_natCast, map_mul (algebraMap B₀ B₀_m), map_pow (algebraMap B₀ B₀_m), map_natCast,
      map_mul (algebraMap B₀_m L_m), map_pow (algebraMap B₀_m L_m), ← hg_tilt]
    exact (hp_u.pow a).mul hg_u
  obtain ⟨u_cm, hu_cm⟩ := hc_unit_Lm
  let f_Bm : B₀ →+* L_m := (algebraMap B₀_m L_m).comp (algebraMap B₀ B₀_m)
  have hu_cm' : (u_cm : L_m) = f_Bm (algebraMap A₀ B₀ ((p : A₀) ^ a * g)) := hu_cm
  let ψ_m : R₁ →+* L_m := condLocHom hcond φθ hφθ f_Bm u_cm hu_cm'
  have hψ_m_alg : ∀ x : A₀, ψ_m (algebraMap A₀ R₁ x) = f_Bm (algebraMap A₀ B₀ x) :=
    condLocHom_algebraMap hcond φθ hφθ f_Bm u_cm hu_cm'
  obtain ⟨η, hη⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta
    (p := p) (A := B₀_m)
  let ϖ_η : B₀_m :=
    ((_root_.frobeniusEquiv (PreTilt B₀_m p) p).symm^[r] (η.coeff 0)).untilt
  have hϖ_η_dvd : ϖ_η ∣ algebraMap B₀ B₀_m ϖ_r := by
    have hη_dist : η.IsDistinguished :=
      TauCeti.Perfectoid.IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hη
    obtain ⟨uη, huη⟩ := WittVector.isDistinguished_iff_exists_unit.mp hη_dist
    have hθη : WittVector.fontaineTheta B₀_m p η = 0 :=
      RingHom.mem_ker.mp (hη ▸ Ideal.mem_span_singleton_self η)
    have hϖ_η_pow : ϖ_η ^ (p ^ r) =
        -(WittVector.fontaineTheta B₀_m p (uη : WittVector p (PreTilt B₀_m p))) *
          (p : B₀_m) := by
      have h1 : ϖ_η ^ (p ^ r) = (η.coeff 0).untilt := by
        dsimp only [ϖ_η]; rw [← map_pow, frob_symm_iterate_pow]
      have h2 := congrArg (WittVector.fontaineTheta B₀_m p) huη
      rw [hθη, map_add, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast] at h2
      rw [h1]; linear_combination -h2
    have hϖ_r_pow : (algebraMap B₀ B₀_m ϖ_r) ^ (p ^ r) =
        algebraMap B₀ B₀_m (u_pg : B₀) * (p : B₀_m) := by
      have h1 : ϖ_r ^ (p ^ r) = (ξ.coeff 0).untilt := by
        dsimp only [ϖ_r]; rw [← map_pow, frob_symm_iterate_pow]
      rw [← map_pow, h1, hu_pg, map_mul, map_natCast]
    have huη_u : IsUnit
        (-(WittVector.fontaineTheta B₀_m p (uη : WittVector p (PreTilt B₀_m p)))) :=
      (uη.isUnit.map (WittVector.fontaineTheta B₀_m p)).neg
    obtain ⟨uη', huη'⟩ := huη_u
    have hdiv_pow : ϖ_η ^ (p ^ r * 1) ∣ (algebraMap B₀ B₀_m ϖ_r) ^ (p ^ r) := by
      rw [mul_one, hϖ_r_pow]
      refine ⟨(uη'⁻¹ : B₀_mˣ) * algebraMap B₀ B₀_m (u_pg : B₀), ?_⟩
      rw [hϖ_η_pow, ← huη']
      symm
      calc ((uη' : B₀_m) * (p : B₀_m)) *
            ((uη'⁻¹ : B₀_mˣ) * algebraMap B₀ B₀_m (u_pg : B₀))
          = ((uη' : B₀_m) * (uη'⁻¹ : B₀_mˣ)) *
              algebraMap B₀ B₀_m (u_pg : B₀) * (p : B₀_m) := by ring
        _ = algebraMap B₀ B₀_m (u_pg : B₀) * (p : B₀_m) := by rw [Units.mul_inv, one_mul]
    have h1 :=
      _root_.DirectSummand.pow_p_pow_dvd_imp_dvd_of_perfectoid hBm_reg hη hr r hdiv_pow
    simpa only [pow_one] using h1
  obtain ⟨d_η, hd_η⟩ := hϖ_η_dvd
  have hs_int_A₀ : IsIntegral A₀ s := (Algebra.IsIntegral.of_finite A₀ R₁).isIntegral s
  obtain ⟨P, hP_monic, hP_eval⟩ := hs_int_A₀
  have hs_int_Bm : IsIntegral B₀_m (ψ_m s) := by
    refine ⟨P.map (algebraMap A₀ B₀_m), hP_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp :
        (algebraMap B₀_m L_m).comp (algebraMap A₀ B₀_m) =
          ψ_m.comp (algebraMap A₀ R₁) := by
      ext x
      rw [RingHom.comp_apply, RingHom.comp_apply, hψ_m_alg x]
      rfl
    rw [hcomp, ← Polynomial.hom_eval₂, hP_eval, map_zero]
  obtain ⟨b, hb⟩ := _root_.DirectSummand.untilt_mul_mem_of_isIntegral_away_p
    hBm_reg hη hr hs_int_Bm
  have hbs_Lm : (u_cm : L_m) * ψ_m s = algebraMap B₀_m L_m (algebraMap B₀ B₀_m b_s) :=
    condLocHom_apply hcond φθ hφθ f_Bm u_cm hu_cm' s
  have hmul_Bm : algebraMap B₀ B₀_m (ϖ_r * b_s) = algebraMap B₀ B₀_m c_B * (b * d_η) := by
    apply hBm_inj
    rw [map_mul, map_mul, map_mul, hd_η, map_mul]
    calc (algebraMap B₀_m L_m ϖ_η * algebraMap B₀_m L_m d_η) *
          algebraMap B₀_m L_m (algebraMap B₀ B₀_m b_s)
        = (algebraMap B₀_m L_m ϖ_η * algebraMap B₀_m L_m d_η) *
            ((u_cm : L_m) * ψ_m s) := by rw [hbs_Lm]
      _ = (u_cm : L_m) *
            ((algebraMap B₀_m L_m ϖ_η * ψ_m s) * algebraMap B₀_m L_m d_η) := by ring
      _ = (u_cm : L_m) * (algebraMap B₀_m L_m b * algebraMap B₀_m L_m d_η) := by rw [hb]
      _ = algebraMap B₀_m L_m (algebraMap B₀ B₀_m c_B) *
            (algebraMap B₀_m L_m b * algebraMap B₀_m L_m d_η) := by rw [hu_cm']; rfl
      _ = algebraMap B₀_m L_m (algebraMap B₀ B₀_m c_B) *
            algebraMap B₀_m L_m (b * d_η) := by rw [map_mul]
  rw [hmul_Bm]
  exact Ideal.mul_mem_right _ _
    (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _)))

private lemma ideal_map_mem_of_mod_p_pow {B₀ B₀_m C : Type u}
    [CommRing B₀] [CommRing B₀_m] [CommRing C]
    (f : B₀ →+* B₀_m) (ι_C : B₀ →+* C) (p M : ℕ)
    (ψ : B₀_m →+* (C ⧸ Ideal.span {(p : C)} ^ M))
    (hψ_eq : ∀ x : B₀, ψ (f x) = Ideal.Quotient.mk (Ideal.span {(p : C)} ^ M) (ι_C x))
    {J' : Ideal B₀} (hpM : (p : B₀) ^ M ∈ J') {y : B₀} (hy : f y ∈ J'.map f) :
    ι_C y ∈ J'.map ι_C := by
  let pM_C : Ideal C := Ideal.span {(p : C)} ^ M
  have hpM_le_C : pM_C ≤ J'.map ι_C := by
    dsimp only [pM_C]
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    have h1 : (p : C) ^ M = ι_C ((p : B₀) ^ M) := by rw [map_pow, map_natCast]
    rw [h1]
    exact Ideal.mem_map_of_mem _ hpM
  have hmem_mod : Ideal.Quotient.mk pM_C (ι_C y) ∈
      (J'.map ι_C).map (Ideal.Quotient.mk pM_C) := by
    have hψ_comp : ψ.comp f = (Ideal.Quotient.mk pM_C).comp ι_C :=
      RingHom.ext fun x ↦ hψ_eq x
    rw [Ideal.map_map, ← hψ_comp, ← Ideal.map_map, ← hψ_eq y]
    exact Ideal.mem_map_of_mem ψ hy
  rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem_mod
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := hmem_mod
  have hdiff : ι_C y - w₀ ∈ pM_C :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hw₀_eq, sub_self])
  have heq : ι_C y = w₀ + (ι_C y - w₀) := by ring
  rw [heq]
  exact Ideal.add_mem _ hw₀_mem (hpM_le_C hdiff)

private lemma pi_mul_bs_mem_span_add_p_pow {p : ℕ} [Fact p.Prime]
    {A₀ R₁ B₀ : Type u} [CommRing A₀] [CommRing R₁]
    [Algebra A₀ R₁] [Module.Finite A₀ R₁]
    [CommRing B₀] [Algebra A₀ B₀]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p B₀] [Fact ¬IsUnit (p : B₀)]
    (hBp : IsSMulRegular B₀ (p : B₀))
    {θ : R₁} {g : A₀} {a M r : ℕ} (hM_ge : a + 1 ≤ M) (hr : 1 ≤ r)
    (hcond : ∀ s : R₁,
      algebraMap A₀ R₁ ((p : A₀) ^ a * g) * s ∈ Algebra.adjoin A₀ ({θ} : Set R₁))
    (φθ : Algebra.adjoin A₀ ({θ} : Set R₁) →+* B₀)
    (hφθ : ∀ x : A₀, φθ (algebraMap A₀ _ x) = algebraMap A₀ B₀ x)
    {ξ : WittVector p (PreTilt B₀ p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta B₀ p) = Ideal.span {ξ})
    {g_tilt : PreTilt B₀ p} (hg_tilt : g_tilt.untilt = algebraMap A₀ B₀ g)
    (hg_mod : IsSMulRegular (PreTilt B₀ p ⧸ Ideal.span {ξ.coeff 0})
      (Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) g_tilt))
    {u_pg : B₀ˣ} (hu_pg : (ξ.coeff 0).untilt = (u_pg : B₀) * (p : B₀))
    (s : R₁) :
    let w_k (k : ℕ) : PreTilt B₀ p :=
      (_root_.frobeniusEquiv (PreTilt B₀ p) p).symm^[k] (ξ.coeff 0)
    let g_k (k : ℕ) : PreTilt B₀ p :=
      (_root_.frobeniusEquiv (PreTilt B₀ p) p).symm^[k] g_tilt
    let π_r : B₀ := (g_k r).untilt * (w_k r).untilt
    let c_B : B₀ := algebraMap A₀ B₀ ((p : A₀) ^ a * g)
    let b_s : B₀ := φθ ⟨algebraMap A₀ R₁ ((p : A₀) ^ a * g) * s, hcond s⟩
    π_r * b_s ∈ Ideal.span {c_B, (p : B₀) ^ M} := by
  intro w_k g_k π_r c_B b_s
  let ϖ_k (k : ℕ) : B₀ := (w_k k).untilt
  let g_r (k : ℕ) : B₀ := (g_k k).untilt
  have hM_pos : 1 ≤ M := le_trans (Nat.le_add_left 1 a) hM_ge
  let m : ℕ := M * p ^ r
  have hm_pos : 1 ≤ m := Nat.mul_pos hM_pos (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  obtain ⟨B₀_m, _, _, _, _, _, u₀, ψ, hBm_reg, hu₀_eq, hψ_eq⟩ :=
    _root_.DirectSummand.exists_invert_g_perfectoid_with_mod_map hBp hξ hg_mod hm_pos hM_pos
  have hmem_Bm : algebraMap B₀ B₀_m (ϖ_k r * b_s) ∈
      (Ideal.span {c_B, (p : B₀) ^ M}).map (algebraMap B₀ B₀_m) :=
    untilt_varpi_mem_Bm hr hcond φθ hφθ hg_tilt hu_pg hBm_reg u₀ m hu₀_eq s
  let J' : Ideal B₀ := Ideal.span {c_B, (p : B₀) ^ M}
  have hpM_J' : (p : B₀) ^ M ∈ J' := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hmem_C := ideal_map_mem_of_mod_p_pow (algebraMap B₀ B₀_m) _ p M ψ hψ_eq hpM_J' hmem_Bm
  have hb_r_mem : (ϖ_k r) ^ m ∈ J' := by
    have hm_eq : (ϖ_k r) ^ m = ((ϖ_k r) ^ (p ^ r)) ^ M := by
      dsimp only [m]; rw [mul_comm M (p ^ r), pow_mul]
    have h2 : (ϖ_k r) ^ (p ^ r) = (u_pg : B₀) * (p : B₀) := by
      dsimp only [ϖ_k, w_k]; rw [← map_pow, frob_symm_iterate_pow, hu_pg]
    rw [hm_eq, h2, mul_pow]
    exact Ideal.mul_mem_left _ _ hpM_J'
  have : DirectedSystem (_root_.DirectSummand.FracStage g_r (fun k ↦ (ϖ_k k) ^ m))
      (fun _ _ h ↦ _root_.DirectSummand.fracTrans p g_r (fun k ↦ (ϖ_k k) ^ m)
        (_root_.DirectSummand.untilt_frob_symm_pow g_tilt)
        (_root_.DirectSummand.untilt_frob_symm_pow_pow (ξ.coeff 0) m) h) :=
    _root_.DirectSummand.fracTrans_directed p g_r (fun k ↦ (ϖ_k k) ^ m)
      (_root_.DirectSummand.untilt_frob_symm_pow g_tilt)
      (_root_.DirectSummand.untilt_frob_symm_pow_pow (ξ.coeff 0) m)
  have hres := _root_.DirectSummand.fracLimit_elim_mem_ideal p g_r (fun k ↦ (ϖ_k k) ^ m)
    (_root_.DirectSummand.untilt_frob_symm_pow g_tilt)
    (_root_.DirectSummand.untilt_frob_symm_pow_pow (ξ.coeff 0) m)
    J' (ϖ_k r * b_s) r hb_r_mem hmem_C
  simpa only [π_r, g_r, ϖ_k, mul_assoc] using hres

theorem conductor_denominator_clear {p : ℕ} [Fact p.Prime]
    {A₀ R₁ B₀ : Type u} [CommRing A₀] [CommRing R₁]
    [Algebra A₀ R₁] [Module.Finite A₀ R₁]
    [CommRing B₀] [Algebra A₀ B₀]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p B₀] [Fact ¬IsUnit (p : B₀)]
    (hBp : IsSMulRegular B₀ (p : B₀))
    {θ : R₁} {g : A₀} {a : ℕ}
    (hg_reg_pow :
      ∀ K : ℕ, IsSMulRegular (B₀ ⧸ Ideal.span {(p : B₀) ^ K}) (algebraMap A₀ B₀ g))
    (hF_ker : RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial A₀ →+* R₁) =
      Ideal.span {minpoly A₀ θ})
    (hcond : ∀ s : R₁,
      algebraMap A₀ R₁ ((p : A₀) ^ a * g) * s ∈ Algebra.adjoin A₀ ({θ} : Set R₁))
    {α : B₀} (hα : Polynomial.aeval α (minpoly A₀ θ) = 0)
    {ξ : WittVector p (PreTilt B₀ p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta B₀ p) = Ideal.span {ξ})
    {g_tilt : PreTilt B₀ p}
    (hg_tilt : g_tilt.untilt = algebraMap A₀ B₀ g)
    (hg_mod : IsSMulRegular (PreTilt B₀ p ⧸ Ideal.span {ξ.coeff 0})
      (Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) g_tilt))
    {r : ℕ} (hr : 1 ≤ r) :
    let L₀ := Localization.Away (algebraMap A₀ B₀ ((p : A₀) * g))
    ∃ (π_r : B₀) (u_pg : B₀ˣ) (ψ₀ : R₁ →+* L₀),
      π_r ^ (p ^ r) = (u_pg : B₀) * algebraMap A₀ B₀ ((p : A₀) * g) ∧
      (∀ x : A₀,
        ψ₀ (algebraMap A₀ R₁ x) = algebraMap B₀ L₀ (algebraMap A₀ B₀ x)) ∧
      (∀ s : R₁,
        ∃ d : B₀, algebraMap B₀ L₀ d = algebraMap B₀ L₀ π_r * ψ₀ s) := by
  classical
  intro L₀
  let φθ := adjoinRootHom hF_ker hα
  have hφθ_alg : ∀ x : A₀, φθ (algebraMap A₀ _ x) = algebraMap A₀ B₀ x :=
    adjoinRootHom_algebraMap hF_ker hα
  let c_B : B₀ := algebraMap A₀ B₀ ((p : A₀) ^ a * g)
  have hcB_eq : c_B = (p : B₀) ^ a * algebraMap A₀ B₀ g := by
    dsimp only [c_B]
    rw [map_mul, map_pow, map_natCast]
  have hc_unit_L₀ : IsUnit (algebraMap B₀ L₀ c_B) := by
    have hpg : IsUnit (algebraMap B₀ L₀ (algebraMap A₀ B₀ ((p : A₀) * g))) :=
      IsLocalization.Away.algebraMap_isUnit _
    have hmul : algebraMap B₀ L₀ (p : B₀) * algebraMap B₀ L₀ (algebraMap A₀ B₀ g) =
        algebraMap B₀ L₀ (algebraMap A₀ B₀ ((p : A₀) * g)) := by
      rw [← map_mul, ← map_natCast (algebraMap A₀ B₀) p, ← map_mul]
    have hp_u : IsUnit (algebraMap B₀ L₀ (p : B₀)) :=
      isUnit_of_mul_isUnit_left (hmul.symm ▸ hpg)
    have hg_u : IsUnit (algebraMap B₀ L₀ (algebraMap A₀ B₀ g)) :=
      isUnit_of_mul_isUnit_right (hmul.symm ▸ hpg)
    have hc_eq : algebraMap B₀ L₀ c_B =
        algebraMap B₀ L₀ (p : B₀) ^ a * algebraMap B₀ L₀ (algebraMap A₀ B₀ g) := by
      rw [← map_pow, ← map_mul, ← hcB_eq]
    rw [hc_eq]
    exact (hp_u.pow a).mul hg_u
  obtain ⟨u_c, hu_c⟩ := hc_unit_L₀
  have hu_c' :
      (u_c : L₀) = algebraMap B₀ L₀ (algebraMap A₀ B₀ ((p : A₀) ^ a * g)) := hu_c
  let ψ₀ : R₁ →+* L₀ := condLocHom hcond φθ hφθ_alg (algebraMap B₀ L₀) u_c hu_c'
  have hψ₀_alg : ∀ x : A₀,
      ψ₀ (algebraMap A₀ R₁ x) = algebraMap B₀ L₀ (algebraMap A₀ B₀ x) :=
    condLocHom_algebraMap hcond φθ hφθ_alg (algebraMap B₀ L₀) u_c hu_c'
  have hξ_dist : ξ.IsDistinguished :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hξ
  obtain ⟨uB, huB⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ_dist
  have hθξ : WittVector.fontaineTheta B₀ p ξ = 0 :=
    RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)
  have hw_untilt_eq : (ξ.coeff 0).untilt =
      -(WittVector.fontaineTheta B₀ p (uB : WittVector p (PreTilt B₀ p))) * (p : B₀) := by
    have h2 := congrArg (WittVector.fontaineTheta B₀ p) huB
    rw [hθξ, map_add, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast] at h2
    linear_combination -h2
  have huB_unit :
      IsUnit (-(WittVector.fontaineTheta B₀ p (uB : WittVector p (PreTilt B₀ p)))) :=
    (uB.isUnit.map (WittVector.fontaineTheta B₀ p)).neg
  obtain ⟨u_pg, hu_pg⟩ := huB_unit
  have hw_untilt_u : (ξ.coeff 0).untilt = (u_pg : B₀) * (p : B₀) := by
    rw [hw_untilt_eq, hu_pg]
  let w_k (k : ℕ) : PreTilt B₀ p :=
    (_root_.frobeniusEquiv (PreTilt B₀ p) p).symm^[k] (ξ.coeff 0)
  let g_k (k : ℕ) : PreTilt B₀ p :=
    (_root_.frobeniusEquiv (PreTilt B₀ p) p).symm^[k] g_tilt
  let π_r : B₀ := (g_k r).untilt * (w_k r).untilt
  have hπ_pow : π_r ^ (p ^ r) = (u_pg : B₀) * algebraMap A₀ B₀ ((p : A₀) * g) := by
    have h1 : (g_k r).untilt ^ (p ^ r) = algebraMap A₀ B₀ g := by
      dsimp only [g_k]; rw [← map_pow, frob_symm_iterate_pow, hg_tilt]
    have h2 : (w_k r).untilt ^ (p ^ r) = (u_pg : B₀) * (p : B₀) := by
      dsimp only [w_k]; rw [← map_pow, frob_symm_iterate_pow, hw_untilt_u]
    dsimp only [π_r]
    rw [mul_pow, h1, h2, map_mul, map_natCast]
    ring
  refine ⟨π_r, u_pg, ψ₀, hπ_pow, hψ₀_alg, fun s ↦ ?_⟩
  let b_s : B₀ := φθ ⟨algebraMap A₀ R₁ ((p : A₀) ^ a * g) * s, hcond s⟩
  have hmem_all : ∀ M : ℕ, a + 1 ≤ M →
      π_r * b_s ∈ Ideal.span {(p : B₀) ^ a * algebraMap A₀ B₀ g, (p : B₀) ^ M} := by
    intro M hM_ge
    rw [← hcB_eq]
    exact pi_mul_bs_mem_span_add_p_pow hBp hM_ge hr hcond φθ hφθ_alg hξ hg_tilt hg_mod
      hw_untilt_u s
  have hmem_span : π_r * b_s ∈ Ideal.span {(p : B₀) ^ a * algebraMap A₀ B₀ g} :=
    @mem_span_of_forall_mem_span_add_p_pow B₀ _ p inferInstance hBp (algebraMap A₀ B₀ g)
      hg_reg_pow a (π_r * b_s) hmem_all
  rw [← hcB_eq, Ideal.mem_span_singleton] at hmem_span
  obtain ⟨d, hd⟩ := hmem_span
  refine ⟨d, u_c.isUnit.mul_left_cancel ?_⟩
  have hbs_L₀ : (u_c : L₀) * ψ₀ s = algebraMap B₀ L₀ b_s :=
    condLocHom_apply hcond φθ hφθ_alg (algebraMap B₀ L₀) u_c hu_c' s
  calc (u_c : L₀) * algebraMap B₀ L₀ d
      = algebraMap B₀ L₀ c_B * algebraMap B₀ L₀ d := by rw [hu_c]
    _ = algebraMap B₀ L₀ (π_r * b_s) := by rw [← map_mul, ← hd]
    _ = algebraMap B₀ L₀ π_r * algebraMap B₀ L₀ b_s := map_mul _ _ _
    _ = algebraMap B₀ L₀ π_r * ((u_c : L₀) * ψ₀ s) := by rw [hbs_L₀]
    _ = (u_c : L₀) * (algebraMap B₀ L₀ π_r * ψ₀ s) := by ring

end ConductorClearing

end MixedConductor

end BigCohenMacaulay
end

section
-- descent
open Ideal IsLocalRing RingTheory.Sequence
namespace BigCohenMacaulay
set_option maxHeartbeats 1300000 in
theorem descend : ∀ (p m : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p],
    let A := MvPowerSeries (Fin m) (WittVector p k)
    ∀ (S : Type) [CommRing S] [Algebra A S] [Module.Finite A S]
    (B : Type) [CommRing B] [Nontrivial B] [Fact ¬ IsUnit (p : B)]
    [IsAdicComplete (Ideal.span {(p : B)}) B] [Algebra A B]
    (θ : S) (g : A) (a : ℕ),
    IsSMulRegular B (p : B) → ((∃ t : B, t^p ∣ (p : B) ∧ IsAdicComplete (Ideal.span {t}) B) ∧
    (Function.Surjective fun x : ModP B p ↦ x ^ p) ∧
    (RingHom.ker (WittVector.fontaineTheta B p)).IsPrincipal) →
    (∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
      (B ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A B))) →
    IsSMulRegular (A ⧸ Ideal.span {(p : A)}) g →
    RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial A →+* S) =
      Ideal.span {minpoly A θ} →
    (∀ s : S, algebraMap A S ((p : A)^a * g) * s ∈ Algebra.adjoin A ({θ} : Set S)) →
    (∃ t : PreTilt B p, t.untilt = algebraMap A B g) →
    (∃ α : B, Polynomial.aeval α (minpoly A θ) = 0) →
    RingTheory.Sequence.IsWeaklyRegular B
        (((p : A) :: List.ofFn (MvPowerSeries.X : Fin m → A)).map (algebraMap A B)) ∧
      IsSMulRegular B (algebraMap A B ((p : A) * g)) ∧
      ∀ r : ℕ, 1 ≤ r →
        let L₀ := Localization.Away (algebraMap A B ((p : A) * g))
        ∃ (π_r : B) (u_pg : Bˣ) (ψ₀ : S →+* L₀),
          π_r ^ (p ^ r) = (u_pg : B) * algebraMap A B ((p : A) * g) ∧
          (∀ a : A, ψ₀ (algebraMap A S a) = algebraMap B L₀ (algebraMap A B a)) ∧
          (∀ y : S, ∃ b : B, algebraMap B L₀ b = algebraMap B L₀ π_r * ψ₀ y) := by
  intro p m _ k _ _ _ A S _ _ _ B₀ _ _ _ _ _ θ g a hB₀p hp hAB₀_ff hg_reg_modp hF_ker hcond ht hr
  have : TauCeti.Perfectoid.IsIntegralPerfectoid p B₀ :=
    ⟨hp.1,hp.2.1,fun _ _ ↦ hp.2.2⟩
  obtain ⟨g_tilt,hg_tilt⟩ := ht
  obtain ⟨α,hα⟩ := hr
  obtain ⟨ξ, hξ⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta
    (p := p) (A := B₀)
  obtain ⟨_, hξ_dist, eB₀, heB₀_mk⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_converse_of_ker_fontaineTheta_eq_span hξ
  let _ : Algebra (A ⧸ Ideal.span {(p : A)}) (B₀ ⧸ Ideal.span {(p : B₀)}) :=
    (Ideal.quotientMap (Ideal.span {(p : B₀)}) (algebraMap A B₀) fun r hr ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
      rw [Ideal.mem_comap, map_mul, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)).toAlgebra
  have hff1' :
      Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A)}) (B₀ ⧸ Ideal.span {(p : B₀)}) := by
    have h1A : Ideal.span {(p : A) ^ 1} = Ideal.span {(p : A)} := by rw [pow_one]
    have h1B : (Ideal.span {(p : A) ^ 1}).map (algebraMap A B₀) = Ideal.span {(p : B₀)} := by
      rw [pow_one, Ideal.map_span, Set.image_singleton, map_natCast]
    refine _root_.DirectSummand.faithfullyFlat_of_ringEquiv
      (Ideal.quotEquivOfEq h1A) (Ideal.quotEquivOfEq h1B) (fun r ↦ ?_) (hAB₀_ff 1)
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
    have h1 : algebraMap (A ⧸ Ideal.span {(p : A) ^ 1})
        (B₀ ⧸ (Ideal.span {(p : A) ^ 1}).map (algebraMap A B₀)) (Ideal.Quotient.mk _ z) =
        Ideal.Quotient.mk _ (algebraMap A B₀ z) := by
      rw [← Ideal.Quotient.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply A (A ⧸ Ideal.span {(p : A) ^ 1}),
        IsScalarTower.algebraMap_apply A B₀, Ideal.Quotient.algebraMap_eq]
    rw [h1]
    exact (Ideal.quotEquivOfEq_mk h1B _).trans (by rw [Ideal.quotEquivOfEq_mk h1A]; rfl)
  have hg_reg_B₀_modp : IsSMulRegular (B₀ ⧸ Ideal.span {(p : B₀)})
      (Ideal.Quotient.mk (Ideal.span {(p : B₀)}) (algebraMap A B₀ g)) := by
    have hg_A : IsSMulRegular (A ⧸ Ideal.span {(p : A)})
        (Ideal.Quotient.mk (Ideal.span {(p : A)}) g) := fun a₁ a₂ ha ↦ hg_reg_modp (by
      obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective a₁
      obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective a₂
      exact ha)
    exact MixedConductor.isSMulRegular_algebraMap_of_flat
      (A := A ⧸ Ideal.span {(p : A)}) (B := B₀ ⧸ Ideal.span {(p : B₀)}) hg_A
  have hg_reg_pow : ∀ K : ℕ,
      IsSMulRegular (B₀ ⧸ Ideal.span {(p : B₀) ^ K}) (algebraMap A B₀ g) :=
    fun K a₁ a₂ ha ↦
    MixedConductor.isSMulRegular_mod_p_pow_of_isSMulRegular_mod_p hB₀p (fun x₁ x₂ hx ↦ by
      obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
      obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
      exact hg_reg_B₀_modp hx) K ha
  have hg_mod : IsSMulRegular (PreTilt B₀ p ⧸ Ideal.span {ξ.coeff 0})
      (Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) g_tilt) := by
    let eMod :
        (B₀ ⧸ Ideal.span {(p : B₀)}) ≃+* (PreTilt B₀ p ⧸ Ideal.span {ξ.coeff 0}) :=
      (Ideal.quotientEquiv _ _ eB₀.symm (by
        rw [Ideal.map_span, Set.image_singleton, map_natCast])).trans hξ_dist.modPQuotientEquiv
    have heMod_g : eMod (Ideal.Quotient.mk (Ideal.span {(p : B₀)}) (algebraMap A B₀ g)) =
        Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) g_tilt := by
      have h1 : eB₀.symm (algebraMap A B₀ g) =
          Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p g_tilt) := by
        apply eB₀.injective
        rw [eB₀.apply_symm_apply, heB₀_mk, WittVector.fontaineTheta_teichmuller, hg_tilt]
      change hξ_dist.modPQuotientEquiv
        (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (PreTilt B₀ p) ⧸ Ideal.span {ξ})})
          (eB₀.symm (algebraMap A B₀ g))) = _
      rw [h1]
      exact (hξ_dist.modPQuotientEquiv_mk_mk (WittVector.teichmuller p g_tilt)).trans (by
        rw [WittVector.teichmuller_coeff_zero])
    intro a₁ a₂ ha
    apply eMod.symm.injective
    apply hg_reg_B₀_modp
    apply eMod.injective
    change eMod
        (Ideal.Quotient.mk (Ideal.span {(p : B₀)}) (algebraMap A B₀ g) * eMod.symm a₁) =
      eMod (Ideal.Quotient.mk (Ideal.span {(p : B₀)}) (algebraMap A B₀ g) * eMod.symm a₂)
    rw [map_mul, map_mul, heMod_g, eMod.apply_symm_apply, eMod.apply_symm_apply]
    exact ha
  have hg_reg_B₀ : IsSMulRegular B₀ (algebraMap A B₀ g) :=
    MixedConductor.isSMulRegular_of_isSMulRegular_mod_p_pow
      (p := p) inferInstance hg_reg_pow
  have hpg_reg_B₀ : IsSMulRegular B₀ (algebraMap A B₀ ((p : A) * g)) := by
    rw [map_mul, map_natCast]
    exact hB₀p.mul hg_reg_B₀

  refine ⟨MixedConductor.isWeaklyRegular_cons_p_mvPowerSeries hB₀p inferInstance, hpg_reg_B₀,?_⟩
  intro r hr
  exact MixedConductor.conductor_denominator_clear hB₀p hg_reg_pow hF_ker hcond hα hξ
    hg_tilt hg_mod hr
end BigCohenMacaulay
end

theorem OMA.solution : OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H3_R1_H2_R1.H3 := BigCohenMacaulay.descend
