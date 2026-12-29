import OMAReductions.R_OeisA195441_conjecture_R4
import Mathlib

/-!
Selberg 筛改编自 AxiomMath/PrimeNumberTheoremAnd 的 Mathlib/NumberTheory/Sieve
及 BrunTitchmarsh，Apache-2.0。已展开局部记号并适配当前 Mathlib 版本。
-/

/-
将阶乘对数展开成 von Mangoldt 加权和。选择 54 项使线性项抵消，
在首个区间保留主项，并用筛法控制后续正权重。所有对数的舍入方向
都通过比较整数幂检验。
-/
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module aux_results
-/

noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

namespace ArithmeticFunction.IsMultiplicative

variable {R : Type*}

theorem prod_factors_of_mult (f : ArithmeticFunction ℝ)
    (h_mult : ArithmeticFunction.IsMultiplicative f) {l : ℕ} (hl : Squarefree l) :
    ∏ a ∈ l.primeFactors, f a = f l := by
  rw [←IsMultiplicative.map_prod_of_subset_primeFactors h_mult l _ Finset.Subset.rfl,
    Nat.prod_primeFactors_of_squarefree hl]

end ArithmeticFunction.IsMultiplicative

namespace Aux
theorem sum_over_dvd_ite {α : Type _} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
  by
  rw [←Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]

theorem ite_sum_zero {p : Prop} [Decidable p] (s : Finset ℕ) (f : ℕ → ℝ) :
    (if p then (∑ x ∈ s, f x) else 0) = ∑ x ∈ s, if p then f x else 0 := by
  split_ifs <;> simp

theorem conv_lambda_sq_larger_sum (f : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors,
        ∑ d1 ∈ d.divisors,
          ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0) =
      ∑ d ∈ n.divisors,
        ∑ d1 ∈ n.divisors,
          ∑ d2 ∈ n.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0 := by
  apply sum_congr rfl; intro d hd
  rw [mem_divisors] at hd
  simp_rw [←Nat.divisors_filter_dvd_of_dvd hd.2 hd.1, sum_filter, ←ite_and, ite_sum_zero,
    ←ite_and]
  congr with d1
  congr with d2
  congr
  rw [eq_iff_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ h, ?_⟩
  rintro rfl
  exact ⟨Nat.dvd_lcm_left d1 d2, Nat.dvd_lcm_right d1 d2, rfl⟩

theorem moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]--
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [if_pos rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime,
        hmul]

      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
    · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
  · rw [if_neg hl, sum_eq_zero]; intro d hd
    rw [if_neg, smul_zero]
    by_contra h; rw [←h] at hd; exact hl (dvd_of_mem_divisors hd)

theorem moebius_inv_dvd_lower_bound' {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then μ d else 0) = if l = m then μ l else 0 := by
  rw [←moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
    sum_over_dvd_ite hP.ne_zero hm]
  simp_rw[ite_and, ←sum_filter, filter_comm]

theorem moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  norm_cast
  apply moebius_inv_dvd_lower_bound' hP l m hm

theorem multiplicative_zero_of_zero_dvd (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    {m n : ℕ} (h_sq : Squarefree n) (hmn : m ∣ n) (h_zero : f m = 0) : f n = 0 := by
  rcases hmn with ⟨k, rfl⟩
  simp only [MulZeroClass.zero_mul,
    h_mult.map_mul_of_coprime (coprime_of_squarefree_mul h_sq), h_zero]

theorem div_mult_of_dvd_squarefree (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    (l d : ℕ) (hdl : d ∣ l) (hl : Squarefree l) (hd : f d ≠ 0) : f l / f d = f (l / d) := by
  apply div_eq_of_eq_mul hd
  rw [← h_mult.right, Nat.div_mul_cancel hdl]
  apply coprime_of_squarefree_mul
  convert hl
  exact Nat.div_mul_cancel hdl

theorem inv_sub_antitoneOn_gt
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c : R) :
    AntitoneOn (fun x:R ↦ (x-c)⁻¹) (Set.Ioi c) := by
  refine antitoneOn_iff_forall_lt.mpr ?_
  intro a ha b hb hab
  rw [Set.mem_Ioi] at ha hb
  gcongr

theorem inv_sub_antitoneOn_Icc
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c : R) (ha : c < a) :
    AntitoneOn (fun x ↦ (x-c)⁻¹) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · exact inv_sub_antitoneOn_gt c |>.mono <| (Set.Icc_subset_Ioi_iff hab).mpr ha
  · simp [hab, Set.Subsingleton.antitoneOn]

theorem inv_antitoneOn_pos {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    AntitoneOn (fun x:R ↦ x⁻¹) (Set.Ioi 0) := by
  convert inv_sub_antitoneOn_gt (R:=R) 0; ring

theorem inv_antitoneOn_Icc {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : R) (ha : 0 < a) :
    AntitoneOn (fun x ↦ x⁻¹) (Set.Icc a b) := by
  convert inv_sub_antitoneOn_Icc a b 0 ha; ring

theorem log_add_one_le_sum_inv (n : ℕ) :
    Real.log ↑(n+1) ≤ ∑ d ∈ Finset.Icc 1 n, (d:ℝ)⁻¹ := by
  calc _ = ∫ x in (1)..↑(n+1), x⁻¹ := ?_
       _ = ∫ x in (1:ℕ)..↑(n+1), x⁻¹ := ?_
       _ ≤ _ := ?_
  · rw[integral_inv (by simp[(show ¬ (1:ℝ) ≤ 0 by norm_num)] )]; congr; ring
  · congr; norm_num
  · apply AntitoneOn.integral_le_sum_Ico (by norm_num)
    apply inv_antitoneOn_Icc
    norm_num

theorem log_le_sum_inv (y : ℝ) (hy : 1 ≤ y) :
    Real.log y ≤ ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ := by
  calc _ ≤ Real.log ↑(Nat.floor y + 1) := ?_
       _ ≤ _ := ?_
  · gcongr
    apply (le_ceil y).trans
    norm_cast
    exact ceil_le_floor_add_one y
  · apply log_add_one_le_sum_inv

theorem sum_inv_le_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹ ≤ 1 + Real.log ↑n :=
  by
  rw [← Finset.sum_erase_add (Icc 1 n) _ (by simp [hn] : 1 ∈ Icc 1 n), add_comm]
  gcongr
  · norm_num
  simp only [Icc_erase_left]
  calc
    ∑ d ∈ Ico 2 (n + 1), (d : ℝ)⁻¹ = ∑ d ∈ Ico 2 (n + 1), (↑(d + 1) - 1)⁻¹ := ?_
    _ ≤ ∫ x in (2).. ↑(n + 1), (x - 1)⁻¹  := ?_
    _ = Real.log ↑n := ?_
  · congr; norm_num;
  · apply @AntitoneOn.sum_le_integral_Ico 2 (n + 1) fun x : ℝ => (x - 1)⁻¹
    · linarith [hn]
    apply inv_sub_antitoneOn_Icc; norm_num
  rw [intervalIntegral.integral_comp_sub_right _ 1, integral_inv]
  · norm_num
  norm_num; simp[hn, show (0:ℝ) < 1 by norm_num]

theorem sum_inv_le_log_real (y : ℝ) (hy : 1 ≤ y) :
    ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ ≤ 1 + Real.log y := by
  trans (1 + Real.log (⌊y⌋₊))
  · apply sum_inv_le_log (⌊y⌋₊)
    apply le_floor; norm_cast
  gcongr
  · norm_cast; apply Nat.lt_of_succ_le; apply le_floor; norm_cast
  · apply floor_le; linarith

theorem sum_pow_cardDistinctFactors_div_self_le_log_pow {P k : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if d ≤ x then (k:ℝ) ^ (ω d) / (d : ℝ) else (0 : ℝ))
    ≤ (1 + Real.log x) ^ k := by
  have hx_pos : 0 < x := by
    linarith
  calc
    _ = ∑ d ∈ P.divisors,
          ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
            if ∏ i, a i = d ∧ d ∣ P then if ↑d ≤ x then (d : ℝ)⁻¹ else 0 else 0 := ?_
    _ = ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ∏ i, a i ∣ P then if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 else 0 := ?_
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 := ?_ -- do we need this one?
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          ∏ i, if ↑(a i) ≤ x then (a i : ℝ)⁻¹ else 0 := ?_
    _ = ∏ _i : Fin k, ∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0 := by rw [prod_univ_sum]
    _ = (∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0) ^ k := by
      rw [prod_const, Finset.card_fin]
    _ ≤ (1 + Real.log x) ^ k := ?_

  · apply sum_congr rfl; intro d hd
    rw [mem_divisors] at hd
    simp_rw [ite_and];
    rw [← sum_filter, Finset.sum_const, ← finMulAntidiag_eq_piFinset_divisors_filter hd.1 hd.2,
      card_finMulAntidiag_of_squarefree <| hP.squarefree_of_dvd hd.1, if_pos hd.1]
    simp only [div_eq_mul_inv, nsmul_eq_mul, cast_pow, mul_ite, mul_zero]
  · rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_eq_single (∏ i, a i)]
    · apply if_ctx_congr _ _ (fun _ => rfl)
      · rw [Iff.comm, iff_and_self]; exact fun _ => rfl
      · intro; rw [cast_prod, ← prod_inv_distrib]
    · exact fun d _ hd_ne ↦ if_neg fun h => hd_ne.symm h.1
    · exact fun h ↦ if_neg fun h' => h (mem_divisors.mpr ⟨h'.2, hP.ne_zero⟩)
  · apply sum_le_sum; intro a _
    by_cases h : (∏ i, a i ∣ P)
    · rw [if_pos h]
    rw [if_neg h]
    split_ifs with h'
    · apply prod_nonneg; intro i _; norm_num
    · rfl
  · apply sum_le_sum; intro a ha
    split_ifs with h
    · gcongr with i hi
      rw [if_pos]
      apply le_trans _ h
      norm_cast
      rw [←prod_erase_mul (a:=i) (h:= hi)]
      apply Nat.le_mul_of_pos_left
      rw [Fintype.mem_piFinset] at ha
      apply prod_pos; intro j _; apply pos_of_mem_divisors (ha j)
    · apply prod_nonneg; intro j _
      split_ifs
      · norm_num
      · rfl
  · rw [←sum_filter]
    gcongr
    trans (∑ d ∈ Icc 1 (floor x), (d:ℝ)⁻¹)
    · apply sum_le_sum_of_subset_of_nonneg
      · intro d; rw[mem_filter, mem_Icc]
        intro hd
        constructor
        · rw [Nat.succ_le_iff]; exact pos_of_mem_divisors hd.1
        · rw [le_floor_iff hx_pos.le]
          exact hd.2
      · norm_num
    apply sum_inv_le_log_real
    linarith

theorem sum_pow_cardDistinctFactors_le_self_mul_log_pow {P h : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if ↑d ≤ x then (h : ℝ) ^ ω d else (0 : ℝ)) ≤
      x * (1 + Real.log x) ^ h := by
  trans (∑ d ∈ P.divisors, x * if ↑d ≤ x then (h : ℝ) ^ ω d / d else (0 : ℝ))
  · simp_rw [mul_ite, mul_zero, ←sum_filter]
    gcongr with i hi
    rw [div_eq_mul_inv, mul_comm _ (i:ℝ)⁻¹, ←mul_assoc]
    trans (1*(h:ℝ)^ω i)
    · rw [one_mul]
    gcongr
    rw [mem_filter] at hi
    rw [←div_eq_mul_inv]
    apply one_le_div (by norm_cast; apply Nat.pos_of_mem_divisors hi.1) |>.mpr hi.2
  rw [←mul_sum];
  gcongr
  apply sum_pow_cardDistinctFactors_div_self_le_log_pow x hx hP

end Aux

end
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module sieve
-/

noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

open Finset Real Nat Aux BoundingSieve

namespace SelbergSieve

variable (s : BoundingSieve)

def selbergTerms : ArithmeticFunction ℝ :=
  s.nu.pmul (.prodPrimeFactors fun p =>  1 / (1 - (BoundingSieve.nu (self := s)) p))

theorem selbergTerms_apply (d : ℕ) :
    (SelbergSieve.selbergTerms s) d = (BoundingSieve.nu (self := s)) d * ∏ p ∈ d.primeFactors, 1/(1 - (BoundingSieve.nu (self := s)) p) := by
  unfold selbergTerms
  by_cases h : d=0
  · rw [h]; simp
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.prodPrimeFactors_apply h]

section UpperBoundSieve

structure UpperBoundSieve where mk ::
  μPlus : ℕ → ℝ
  hμPlus : IsUpperMoebius μPlus

instance ubToμPlus : CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus

def IsLowerMoebius (μMinus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∑ d ∈ n.divisors, μMinus d ≤ (if n=1 then 1 else 0)

structure LowerBoundSieve where mk ::
  μMinus : ℕ → ℝ
  hμMinus : IsLowerMoebius μMinus

instance lbToμMinus : CoeFun LowerBoundSieve fun _ => ℕ → ℝ where coe lb := lb.μMinus

end UpperBoundSieve

section SieveLemmas

theorem nu_ne_zero_of_mem_divisors_prodPrimes {d : ℕ} (hd : d ∈ divisors (BoundingSieve.prodPrimes (self := s))) : (BoundingSieve.nu (self := s)) d ≠ 0 := by
  apply _root_.ne_of_gt
  rw [mem_divisors] at hd
  apply nu_pos_of_dvd_prodPrimes hd.left

def delta (n : ℕ) : ℝ := if n=1 then 1 else 0

theorem siftedSum_as_delta : siftedSum (s := s) = ∑ d ∈ s.support, (BoundingSieve.weights (self := s)) d * (delta) (Nat.gcd (BoundingSieve.prodPrimes (self := s)) d) :=
  by
  rw [siftedSum_eq_sum_support_mul_ite]
  simp only [delta]

theorem nu_lt_self_of_dvd_prodPrimes (d : ℕ) (hdP : d ∣ (BoundingSieve.prodPrimes (self := s))) (hd_ne_one : d ≠ 1) : (BoundingSieve.nu (self := s)) d < 1 :=
  nu_lt_one_of_dvd_prodPrimes hdP hd_ne_one

theorem selbergTerms_pos (l : ℕ) (hl : l ∣ (BoundingSieve.prodPrimes (self := s))) : 0 < (SelbergSieve.selbergTerms s) l := by
  rw [selbergTerms_apply]
  apply mul_pos
  · exact nu_pos_of_dvd_prodPrimes hl
  apply prod_pos
  intro p hp
  rw [one_div_pos]
  have hp_prime : p.Prime := prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ (BoundingSieve.prodPrimes (self := s)) := (Nat.dvd_of_mem_primeFactors hp).trans hl
  linarith only [s.nu_lt_one_of_prime p hp_prime hp_dvd]

theorem selbergTerms_mult : ArithmeticFunction.IsMultiplicative (SelbergSieve.selbergTerms s) := by
  unfold selbergTerms
  arith_mult

theorem one_div_selbergTerms_eq_conv_moebius_nu (l : ℕ) (hl : Squarefree l)
    (hnu_nonzero : (BoundingSieve.nu (self := s)) l ≠ 0) : 1 / (SelbergSieve.selbergTerms s) l = ∑ d ∈ l.divisors, (μ <| l / d) * ((BoundingSieve.nu (self := s)) d)⁻¹ :=
  by
  rw [selbergTerms_apply]
  simp only [one_div, prod_inv_distrib, mul_inv, inv_inv]
  rw [(s.nu_mult).prodPrimeFactors_one_sub_of_squarefree _ hl]
  rw [mul_sum]
  apply symm
  rw [← Nat.sum_divisorsAntidiagonal' fun d e : ℕ => ↑(μ d) * ((BoundingSieve.nu (self := s)) e)⁻¹]
  rw [Nat.sum_divisorsAntidiagonal fun d e : ℕ => ↑(μ d) * ((BoundingSieve.nu (self := s)) e)⁻¹]
  apply sum_congr rfl; intro d hd
  have hd_dvd : d ∣ l := dvd_of_mem_divisors hd
  rw [←div_mult_of_dvd_squarefree (BoundingSieve.nu (self := s)) s.nu_mult l d (dvd_of_mem_divisors hd) hl, inv_div]
  · ring
  revert hnu_nonzero; contrapose!
  exact multiplicative_zero_of_zero_dvd (BoundingSieve.nu (self := s)) s.nu_mult hl hd_dvd

theorem nu_eq_conv_one_div_selbergTerms (d : ℕ) (hdP : d ∣ (BoundingSieve.prodPrimes (self := s))) :
    ((BoundingSieve.nu (self := s)) d)⁻¹ = ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then 1 / (SelbergSieve.selbergTerms s) l else 0 := by
  apply symm
  rw [←sum_filter, Nat.divisors_filter_dvd_of_dvd prodPrimes_ne_zero hdP]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero <| ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
  revert hdP; revert d
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on _ (fun _ _ => Nat.dvd_trans)).mpr
  intro l _ hlP
  rw [sum_divisorsAntidiagonal' (f:=fun x y => (μ <| x) * ((BoundingSieve.nu (self := s)) y)⁻¹) (n:=l)]
  apply symm
  exact one_div_selbergTerms_eq_conv_moebius_nu _ l
    (Squarefree.squarefree_of_dvd hlP s.prodPrimes_squarefree)
    (_root_.ne_of_gt <| nu_pos_of_dvd_prodPrimes hlP)

theorem conv_selbergTerms_eq_selbergTerms_mul_nu {d : ℕ} (hd : d ∣ (BoundingSieve.prodPrimes (self := s))) :
    (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) = (SelbergSieve.selbergTerms s) d * ((BoundingSieve.nu (self := s)) d)⁻¹ := by
  calc
    (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) =
        ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (SelbergSieve.selbergTerms s) (d / l) else 0 := by
      rw [← sum_over_dvd_ite prodPrimes_ne_zero hd,
        ← Nat.sum_divisorsAntidiagonal fun x _ => (SelbergSieve.selbergTerms s) x,
        Nat.sum_divisorsAntidiagonal' fun x _ => (SelbergSieve.selbergTerms s) x, sum_over_dvd_ite prodPrimes_ne_zero hd]
    _ = (SelbergSieve.selbergTerms s) d * ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then 1 / (SelbergSieve.selbergTerms s) l else 0 := by
      rw [mul_sum]; apply sum_congr rfl; intro l hl
      rw [mul_ite_zero]; apply if_ctx_congr Iff.rfl _ (fun _ => rfl); intro h
      rw [← div_mult_of_dvd_squarefree (SelbergSieve.selbergTerms s) (selbergTerms_mult s) d l h]
      · ring
      · apply Squarefree.squarefree_of_dvd hd s.prodPrimes_squarefree
      · apply _root_.ne_of_gt; rw [mem_divisors] at hl; apply selbergTerms_pos; exact hl.left
    _ = (SelbergSieve.selbergTerms s) d * ((BoundingSieve.nu (self := s)) d)⁻¹ := by rw [← nu_eq_conv_one_div_selbergTerms s d hd]

theorem upper_bound_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ ∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), μPlus d * multSum (s := s) d :=
  siftedSum_le_sum_of_upperMoebius _ μPlus.hμPlus

theorem siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ (BoundingSieve.totalMass (self := s)) * mainSum (s := s) μPlus + errSum (s := s) μPlus := by
  apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus

end SieveLemmas

section LambdaSquared

def lambdaSquared (weights : ℕ → ℝ) : ℕ → ℝ := fun d =>
  ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
    if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0

private theorem lambdaSquared_eq_zero_of_support_wlog {w : ℕ → ℝ} {y : ℝ}
    (hw : ∀ (d : ℕ), ¬d ^ 2 ≤ y → w d = 0)
    {d : ℕ} (hd : ¬↑d ≤ y) (d1 : ℕ) (d2 : ℕ) (h : d = Nat.lcm d1 d2) (hle : d1 ≤ d2) :
    w d1 * w d2 = 0 := by
  rw [hw d2, mul_zero]
  by_contra hyp; apply hd
  apply le_trans _ hyp
  norm_cast
  calc _ ≤ (d1.lcm d2) := by rw [h]
      _ ≤ (d1*d2) := Nat.div_le_self _ _
      _ ≤ _       := ?_
  · rw [sq]; gcongr

theorem lambdaSquared_eq_zero_of_support (w : ℕ → ℝ) (y : ℝ)
    (hw : ∀ d : ℕ, ¬d ^ 2 ≤ y → w d = 0) (d : ℕ) (hd : ¬d ≤ y) :
    lambdaSquared w d = 0 := by
  dsimp only [lambdaSquared]
  by_cases hy : 0 ≤ y
  swap
  · push Not at hd hy
    have : ∀ d' : ℕ, w d' = 0 := by
      intro d'; apply hw
      have : (0:ℝ) ≤ (d') ^ 2 := by norm_num
      linarith
    apply sum_eq_zero; intro d1 _
    apply sum_eq_zero; intro d2 _
    rw [this d1, this d2]
    simp only [mul_zero, ite_self]
  apply sum_eq_zero; intro d1 _
  apply sum_eq_zero; intro d2 _
  split_ifs with h
  swap
  · rfl
  rcases Nat.le_or_le d1 d2 with hle | hle
  · apply lambdaSquared_eq_zero_of_support_wlog hw hd d1 d2 h hle
  · rw [mul_comm]
    apply lambdaSquared_eq_zero_of_support_wlog hw hd d2 d1
      (Nat.lcm_comm d1 d2 ▸ h) hle

theorem upperMoebius_of_lambda_sq (weights : ℕ → ℝ) (hw : weights 1 = 1) :
    IsUpperMoebius <| lambdaSquared weights := by
  dsimp [IsUpperMoebius, lambdaSquared]
  intro n
  have h_sq :
    (∑ d ∈ n.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
      if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0) =
      (∑ d ∈ n.divisors, weights d) ^ 2 := by
    rw [sq, mul_sum, conv_lambda_sq_larger_sum _ n, sum_comm]
    apply sum_congr rfl; intro d1 hd1
    rw [sum_mul, sum_comm]
    apply sum_congr rfl; intro d2 hd2
    rw [sum_ite_eq_of_mem']
    · ring
    rw [mem_divisors, Nat.lcm_dvd_iff]
    exact ⟨⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩, (mem_divisors.mp hd1).2⟩
  rw [h_sq]
  split_ifs with hn
  · rw [hn]; simp [hw]
  · apply sq_nonneg

theorem lambdaSquared_mainSum_eq_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)),
        (BoundingSieve.nu (self := s)) d1 * w d1 * (BoundingSieve.nu (self := s)) d2 * w d2 * ((BoundingSieve.nu (self := s)) (d1.gcd d2))⁻¹ := by
  dsimp only [mainSum, lambdaSquared]
  trans (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d1 ∈ divisors d, ∑ d2 ∈ divisors d,
          if d = d1.lcm d2 then w d1 * w d2 * (BoundingSieve.nu (self := s)) d else 0)
  · rw [sum_congr rfl]; intro d _
    rw [sum_mul, sum_congr rfl]; intro d1 _
    rw [sum_mul, sum_congr rfl]; intro d2 _
    rw [ite_zero_mul]

  trans (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)),
          if d = d1.lcm d2 then w d1 * w d2 * (BoundingSieve.nu (self := s)) d else 0)
  · apply conv_lambda_sq_larger_sum
  rw [sum_comm, sum_congr rfl]; intro d1 hd1
  rw [sum_comm, sum_congr rfl]; intro d2 hd2
  have h : d1.lcm d2 ∣ (BoundingSieve.prodPrimes (self := s)) :=
    Nat.lcm_dvd_iff.mpr ⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩
  rw [sum_ite_eq_of_mem' (divisors (BoundingSieve.prodPrimes (self := s))) (d1.lcm d2) _ (mem_divisors.mpr ⟨h, prodPrimes_ne_zero⟩)]
  rw [s.nu_mult.map_lcm]
  · ring
  refine _root_.ne_of_gt (nu_pos_of_dvd_prodPrimes ?_)
  trans d1
  · exact Nat.gcd_dvd_left d1 d2
  · exact dvd_of_mem_divisors hd1

theorem lambdaSquared_mainSum_eq_diag_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)),
        1 / (SelbergSieve.selbergTerms s) l * (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (BoundingSieve.nu (self := s)) d * w d else 0) ^ 2 :=
  by
  rw [lambdaSquared_mainSum_eq_quad_form s w]
  trans (∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)), (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)),
          if l ∣ d1.gcd d2 then 1 / (SelbergSieve.selbergTerms s) l * ((BoundingSieve.nu (self := s)) d1 * w d1) * ((BoundingSieve.nu (self := s)) d2 * w d2) else 0))
  · apply sum_congr rfl; intro d1 hd1; apply sum_congr rfl; intro d2 _
    have hgcd_dvd: d1.gcd d2 ∣ (BoundingSieve.prodPrimes (self := s)) := Trans.trans (Nat.gcd_dvd_left d1 d2) (dvd_of_mem_divisors hd1)
    rw [nu_eq_conv_one_div_selbergTerms s _ hgcd_dvd, mul_sum]
    apply sum_congr rfl; intro l _
    rw [mul_ite_zero]; apply if_congr Iff.rfl _ rfl
    ring
  trans (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)),
        if l ∣ Nat.gcd d1 d2 then 1 / selbergTerms s l * ((BoundingSieve.nu (self := s)) d1 * w d1) * ((BoundingSieve.nu (self := s)) d2 * w d2) else 0)
  · apply symm; rw [sum_comm, sum_congr rfl]; intro d1 _
    rw [sum_comm]
  apply sum_congr rfl; intro l _
  rw [sq, sum_mul, mul_sum, sum_congr rfl]; intro d1 _
  rw [mul_sum, mul_sum, sum_congr rfl]; intro d2 _
  rw [ite_zero_mul_ite_zero, mul_ite_zero]
  apply if_congr (Nat.dvd_gcd_iff) _ rfl;
  ring

end LambdaSquared

end SelbergSieve

end
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module selberg
-/

/-
# The Selberg Sieve

This file proves `selberg_bound_simple`, the main theorem of the Selberg.
-/

noncomputable section

open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve

namespace SelbergSieve

variable (s : SelbergSieve)

@[simp]
def selbergBoundingSum : ℝ :=
  ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l else 0

theorem selbergBoundingSum_pos :
    0 < (SelbergSieve.selbergBoundingSum s) := by
  dsimp only [selbergBoundingSum]
  rw [← sum_filter]
  apply sum_pos;
  · intro l hl
    rw [mem_filter, mem_divisors] at hl
    · apply selbergTerms_pos _ _ (hl.1.1)
  · simp_rw [Finset.Nonempty, mem_filter]; use 1
    constructor
    · apply one_mem_divisors.mpr prodPrimes_ne_zero
    rw [cast_one, one_pow]
    exact s.one_le_level

theorem selbergBoundingSum_ne_zero : (SelbergSieve.selbergBoundingSum s) ≠ 0 := by
  apply _root_.ne_of_gt
  exact s.selbergBoundingSum_pos

theorem selbergBoundingSum_nonneg : 0 ≤ (SelbergSieve.selbergBoundingSum s) := _root_.le_of_lt s.selbergBoundingSum_pos

def selbergWeights : ℕ → ℝ := fun d =>
  if d ∣ (BoundingSieve.prodPrimes (self := s.toBoundingSieve)) then
    ((BoundingSieve.nu (self := s.toBoundingSieve)) d)⁻¹ * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * μ d * (SelbergSieve.selbergBoundingSum s)⁻¹ *
      ∑ m ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), if (d * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ m.Coprime d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0
  else 0

theorem selbergWeights_eq_zero_of_not_dvd {d : ℕ} (hd : ¬ d ∣ (BoundingSieve.prodPrimes (self := s.toBoundingSieve))) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  rw [selbergWeights, if_neg hd]

theorem selbergWeights_eq_zero (d : ℕ) (hd : ¬d ^ 2 ≤ (SelbergSieve.level (self := s))) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  dsimp only [selbergWeights]
  split_ifs with h
  · rw [mul_eq_zero_of_right _]
    apply Finset.sum_eq_zero
    refine fun m hm => if_neg ?_
    intro hyp
    have : (d^2:ℝ) ≤ (d*m)^2 := by
      norm_cast;
      refine Nat.pow_le_pow_left ?h 2
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hm)
    linarith [hyp.1]
  · rfl

theorem selbergWeights_mul_mu_nonneg (d : ℕ) (hdP : d ∣ (BoundingSieve.prodPrimes (self := s.toBoundingSieve))) :
    0 ≤ (SelbergSieve.selbergWeights s) d * μ d := by
  dsimp only [selbergWeights]
  rw [if_pos hdP, mul_assoc]
  trans ((μ d :ℝ)^2 * ((BoundingSieve.nu (self := s.toBoundingSieve)) d)⁻¹ * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * (SelbergSieve.selbergBoundingSum s)⁻¹ * ∑ m ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)),
          if (d * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ Coprime m d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0)
  swap
  · apply le_of_eq; ring
  refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · apply sq_nonneg
  · rw [inv_nonneg]
    exact le_of_lt <| nu_pos_of_dvd_prodPrimes hdP
  · exact le_of_lt <| selbergTerms_pos _ d hdP
  · exact s.selbergBoundingSum_nonneg
  apply sum_nonneg; intro m hm
  split_ifs with h
  · exact le_of_lt <| selbergTerms_pos _ m (dvd_of_mem_divisors hm)
  · rfl

lemma sum_mul_subst (k n : ℕ) {f : ℕ → ℝ} (h : ∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
      ∑ l ∈ n.divisors, f l
    = ∑ m ∈ n.divisors, if k*m ∣ n then f (k*m) else 0 := by
  by_cases hn: n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [sum_eq_zero, sum_eq_zero]
    · rintro m _
      rw [if_neg]
      rintro h
      apply hkn
      exact (Nat.dvd_mul_right k m).trans h
    · intro l hl; apply h l (dvd_of_mem_divisors hl)
      apply fun hkl => hkn <| hkl.trans (dvd_of_mem_divisors hl)
  trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l=k*m then f l else 0)
  · rw [sum_congr rfl]; intro l hl
    by_cases hkl : k ∣ l
    swap
    · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero];
      intro m _; rw [ite_id]
    rw [sum_eq_single (l/k)]
    · rw[if_pos]; rw [Nat.mul_div_cancel' hkl]
    · intro m _ hmlk
      apply if_neg; revert hmlk; contrapose!; intro hlkm
      rw [hlkm, mul_comm, Nat.mul_div_cancel];
      apply Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn)
    · contrapose!; intro _
      rw [mem_divisors]
      exact ⟨Trans.trans (Nat.div_dvd_of_dvd hkl) (dvd_of_mem_divisors hl), hn⟩
  · rw [sum_comm, sum_congr rfl]; intro m _
    split_ifs with hdvd
    · rw [sum_ite_eq_of_mem']
      simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
    · apply sum_eq_zero; intro l hl
      apply if_neg;
      rintro rfl
      simp only [mem_divisors, ne_eq] at hl
      exact hdvd hl.1

theorem selbergWeights_eq_dvds_sum (d : ℕ) :
    (BoundingSieve.nu (self := s.toBoundingSieve)) d * (SelbergSieve.selbergWeights s) d =
      (SelbergSieve.selbergBoundingSum s)⁻¹ * μ d *
        ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), if d ∣ l ∧ l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l else 0 := by
  by_cases h_dvd : d ∣ (BoundingSieve.prodPrimes (self := s.toBoundingSieve))
  swap
  · dsimp only [selbergWeights]; rw [if_neg h_dvd]
    rw [sum_eq_zero]
    · ring
    intro l hl; rw [mem_divisors] at hl
    rw [if_neg]; push Not; intro h
    exfalso; exact h_dvd (dvd_trans h hl.left)
  dsimp only [selbergWeights]
  rw [if_pos h_dvd]
  repeat rw [mul_sum]
  -- change of variables l=m*d
  apply symm
  rw [sum_mul_subst d (BoundingSieve.prodPrimes (self := s.toBoundingSieve))]
  · apply sum_congr rfl
    intro m hm
    rw [mul_ite_zero, ←ite_and, mul_ite_zero, mul_ite_zero]
    apply if_ctx_congr _ _ fun _ => rfl
    · rw [coprime_comm]
      constructor
      · intro h
        push_cast at h
        exact ⟨h.2.2, coprime_of_squarefree_mul
          <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree⟩
      · intro h
        push_cast
        exact ⟨ Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
          Nat.dvd_mul_right d m, h.1⟩
    · intro h
      trans (((BoundingSieve.nu (self := s.toBoundingSieve)) d)⁻¹ * ((BoundingSieve.nu (self := s.toBoundingSieve)) d) * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * μ d / (SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergTerms (s.toBoundingSieve)) m)
      · rw [inv_mul_cancel₀ (nu_ne_zero h_dvd),
          (selbergTerms_mult _).map_mul_of_coprime <| coprime_comm.mp h.2]
        ring
      ring
  · intro l _ hdl
    rw [if_neg, mul_zero]
    push Not; intro h; contradiction

theorem selbergWeights_diagonalisation (l : ℕ) (hl : l ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve))) :
    (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), if l ∣ d then (BoundingSieve.nu (self := s.toBoundingSieve)) d * (SelbergSieve.selbergWeights s) d else 0) =
      if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
  calc
    (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), if l ∣ d then (BoundingSieve.nu (self := s.toBoundingSieve)) d * (SelbergSieve.selbergWeights s) d else 0) =
        ∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), ∑ k ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)),
          if l ∣ d ∧ d ∣ k ∧ k ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ) else 0 := by
      apply sum_congr rfl; intro d _
      rw [selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
      apply sum_congr rfl; intro k _
      rw [mul_ite_zero, ite_zero_mul_ite_zero]
      apply if_ctx_congr Iff.rfl _ (fun _ => rfl);
      intro _; ring
    _ = ∑ k ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), if k ^ 2 ≤ (SelbergSieve.level (self := s)) then
            (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), if l ∣ d ∧ d ∣ k then (μ d:ℝ) else 0) * (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * (SelbergSieve.selbergBoundingSum s)⁻¹
          else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro k _
      apply symm
      rw [← boole_mul, sum_mul, sum_mul, mul_sum, sum_congr rfl]
      intro d _
      rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ←ite_and]
      apply if_ctx_congr _ _ (fun _ => rfl)
      · tauto
      intro _; ring
    _ = if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
      rw [← sum_ite_eq_of_mem' (divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve))) l (fun _ => if l^2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0) hl]
      apply sum_congr rfl; intro k hk
      rw [Aux.moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
        ←ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · rw [and_comm, eq_comm]; apply and_congr_right
        intro heq; rw [heq]
      · intro h; rw [h.1]; ring

def selbergMuPlus : ℕ → ℝ :=
  lambdaSquared (SelbergSieve.selbergWeights s)

theorem weight_one_of_selberg : (SelbergSieve.selbergWeights s) 1 = 1 := by
  dsimp only [selbergWeights]
  rw [if_pos (one_dvd (BoundingSieve.prodPrimes (self := s.toBoundingSieve))), s.nu_mult.left, (selbergTerms_mult _).map_one]
  simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
    cardFactors_one, _root_.pow_zero, Int.cast_one, selbergBoundingSum, one_mul,
    coprime_one_right_eq_true, and_true, cast_one]
  rw [inv_mul_cancel₀]
  convert! s.selbergBoundingSum_ne_zero

theorem selbergμPlus_eq_zero (d : ℕ) (hd : ¬d ≤ (SelbergSieve.level (self := s))) : (SelbergSieve.selbergMuPlus s) d = 0 := by
  apply lambdaSquared_eq_zero_of_support _ (SelbergSieve.level (self := s)) _ d hd
  apply s.selbergWeights_eq_zero

def selbergUbSieve : UpperBoundSieve :=
  ⟨(SelbergSieve.selbergMuPlus s), upperMoebius_of_lambda_sq (SelbergSieve.selbergWeights s) (s.weight_one_of_selberg)⟩

theorem mainSum_eq_diag_quad_form :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) =
      ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)),
        1 / (SelbergSieve.selbergTerms (s.toBoundingSieve)) l *
          (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), if l ∣ d then (BoundingSieve.nu (self := s.toBoundingSieve)) d * (SelbergSieve.selbergWeights s) d else 0) ^ 2 :=
  by apply lambdaSquared_mainSum_eq_diag_quad_form

theorem selberg_bound_simple_mainSum :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) = (SelbergSieve.selbergBoundingSum s)⁻¹ := by
  rw [mainSum_eq_diag_quad_form]
  trans (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), (if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2 else 0))
  · apply sum_congr rfl; intro l hl
    rw [s.selbergWeights_diagonalisation l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
    apply if_congr Iff.rfl _ rfl
    trans (1/(SelbergSieve.selbergTerms (s.toBoundingSieve)) l * (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * (μ l:ℝ)^2  * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2)
    · ring
    norm_cast; rw [moebius_sq_eq_one_of_squarefree <| squarefree_of_mem_divisors_prodPrimes hl]
    rw [one_div_mul_cancel <| _root_.ne_of_gt <| selbergTerms_pos _ l <| dvd_of_mem_divisors hl]
    ring
  conv => {lhs; congr; {skip}; {ext i; rw [← ite_zero_mul]}}
  dsimp only [selbergBoundingSum]
  rw [←sum_mul, sq, ←mul_assoc, mul_inv_cancel₀]
  · ring
  · apply _root_.ne_of_gt; apply selbergBoundingSum_pos

lemma eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : Coprime m d) (hk : k ≠ 0) :
    k = d.gcd (k*m) := by
  obtain ⟨r, hr⟩ := hkd
  have hrdvd : r ∣ d := by use k; rw [mul_comm]; exact hr
  apply symm; rw [hr, Nat.gcd_mul_left, mul_eq_left₀ hk, Nat.gcd_comm]
  apply Coprime.coprime_dvd_right hrdvd hmd

private lemma _helper {k m d : ℕ} (hkd : k ∣ d) (hk : k ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve))) (hm : m ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve))) :
    k * m ∣ (BoundingSieve.prodPrimes (self := s.toBoundingSieve)) ∧ k = Nat.gcd d (k * m) ∧ (k * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ↔
    (k * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ Coprime m d := by
  constructor
  · intro h
    constructor
    · exact h.2.2
    · obtain ⟨r, hr⟩ := hkd
      rw [hr, Nat.gcd_mul_left, eq_comm, mul_eq_left₀ (by rintro rfl; simp at hk ⊢)] at h
      rw [hr, coprime_comm]; apply Coprime.mul_left
      · apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
      · exact h.2.1
  · intro h
    constructor
    · apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · rw [coprime_comm]; exact Coprime.coprime_dvd_right hkd h.2
      · exact dvd_of_mem_divisors hk
      · exact dvd_of_mem_divisors hm
    constructor
    · exact eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by rintro rfl; simp at hk ⊢)
    · exact h.1

theorem selbergBoundingSum_ge {d : ℕ} (hdP : d ∣ (BoundingSieve.prodPrimes (self := s.toBoundingSieve))) :
    (SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
  calc
  _ = (∑ k ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), if k = d.gcd l ∧ l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l else 0) := by
    dsimp only [selbergBoundingSum]
    rw [sum_comm, sum_congr rfl]; intro l _
    simp_rw [ite_and]
    rw [sum_ite_eq_of_mem']
    · rw [mem_divisors]
      exact ⟨(Nat.gcd_dvd_left d l).trans (hdP), prodPrimes_ne_zero⟩
  _ = (∑ k ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)),
          if k ∣ d then
            (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * ∑ m ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), if (k * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ m.Coprime d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0
          else 0) := by
    apply sum_congr rfl; intro k hk
    rw [mul_sum]
    split_ifs with hkd
    swap
    · rw [sum_eq_zero]; intro l _
      rw [if_neg]
      push Not; intro h; exfalso
      rw [h] at hkd
      exact hkd <| Nat.gcd_dvd_left d l
    rw [sum_mul_subst k (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), sum_congr rfl]
    · intro m hm
      rw [mul_ite_zero, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · exact_mod_cast s._helper hkd hk hm
      · intro h
        apply (selbergTerms_mult _).map_mul_of_coprime
        rw [Nat.gcd_comm]; apply h.2.coprime_dvd_right hkd
    · intro l _ hkl; apply if_neg
      push Not; intro h; exfalso
      rw [h] at hkl; exact hkl (Nat.gcd_dvd_right d l)
  _ ≥ (∑ k ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), if k ∣ d
          then (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * ∑ m ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), if (d * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ m.Coprime d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0
          else 0 ) := by
    apply sum_le_sum; intro k _
    split_ifs with hkd
    swap
    · rfl
    apply mul_le_mul le_rfl _ _ (le_of_lt <| selbergTerms_pos _ k <| hkd.trans hdP)
    · apply sum_le_sum; intro m hm
      split_ifs with h h' h'
      · rfl
      · exfalso; apply h'
        refine ⟨?_, h.2⟩
        · trans ((d*m)^2:ℝ)
          · norm_cast; gcongr
            refine Nat.le_of_dvd ?_ hkd
            apply Nat.pos_of_ne_zero; apply ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
          exact h.1
      · refine le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
      · rfl
    apply sum_nonneg; intro m hm
    split_ifs
    · apply le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
    · rfl
  _ = _ := by
    conv => enter [1, 2, k]; rw [← ite_zero_mul]
    rw [←sum_mul, conv_selbergTerms_eq_selbergTerms_mul_nu _ hdP]
    trans ((SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ)^2 * ((BoundingSieve.nu (self := s.toBoundingSieve)) d)⁻¹ * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * (∑ m ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), if (d*m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧
      Coprime m d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0))
    · rw [mul_inv_cancel₀, ←Int.cast_pow, moebius_sq_eq_one_of_squarefree]
      · ring
      · exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
      · exact _root_.ne_of_gt <| s.selbergBoundingSum_pos
    dsimp only [selbergWeights]; rw [if_pos hdP]
    ring

theorem selberg_bound_weights (d : ℕ) : |(SelbergSieve.selbergWeights s) d| ≤ 1 := by
  by_cases hdP : d ∣ (BoundingSieve.prodPrimes (self := s.toBoundingSieve))
  swap
  · rw [s.selbergWeights_eq_zero_of_not_dvd hdP]; simp only [zero_le_one, abs_zero]
  have : 1*(SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
    rw[one_mul]
    exact s.selbergBoundingSum_ge hdP
  replace this : (SelbergSieve.selbergWeights s) d * μ d ≤ 1 := by
    apply le_of_mul_le_mul_of_pos_right this (s.selbergBoundingSum_pos)
  convert this using 1
  rw [← abs_of_nonneg <| s.selbergWeights_mul_mu_nonneg d hdP,
    abs_mul, ←Int.cast_abs, abs_moebius_eq_one_of_squarefree <|
    (s.prodPrimes_squarefree.squarefree_of_dvd hdP), Int.cast_one, mul_one]

theorem selberg_bound_muPlus (n : ℕ) (hn : n ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve))) :
    |(SelbergSieve.selbergMuPlus s) n| ≤ (3:ℝ) ^ ω n := by
  let f : ℕ → ℕ → ℝ := fun x z : ℕ => if n = x.lcm z then 1 else 0
  dsimp only [selbergMuPlus, lambdaSquared]
  calc
    |∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| ≤
        ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, |if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, f d1 d2 := ?_
    _ = (n.divisors ×ˢ n.divisors).sum fun p => f p.fst p.snd := ?_
    _ = Finset.card ((n.divisors ×ˢ n.divisors).filter fun p : ℕ × ℕ => n = p.fst.lcm p.snd) := ?_
    _ = (3:ℕ) ^ ω n := ?_
    _ = (3:ℝ) ^ ω n := ?_
  · apply abs_sum_le_sum_abs
  · gcongr; apply abs_sum_le_sum_abs
  · gcongr with d1 _ d2
    rw [apply_ite abs, abs_zero, abs_mul]
    simp only [f]
    by_cases h : n = d1.lcm d2
    · rw [if_pos h, if_pos h]
      apply (mul_le_of_le_one_left (abs_nonneg <| (SelbergSieve.selbergWeights s) d2) (s.selberg_bound_weights d1)).trans
        (s.selberg_bound_weights d2)
    rw [if_neg h, if_neg h]
  · rw [← Finset.sum_product']
  · rw [← sum_filter, Finset.sum_const, smul_one_eq_cast]
  · norm_cast
    simp [← card_pair_lcm_eq (squarefree_of_mem_divisors_prodPrimes hn), eq_comm]
  norm_num

theorem selberg_bound_simple_errSum :
    errSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) ≤
      ∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), if (d : ℝ) ≤ (SelbergSieve.level (self := s)) then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := s.toBoundingSieve)) d| else 0 := by
  dsimp only [errSum]
  gcongr with d hd
  split_ifs with h
  · apply mul_le_mul _ le_rfl (abs_nonneg <| (BoundingSieve.rem (s := s.toBoundingSieve)) d) (pow_nonneg _ <| ω d)
    · apply s.selberg_bound_muPlus d hd
    · norm_num
  · rw [s.selbergμPlus_eq_zero d h, abs_zero, zero_mul]

theorem selberg_bound_simple :
    siftedSum (s := s.toBoundingSieve) ≤
      (BoundingSieve.totalMass (self := s.toBoundingSieve)) / (SelbergSieve.selbergBoundingSum s) +
        ∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s.toBoundingSieve)), if (d : ℝ) ≤ (SelbergSieve.level (self := s)) then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := s.toBoundingSieve)) d| else 0 := by
  let μPlus := s.selbergUbSieve
  calc
    siftedSum ≤ (BoundingSieve.totalMass (self := s.toBoundingSieve)) * mainSum μPlus + errSum μPlus :=
      siftedSum_le_mainSum_errSum_of_UpperBoundSieve _ μPlus
    _ ≤ _ := ?_
  gcongr
  · erw [s.selberg_bound_simple_mainSum, div_eq_mul_inv]
  · apply s.selberg_bound_simple_errSum

end SelbergSieve

end
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk
-/

/-
# Bounds for the Selberg sieve
This file proves a number of results to help bound `Sieve.selbergSum`

## Main Results
* `selbergBoundingSum_ge_sum_div`: If `ν` is completely multiplicative then `S ≥ ∑_{n ≤ √y}, ν n`
* `boundingSum_ge_log`: If `ν n = 1 / n` then `S ≥ log y / 2`
* `rem_sum_le_of_const`: If `R_d ≤ C` then the error term is at most `C * y * (1 + log y)^3`
-/

open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
  ArithmeticFunction.omega
open BoundingSieve SelbergSieve

noncomputable section
namespace Sieve

lemma prodDistinctPrimes_squarefree (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  refine Iff.mpr Nat.squarefree_iff_prime_squarefree ?_
  intro p hp; by_contra h_dvd
  by_cases hps : p ∈ s
  · rw [←Finset.mul_prod_erase (a:=p) (h := hps), mul_dvd_mul_iff_left (Nat.Prime.ne_zero hp)]
      at h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd h_dvd
    rw [Finset.mem_erase] at hq
    exact hq.1.1 <| symm <| (Nat.prime_dvd_prime_iff_eq hp (h q hq.1.2)).mp hq.2
  · have : p ∣ ∏ p ∈ s, p := Trans.trans (dvd_mul_right p p) h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd this
    have heq : p = q := by
      rw [←Nat.prime_dvd_prime_iff_eq hp (h q hq.1)]
      exact hq.2
    rw [heq] at hps; exact hps hq.1

lemma primorial_squarefree (n : ℕ) : Squarefree (primorial n) := by
  apply prodDistinctPrimes_squarefree
  simp_rw [Finset.mem_filter];
  exact fun _ h => h.2

theorem zeta_pos_of_prime : ∀ (p : ℕ), Nat.Prime p → (0:ℝ) < (↑ζ:ArithmeticFunction ℝ) p := by
  intro p hp
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg (Nat.Prime.ne_zero hp)]
  norm_num

theorem zeta_lt_self_of_prime : ∀ (p : ℕ), Nat.Prime p → (↑ζ:ArithmeticFunction ℝ) p < (p:ℝ) := by
  intro p hp
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg (Nat.Prime.ne_zero hp)]
  norm_num;
  exact Nat.succ_le_iff.mp (Nat.Prime.two_le hp)

theorem prime_dvd_primorial_iff (n p : ℕ) (hp : p.Prime) :
    p ∣ primorial n ↔ p ≤ n := by
  unfold primorial
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ i, i ∈ Finset.filter Nat.Prime (Finset.range (n + 1)) ∧ p ∣ i :=
      hp.prime.exists_mem_finset_dvd h
    rw [Finset.mem_filter, Finset.mem_range] at hq
    rw [prime_dvd_prime_iff_eq (Nat.Prime.prime hp) (Nat.Prime.prime hq.1.2)] at hq
    rw [hq.2]
    exact Nat.lt_succ_iff.mp hq.1.1
  · intro h
    apply Finset.dvd_prod_of_mem
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_iff.mpr h, hp⟩

theorem siftedSum_eq (s : SelbergSieve) (hw : ∀ i ∈ s.support, s.weights i = 1) (z : ℝ)
    (hz : 1 ≤ z) (hP : s.prodPrimes = primorial (Nat.floor z)) :
    siftedSum (s := s.toBoundingSieve) =
    (s.support.filter (fun d => ∀ p:ℕ, p.Prime → p ≤ z → ¬p ∣ d)).card := by
  dsimp only [siftedSum]
  rw [Finset.card_eq_sum_ones, ←Finset.sum_filter, Nat.cast_sum]
  apply Finset.sum_congr
  · rw [hP]
    ext d; constructor
    · intro hd
      rw [Finset.mem_filter] at *
      constructor
      · exact hd.1
      · intro p hpp hpy
        rw [←Nat.Prime.coprime_iff_not_dvd hpp]
        apply Nat.Coprime.coprime_dvd_left _ hd.2
        rw [prime_dvd_primorial_iff _ _ hpp]
        apply Nat.le_floor hpy
    · intro h
      rw [Finset.mem_filter] at *
      constructor
      · exact h.1
      refine Nat.coprime_of_dvd ?_
      intro p hp
      erw [prime_dvd_primorial_iff _ _ hp]
      intro hpy
      apply h.2 p hp
      trans ↑(Nat.floor z)
      · norm_cast
      · apply Nat.floor_le
        linarith only [hz]
  simp_rw [Nat.cast_one]
  intro x hx
  simp only [Finset.mem_filter] at hx
  apply hw x hx.1

def CompletelyMultiplicative (f : ArithmeticFunction ℝ) : Prop :=
  f 1 = 1 ∧ ∀ a b, f (a*b) = f a * f b

namespace CompletelyMultiplicative
open ArithmeticFunction
theorem zeta : CompletelyMultiplicative ζ := by
  unfold CompletelyMultiplicative
  simp_rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, one_ne_zero, ite_false,
    mul_eq_zero, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, mul_ite, mul_zero, mul_one,
    true_and, ← ite_or, or_comm, implies_true]

theorem id : CompletelyMultiplicative ArithmeticFunction.id := by
    constructor <;> simp

theorem pmul (f g : ArithmeticFunction ℝ) (hf : CompletelyMultiplicative f)
    (hg : CompletelyMultiplicative g) :
    CompletelyMultiplicative (ArithmeticFunction.pmul f g) := by
  constructor
  · rw [pmul_apply, hf.1, hg.1, mul_one]
  intro a b
  simp_rw [pmul_apply, hf.2, hg.2]; ring

theorem pdiv {f g : ArithmeticFunction ℝ} (hf : CompletelyMultiplicative f)
    (hg : CompletelyMultiplicative g) :
    CompletelyMultiplicative (ArithmeticFunction.pdiv f g) := by
  constructor
  · rw [pdiv_apply, hf.1, hg.1, div_one]
  intro a b
  simp_rw [pdiv_apply, hf.2, hg.2]; ring

theorem isMultiplicative {f : ArithmeticFunction ℝ} (hf : CompletelyMultiplicative f) :
    ArithmeticFunction.IsMultiplicative f :=
  ⟨hf.1, fun _ => hf.2 _ _⟩

theorem apply_pow (f : ArithmeticFunction ℝ) (hf : CompletelyMultiplicative f) (a n : ℕ) :
    f (a^n) = f a ^ n := by
  induction n with
  | zero => simp_rw [pow_zero, hf.1]
  | succ n' ih => simp_rw [pow_succ, hf.2, ih]

end CompletelyMultiplicative

theorem prod_factors_one_div_compMult_ge (M : ℕ) (f : ArithmeticFunction ℝ)
    (hf : CompletelyMultiplicative f) (hf_nonneg : ∀ n, 0 ≤ f n) (d : ℕ) (hd : Squarefree d)
    (hf_size : ∀ n, n.Prime → n ∣ d → f n < 1) :
    f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
    ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n) := by
  calc f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
    = ∏ p ∈ d.primeFactors, f p / (1 - f p)                 := by
        conv => { lhs; congr; rw [←Nat.prod_primeFactors_of_squarefree hd] }
        rw [hf.isMultiplicative.map_prod_of_subset_primeFactors _ _ subset_rfl,
          ←Finset.prod_mul_distrib]
        simp_rw[one_div, div_eq_mul_inv]
  _ ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, (f p)^n  := by
    gcongr with p hp
    · exact fun p _ => Finset.sum_nonneg fun n _ => pow_nonneg (hf_nonneg p) n
    rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
    rw [← Finset.Ico_add_one_right_eq_Icc, geom_sum_Ico,
      ← mul_div_mul_left (c := (-1 : ℝ)) (f p ^ (M + 1) - f p ^ 1)]
    · gcongr
      · apply hf_nonneg
      · linarith [hf_size p hp.1 hp.2]
      · rw [pow_one]
        have : 0 ≤ f p ^ (M + 1) := by
          apply pow_nonneg
          apply hf_nonneg
        linarith only [this]
      · linarith only
    · norm_num
    · apply ne_of_lt <| hf_size p hp.1 hp.2
    · apply Nat.succ_le_iff.mpr (Nat.succ_pos _)

  _ = ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)  := by
     simp_rw [hf.apply_pow]

theorem prod_factors_sum_pow_compMult (M : ℕ) (hM : M ≠ 0) (f : ArithmeticFunction ℝ)
    (hf : CompletelyMultiplicative f) (d : ℕ) (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)
    = ∑ m ∈ (d^M).divisors.filter (d ∣ ·), f m := by
  rw [Finset.prod_sum]
  let i : (a:_) → (ha : a ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M) → ℕ :=
    fun a _ => ∏ p ∈ d.primeFactors.attach, p.1 ^ (a p p.2)
  have hfact_i : ∀ a ha,
      ∀ p , Nat.factorization (i a ha) p = if hp : p ∈ d.primeFactors then a p hp else 0 := by
    intro a ha p
    by_cases hp : p ∈ d.primeFactors
    · rw [dif_pos hp, Nat.factorization_prod, Finset.sum_apply',
        Finset.sum_eq_single ⟨p, hp⟩, Nat.factorization_pow, Finsupp.smul_apply,
        Nat.Prime.factorization_self (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp)]
      · ring
      · intro q _ hq
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_zero]; right
        apply Nat.factorization_eq_zero_of_not_dvd
        rw [Nat.Prime.dvd_iff_eq, ← exists_eq_subtype_mk_iff]
        · push Not
          exact fun _ => hq
        · exact Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp q.2
        · exact (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp).ne_one
      · intro h
        exfalso
        exact h (Finset.mem_attach _ _)
      · exact fun q _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
          (List.mem_toFinset.mp q.2)))
    · rw [dif_neg hp]
      by_cases hpp : p.Prime
      swap
      · apply Nat.factorization_eq_zero_of_not_prime _ hpp
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hp_dvd
      obtain ⟨⟨q, hq⟩, _, hp_dvd_pow⟩ := Prime.exists_mem_finset_dvd hpp.prime hp_dvd
      apply hp
      rw [Nat.mem_primeFactors]
      constructor
      · exact hpp
      refine ⟨?_, hd.ne_zero⟩
      trans q
      · apply Nat.Prime.dvd_of_dvd_pow hpp hp_dvd_pow
      · apply Nat.dvd_of_mem_primeFactorsList <| List.mem_toFinset.mp hq

  have hi_ne_zero : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      i a ha ≠ 0 := by
    intro a ha
    erw [Finset.prod_ne_zero_iff]
    exact fun p _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
      (List.mem_toFinset.mp p.property)))
  have hi : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      i a ha ∈ (d^M).divisors.filter (d ∣ ·) := by
    intro a ha
    rw [Finset.mem_filter, Nat.mem_divisors, ←Nat.factorization_le_iff_dvd hd.ne_zero
      (hi_ne_zero a ha),← Nat.factorization_le_iff_dvd (hi_ne_zero a ha) (pow_ne_zero _ hd.ne_zero)]
    constructor; constructor
    · rw [Finsupp.le_iff]; intro p _
      rw [hfact_i a ha]
      by_cases hp : p ∈ d.primeFactors
      · rw [dif_pos hp]
        rw [Nat.factorization_pow, Finsupp.smul_apply]
        simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
        trans (M • 1)
        · norm_num
          exact (ha p hp).2
        · gcongr
          rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
          rw [←Nat.Prime.dvd_iff_one_le_factorization hp.1 hd.ne_zero]
          exact hp.2
      · rw [dif_neg hp]; norm_num
    · apply pow_ne_zero _ hd.ne_zero
    · rw [Finsupp.le_iff]; intro p hp
      rw [Nat.support_factorization] at hp
      rw [hfact_i a ha]
      rw [dif_pos hp]
      trans 1
      · exact hd.natFactorization_le_one p
      simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
      exact (ha p hp).1

  have h : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      ∏ p ∈ d.primeFactors.attach, f (p.1 ^ (a p p.2)) = f (i a ha) := by
    intro a ha
    apply symm
    apply hf.isMultiplicative.map_prod
    intro x _ y _ hxy
    simp_rw [Finset.mem_pi, Finset.mem_Icc, Nat.succ_le_iff] at ha
    apply (Nat.coprime_pow_left_iff (ha x x.2).1 ..).mpr
    apply (Nat.coprime_pow_right_iff (ha y y.2).1 ..).mpr
    have hxp := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp x.2)
    rw [Nat.Prime.coprime_iff_not_dvd hxp]
    rw [Nat.prime_dvd_prime_iff_eq hxp <| Nat.prime_of_mem_primeFactorsList
      (List.mem_toFinset.mp y.2)]
    exact fun hc => hxy (Subtype.ext hc)

  have i_inj : ∀ a ha b hb, i a ha = i b hb → a = b := by
    intro a ha b hb hiab
    apply_fun Nat.factorization at hiab
    ext p hp
    obtain hiabp := DFunLike.ext_iff.mp hiab p
    rw [hfact_i a ha, hfact_i b hb, dif_pos hp, dif_pos hp] at hiabp
    exact hiabp

  have i_surj : ∀ (b : ℕ), b ∈ (d^M).divisors.filter (d ∣ ·) → ∃ a ha, i a ha = b := by
    intro b hb
    have h : (fun p _ => b.factorization p) ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M := by
      rw [Finset.mem_pi]; intro p hp
      rw [Finset.mem_Icc]
      rw [Finset.mem_filter] at hb
      have hb_ne_zero : b ≠ 0 := ne_of_gt <| Nat.pos_of_mem_divisors hb.1
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      constructor
      · rw [←Nat.Prime.dvd_iff_one_le_factorization hpp hb_ne_zero]
        · exact Trans.trans (Nat.dvd_of_mem_primeFactors hp) hb.2
      · rw [Nat.mem_divisors] at hb
        trans Nat.factorization (d^M) p
        · exact (Nat.factorization_le_iff_dvd hb_ne_zero hb.left.right).mpr hb.left.left p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have : d.factorization p ≤ 1 := by
          apply hd.natFactorization_le_one
        exact (mul_le_iff_le_one_right (Nat.pos_of_ne_zero hM)).mpr this
    use (fun p _ => Nat.factorization b p)
    use h
    apply Nat.eq_of_factorization_eq
    · apply hi_ne_zero _ h
    · exact ne_of_gt <| Nat.pos_of_mem_divisors (Finset.mem_filter.mp hb).1
    intro p
    rw [hfact_i (fun p _ => (Nat.factorization b) p) h p]
    rw [Finset.mem_filter, Nat.mem_divisors] at hb
    by_cases hp : p ∈ d.primeFactors
    · rw [dif_pos hp]
    · rw [dif_neg hp, eq_comm, Nat.factorization_eq_zero_iff, ←or_assoc]
      rw [Nat.mem_primeFactors] at hp
      left
      push Not at hp
      by_cases hpp : p.Prime
      · right; intro h
        apply absurd (hp hpp)
        push Not
        exact ⟨hpp.dvd_of_dvd_pow (h.trans hb.1.1), hd.ne_zero⟩
      · left; exact hpp

  exact Finset.sum_bij i hi i_inj i_surj h

theorem prod_primes_dvd_of_dvd (P : ℕ) {s : Finset ℕ} (h : ∀ p ∈ s, p ∣ P) (h' : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, p ∣ P := by
  simp_rw [Nat.prime_iff] at h'
  apply Finset.prod_primes_dvd _ h' h

lemma sqrt_le_self (x : ℝ) (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  refine Iff.mpr Real.sqrt_le_iff ?_
  constructor
  · linarith
  refine le_self_pow₀ hx ?right.h
  norm_num

lemma Nat.squarefree_dvd_pow (a b N : ℕ) (ha : Squarefree a) (hab : a ∣ b ^ N) : a ∣ b := by
  by_cases hN : N=0
  · rw [hN, pow_zero, Nat.dvd_one] at hab
    rw [hab]; simp
  rw [Squarefree.dvd_pow_iff_dvd ha hN] at hab
  exact hab

/-
Proposed generalisation :

theorem selbergBoundingSum_ge_sum_div (s : SelbergSieve)
    (hnu : CompletelyMultiplicative s.nuDivSelf) (hnu_nonneg : ∀ n, 0 ≤ s.nuDivSelf n)
    (hnu_lt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nuDivSelf p < 1):
    s.selbergBoundingSum ≥ ∑ m in
      (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter (fun m => ∀ p, p.Prime → p ∣ m → p ∣ s.prodPrimes),
      s.nu m
-/

theorem selbergBoundingSum_ge_sum_div (s : SelbergSieve) (hP : ∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes)
  (hnu : CompletelyMultiplicative s.nu) (hnu_nonneg : ∀ n, 0 ≤ s.nu n) (hnu_lt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1):
    s.selbergBoundingSum ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), s.nu m := by
  unfold selbergBoundingSum
  calc ∑ l ∈ s.prodPrimes.divisors, (if l ^ 2 ≤ s.level then selbergTerms _ l else 0)
     ≥ ∑ l ∈ s.prodPrimes.divisors.filter (fun (l:ℕ) => l^2 ≤ s.level),
        ∑ m ∈ (l^(Nat.floor s.level)).divisors.filter (l ∣ ·), s.nu m         := ?_
   _ ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), s.nu m           := ?_
  · rw [←Finset.sum_filter]; apply Finset.sum_le_sum; intro l hl
    rw [Finset.mem_filter, Nat.mem_divisors] at hl
    have hlsq : Squarefree l := Squarefree.squarefree_of_dvd hl.1.1 s.prodPrimes_squarefree
    trans (∏ p ∈ l.primeFactors, ∑ n ∈ Finset.Icc 1 (Nat.floor s.level), s.nu (p^n))
    · rw [prod_factors_sum_pow_compMult (Nat.floor s.level) _ s.nu]
      · exact hnu
      · exact hlsq
      · rw [ne_eq, Nat.floor_eq_zero, not_lt]
        exact s.one_le_level
    rw [selbergTerms_apply _ l]
    apply prod_factors_one_div_compMult_ge _ _ hnu _ _ hlsq
    · intro p hpp hpl
      apply hnu_lt p hpp (Trans.trans hpl hl.1.1)
    · exact hnu_nonneg

  rw [←Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hnu_nonneg _)
    intro m hm
    have hprod_pos : 0 < (∏ p ∈ m.primeFactors, p) := by
      apply Finset.prod_pos;
      intro p hp; exact Nat.pos_of_mem_primeFactorsList <| List.mem_toFinset.mp hp
    have hprod_ne_zero :  (∏ p ∈ m.primeFactors, p) ^ ⌊s.level⌋₊ ≠ 0 := by
      apply pow_ne_zero; apply ne_of_gt; apply hprod_pos
    rw [Finset.mem_biUnion]; simp_rw [Finset.mem_filter, Nat.mem_divisors]
    rw [Finset.mem_Icc, Nat.le_floor_iff] at hm
    · have hm_ne_zero : m ≠ 0 := by
        exact ne_of_gt <| Nat.succ_le_iff.mp hm.1
      use ∏ p ∈ m.primeFactors, p
      constructor; constructor; constructor
      · apply prod_primes_dvd_of_dvd <;> intro p hp
        · apply hP p <| Nat.prime_of_mem_primeFactors hp
          trans (m:ℝ)
          · exact_mod_cast Nat.le_of_mem_primeFactors hp
          trans (Real.sqrt s.level)
          · exact hm.2
          apply sqrt_le_self s.level s.one_le_level
        exact Nat.prime_of_mem_primeFactors hp
      · exact prodPrimes_ne_zero
      · rw [←Real.sqrt_le_sqrt_iff (by linarith only [s.one_le_level]), Real.sqrt_sq]
        · trans (m:ℝ)
          · norm_cast; apply Nat.le_of_dvd (Nat.succ_le_iff.mp hm.1)
            exact Nat.prod_primeFactors_dvd m
          exact hm.2
        apply le_of_lt; norm_cast
      constructor; constructor
      · rw [←Nat.factorization_le_iff_dvd _ hprod_ne_zero, Nat.factorization_pow]
        · intro p
          have hy_mul_prod_nonneg : 0 ≤ ⌊s.level⌋₊ * (Nat.factorization (∏ p ∈ m.primeFactors, p)) p := by
            apply mul_nonneg
            · apply Nat.le_floor; norm_cast; linarith only [s.one_le_level]
            · norm_num
          trans (Nat.factorization m) p * 1
          · rw [mul_one]
          rw [Finsupp.smul_apply, smul_eq_mul]
          by_cases hpp : p.Prime
          swap
          · rw [Nat.factorization_eq_zero_of_not_prime _ hpp, zero_mul]; exact hy_mul_prod_nonneg
          by_cases hpdvd : p ∣ m
          swap
          · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd, zero_mul]; exact hy_mul_prod_nonneg
          apply mul_le_mul
          · trans m
            · apply le_of_lt <| Nat.factorization_lt _ _
              apply hm_ne_zero
            apply Nat.le_floor
            refine le_trans hm.2 ?_
            apply sqrt_le_self _ s.one_le_level
          · rw [←Nat.Prime.pow_dvd_iff_le_factorization hpp <| ne_of_gt hprod_pos, pow_one]
            apply Finset.dvd_prod_of_mem
            rw [Nat.mem_primeFactors]
            exact ⟨hpp, hpdvd, hm_ne_zero⟩
          · norm_num
          · norm_num
        exact hm_ne_zero
      · exact hprod_ne_zero
      · exact Nat.prod_primeFactors_dvd m
    · apply Real.sqrt_nonneg
  · intro i hi j hj hij t hti htj x hx
    simp only [Finset.bot_eq_empty, Finset.notMem_empty]
    specialize hti hx
    specialize htj hx
    simp_rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at *
    have h : ∀ i j {n}, i ∣ s.prodPrimes → i ∣ x → x ∣ j ^ n → i ∣ j := by
      intro i j n hiP hix hij
      apply Nat.squarefree_dvd_pow i j n (squarefree_of_dvd_prodPrimes hiP)
      exact Trans.trans hix hij
    have hidvdj : i ∣ j := by
      apply h i j hi.1.1 hti.2 htj.1.1
    have hjdvdi : j ∣ i := by
      apply h j i hj.1.1 htj.2 hti.1.1
    exact hij <| Nat.dvd_antisymm hidvdj hjdvdi

theorem boundingSum_ge_sum (s : SelbergSieve) (hnu : s.nu = (ζ : ArithmeticFunction ℝ).pdiv .id)
  (hP : ∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes) :
    s.selbergBoundingSum ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), 1 / (m:ℝ) := by
  trans ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), (ζ : ArithmeticFunction ℝ).pdiv .id m
  · rw[←hnu]
    apply selbergBoundingSum_ge_sum_div
    · intro p hpp hple
      apply hP p hpp hple
    · rw[hnu]
      exact CompletelyMultiplicative.zeta.pdiv CompletelyMultiplicative.id
    · intro n
      rw[hnu]
      apply div_nonneg
      · by_cases h : n = 0 <;> simp[h]
      simp
    · intro p hpp _
      rw[hnu]
      simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, Nat.cast_ite, CharP.cast_eq_zero, Nat.cast_one,
        ArithmeticFunction.id_apply]
      rw [if_neg, one_div]
      · apply inv_lt_one_of_one_lt₀; norm_cast
        exact hpp.one_lt
      exact hpp.ne_zero
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_Icc] at hm
  simp only [one_div, ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply_ne (show m ≠ 0 by omega), Nat.cast_one,
    ArithmeticFunction.id_apply];

theorem boundingSum_ge_log (s : SelbergSieve) (hnu : s.nu = (ζ : ArithmeticFunction ℝ).pdiv .id)
  (hP : ∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes)  :
    s.selbergBoundingSum ≥ Real.log (s.level) / 2 := by
  trans (∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), 1 / (m:ℝ))
  · exact boundingSum_ge_sum s hnu hP
  trans (Real.log <| Real.sqrt s.level)
  · rw [ge_iff_le]; simp_rw[one_div]
    apply Aux.log_le_sum_inv (Real.sqrt s.level)
    rw [Real.le_sqrt] <;> linarith[s.one_le_level]
  · apply ge_of_eq
    refine Real.log_sqrt ?h.hx
    linarith[s.one_le_level]

open ArithmeticFunction

theorem rem_sum_le_of_const (s : SelbergSieve) (C : ℝ) (hrem : ∀ d > 0, |rem (s := s.toBoundingSieve) d| ≤ C) :
    ∑ d ∈ s.prodPrimes.divisors, (if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |rem (s := s.toBoundingSieve) d| else 0)
      ≤ C * s.level * (1+Real.log s.level)^3 := by
  rw [←Finset.sum_filter]
  trans (∑ d ∈  Finset.filter (fun d:ℕ => ↑d ≤ s.level) (s.prodPrimes.divisors),  3 ^ ω d * C )
  · gcongr with d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    apply hrem d
    apply Nat.pos_of_ne_zero
    apply ne_zero_of_dvd_ne_zero hd.1.2 hd.1.1
  rw [←Finset.sum_mul, mul_comm, mul_assoc]
  gcongr
  · linarith [abs_nonneg <| rem (s := s.toBoundingSieve) 1, hrem 1 (by norm_num)]
  rw [Finset.sum_filter]
  apply Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow (hx := s.one_le_level)
  apply prodPrimes_squarefree

end Sieve
end

/-
Copyright (c) 2024 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk
-/

open Sieve SelbergSieve BoundingSieve
open Filter Asymptotics
open scoped Nat ArithmeticFunction BigOperators ArithmeticFunction.zeta ArithmeticFunction.omega

noncomputable section
namespace BrunTitchmarsh

/-- Sifting primes ≤ z from the interval [x, x+y] -/
def primeInterSieve (x y z : ℝ) (hz : 1 ≤ z) : SelbergSieve where
  support := Finset.Icc (Nat.ceil x) (Nat.floor (x+y))
  prodPrimes := primorial (Nat.floor z)
  prodPrimes_squarefree := primorial_squarefree _
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := y
  nu := (ζ : ArithmeticFunction ℝ).pdiv .id
  nu_mult := by arith_mult
  nu_pos_of_prime := fun p hp _ ↦ by
    simp [if_neg hp.ne_zero, Nat.pos_of_ne_zero hp.ne_zero]
  nu_lt_one_of_prime := fun p hp _ ↦ by
    simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, hp.ne_zero, ↓reduceIte, Nat.cast_one,
      ArithmeticFunction.id_apply, one_div]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast hp.one_lt
  level := z
  one_le_level := hz

/-- The number of primes in the interval [a, b] -/
def primesBetween (a b : ℝ) : ℕ :=
  (Finset.Icc (Nat.ceil a) (Nat.floor b)).filter Nat.Prime |>.card

variable (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 1 ≤ z)

open Classical in
theorem siftedSum_eq_card :
    siftedSum (s := toBoundingSieve (self := primeInterSieve x y z hz)) =
      ((Finset.Icc (Nat.ceil x) (Nat.floor (x+y))).filter
        (fun d ↦ ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ d)).card := by
  apply Sieve.siftedSum_eq
  · exact fun _ _ ↦ rfl
  · exact hz
  · rfl

open Classical in
theorem primesBetween_subset :
  (Finset.Icc (Nat.ceil x) (Nat.floor (x+y))).filter Nat.Prime ⊆
    (Finset.Icc (Nat.ceil x) (Nat.floor (x+y))).filter
      (fun d ↦ ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ d) ∪
      (Finset.Icc 1 (Nat.floor z)) := by
  intro p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le, Finset.mem_union, and_imp]
  intro hx hxy hp
  by_cases hpz : p ≤ z
  · right
    rw [Nat.le_floor_iff (by linarith)]
    have := hp.ne_zero
    exact ⟨by omega, hpz⟩
  · refine Or.inl ⟨⟨hx, hxy⟩, fun q hq hqz ↦ ?_⟩
    rw [hp.dvd_iff_eq (hq.ne_one)]
    rintro rfl
    exact hpz hqz

theorem primesBetween_le_siftedSum_add :
    primesBetween x (x+y) ≤
      siftedSum (s := toBoundingSieve (self := primeInterSieve x y z hz)) + z := by
  classical
  trans ↑((Finset.Icc (Nat.ceil x) (Nat.floor (x+y))).filter
      (fun d ↦ ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ d) ∪
      (Finset.Icc 1 (Nat.floor z))).card
  · rw [primesBetween]
    exact_mod_cast Finset.card_le_card (primesBetween_subset _ _ _)
  trans ↑((Finset.Icc (Nat.ceil x) (Nat.floor (x+y))).filter
      (fun d ↦ ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ d)).card +
      ↑(Finset.Icc 1 (Nat.floor z)).card
  · exact_mod_cast Finset.card_union_le _ _
  rw [siftedSum_eq_card]
  gcongr
  rw [Nat.card_Icc]
  simp only [add_tsub_cancel_right]
  apply Nat.floor_le
  linarith

section Remainder

theorem Ioc_filter_dvd_eq (d a b : ℕ) (hd : d ≠ 0) :
  Finset.filter (fun x ↦ d ∣ x) (Finset.Ioc a b) =
    Finset.image (fun x ↦ x * d) (Finset.Ioc (a / d) (b / d)) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
  constructor
  · intro hn
    rcases hn with ⟨⟨han, hnb⟩, hd⟩
    refine ⟨n/d, ⟨Nat.div_lt_div_of_lt_of_dvd hd han,
      Nat.div_le_div_right (Nat.le_floor hnb)⟩, Nat.div_mul_cancel hd⟩
  · rintro ⟨r, ⟨ha, ha'⟩, rfl⟩
    refine ⟨⟨(Nat.div_lt_iff_lt_mul (by omega)).mp ha, Nat.mul_le_of_le_div d r b ha'⟩,
      Nat.dvd_mul_left d r⟩

theorem card_Ioc_filter_dvd (d a b : ℕ) (hd : d ≠ 0) :
    (Finset.filter (fun x ↦ d ∣ x) (Finset.Ioc a b)).card =
      b / d - a / d := by
  rw [Ioc_filter_dvd_eq _ _ _ hd, Finset.card_image_of_injective _ <| mul_left_injective₀ hd,
    Nat.card_Ioc]

include hx in
theorem multSum_eq (d : ℕ) (hd : d ≠ 0) :
    multSum (s := toBoundingSieve (self := primeInterSieve x y z hz)) d =
      ↑(⌊x + y⌋₊ / d - (⌈x⌉₊ - 1) / d) := by
  unfold multSum
  rw [primeInterSieve]
  simp only [Finset.sum_boole, Nat.cast_inj]
  trans ↑(Finset.Ioc (Nat.ceil x - 1) (Nat.floor (x+y)) |>.filter (d ∣ ·) |>.card)
  · rw [← Finset.Icc_add_one_left_eq_Ioc, Nat.sub_add_cancel (Nat.one_le_ceil_iff.mpr hx)]
  · rw [BrunTitchmarsh.card_Ioc_filter_dvd _ _ _ hd]

include hx in
theorem rem_eq (d : ℕ) (hd : d ≠ 0) :
    rem (s := toBoundingSieve (self := primeInterSieve x y z hz)) d =
      ↑(⌊x + y⌋₊ / d - (⌈x⌉₊ - 1) / d) - (↑d)⁻¹ * y := by
  unfold rem
  rw [multSum_eq x y z hx hz d hd]
  simp [primeInterSieve, if_neg hd]

theorem Nat.ceil_le_self_add_one (x : ℝ) (hx : 0 ≤ x) : Nat.ceil x ≤ x + 1 := by
  trans Nat.floor x + 1
  · exact_mod_cast Nat.ceil_le_floor_add_one x
  · gcongr
    exact Nat.floor_le hx

theorem floor_approx (x : ℝ) (hx : 0 ≤ x) :
    ∃ C, |C| ≤ 1 ∧ ↑((Nat.floor x)) = x + C := by
  use ↑(Nat.floor x) - x
  simp only [add_sub_cancel, and_true]
  rw [abs_le]
  refine ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le hx]⟩

theorem ceil_approx (x : ℝ) (hx : 0 ≤ x) : ∃ C, |C| ≤ 1 ∧ ↑((Nat.ceil x)) = x + C := by
  use ↑(Nat.ceil x) - x
  simp only [add_sub_cancel, and_true, abs_le]
  refine ⟨by linarith [Nat.le_ceil x], ?_⟩
  rw [tsub_le_iff_right, add_comm]
  exact Nat.ceil_le_self_add_one x hx

theorem nat_div_approx (a b : ℕ) : ∃ C, |C| ≤ 1 ∧ ↑(a/b) = (a/b : ℝ) + C := by
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  exact floor_approx (a/b:ℝ) (by positivity)

theorem floor_div_approx (x : ℝ) (hx : 0 ≤ x) (d : ℕ) :
    ∃ C, |C| ≤ 2 ∧ ↑((Nat.floor x)/d) = x / d + C := by
  by_cases hd : d = 0
  · simp [hd]
  · obtain ⟨C₁, hC₁_le, hC₁⟩ := nat_div_approx (Nat.floor x) d
    obtain ⟨C₂, hC₂_le, hC₂⟩ := floor_approx x hx
    rw [hC₁, hC₂]
    refine ⟨C₁ + C₂/d, ?_, by ring⟩
    have : |C₁ + C₂/d| ≤ |C₁| + |C₂/d| := abs_add_le C₁ (C₂ / ↑d)
    have : |C₂/d| ≤ |C₂| := by
      rw [abs_div]
      refine div_le_self (abs_nonneg C₂) ?_
      simp only [Nat.abs_cast, Nat.one_le_cast]
      omega
    linarith

include hx hy in
theorem abs_rem_le {d : ℕ} (hd : d ≠ 0) :
    |rem (s := toBoundingSieve (self := primeInterSieve x y z hz)) d| ≤ 5 := by
  rw [rem_eq _ _ _ hx hz _ hd]
  have hpush : ↑(⌊x + y⌋₊ / d - (⌈x⌉₊ - 1) / d) =
      (↑(⌊x + y⌋₊ / d) - ↑((⌈x⌉₊ - 1) / d) : ℝ) := by
    rw [Nat.cast_sub]
    gcongr
    rw [Nat.le_floor_iff, ← add_le_add_iff_right 1]
    · rw_mod_cast [Nat.sub_add_cancel (by simp [hx])]
      linarith [Nat.ceil_le_self_add_one x (le_of_lt hx)]
    linarith
  rw [hpush]
  obtain ⟨C₁, hC₁_le, hC₁⟩ := floor_div_approx (x + y) (by linarith) d
  obtain ⟨C₂, hC₂_le, hC₂⟩ := nat_div_approx (Nat.ceil x - 1) d
  obtain ⟨C₃, hC₃_le, hC₃⟩ := ceil_approx (x) (by linarith)
  rw [hC₁, hC₂, Nat.cast_sub, hC₃]
  · ring_nf
    rw [(by ring_nf : |(↑d)⁻¹ - (↑d)⁻¹ * C₃ + C₁ - C₂| = |(↑d)⁻¹ - (↑d)⁻¹ * C₃ + (C₁ - C₂)|)]
    have : |(↑d)⁻¹ - (↑d)⁻¹ * C₃ + (C₁ - C₂)| ≤
        |(↑d)⁻¹ - (↑d)⁻¹ * C₃| + |C₁ - C₂| := abs_add_le _ _
    have : |(↑d)⁻¹ - (↑d)⁻¹ * C₃| ≤
        |(↑d)⁻¹| + |(↑d)⁻¹ * C₃| := abs_sub _ _
    have : |C₁ - C₂| ≤ |C₁| + |C₂| := abs_sub _ _
    have : |(d:ℝ)⁻¹| ≤ 1 := by
      rw [abs_inv, Nat.abs_cast]
      exact Nat.cast_inv_le_one _
    have : |(↑d)⁻¹ * C₃| ≤ |C₃| := by
      rw [inv_mul_eq_div, abs_div]
      refine div_le_self (abs_nonneg _) ?_
      rw [Nat.abs_cast, Nat.one_le_cast]
      omega
    linarith
  · simp [hx]

end Remainder

theorem boudingSum_ge : (primeInterSieve x y z hz).selbergBoundingSum ≥ Real.log z / 2 := by
  apply boundingSum_ge_log
  · exact rfl
  · intro p hpp hp
    erw [prime_dvd_primorial_iff]
    · exact Nat.le_floor hp
    · exact hpp

include hx hy in
theorem primeSieve_rem_sum_le :
    ∑ d ∈ (primeInterSieve x y z hz).prodPrimes.divisors,
        (if (d : ℝ) ≤ z then (3:ℝ) ^ ω d *
          |rem (s := toBoundingSieve (self := primeInterSieve x y z hz)) d| else 0)
      ≤ 5 * z * (1 + Real.log z) ^ 3 := by
  refine rem_sum_le_of_const (primeInterSieve x y z hz) 5 (fun d hd ↦ ?_)
  apply abs_rem_le _ _ _ <;> linarith

include hx hy in
theorem siftedSum_le (hz : 1 < z) :
    siftedSum (s := toBoundingSieve (self := primeInterSieve x y z (le_of_lt hz)))
      ≤ 2 * y / Real.log z + 5 * z * (1 + Real.log z) ^ 3 := by
  apply le_trans (SelbergSieve.selberg_bound_simple ..)
  calc _ ≤ y / (Real.log z / 2) + 5 * z * (1 + Real.log z) ^ 3 := ?_
       _ = _ := by ring
  gcongr
  · linarith [Real.log_pos hz]
  · rfl
  · exact boudingSum_ge _ _ _ _
  · exact primeSieve_rem_sum_le x y z hx hy _

include hx hy in
theorem primesBetween_le (hz : 1 < z) :
    primesBetween x (x+y) ≤ 2 * y / Real.log z + 6 * z * (1 + Real.log z) ^ 3 := by
  have : z ≤ z * (1 + Real.log z) ^ 3 := by
    apply le_mul_of_one_le_right
    · linarith
    · apply one_le_pow₀
      linarith [Real.log_nonneg (by linarith)]
  linarith [siftedSum_le _ _ _ hx hy hz, primesBetween_le_siftedSum_add x y z hz.le]


end BrunTitchmarsh
end
namespace OMA.Est195
open Real
lemma grow {t c C : ℝ} {m : ℕ} (ht : 480 ≤ t) (hc : 1/120 ≤ c) (hm : m = c*480)
    (hC : 0 ≤ C) (hb : C*480^4 ≤ (27/10:ℝ)^m) : C*t^4 ≤ exp (c*t) := by
  have h₁ : t ≤ 480 * exp ((t-480)/480) := by linarith [Real.add_one_le_exp ((t-480)/480)]
  calc
    _ ≤ C*(480*exp ((t-480)/480))^4 := by gcongr
    _ = C*480^4*exp (↑(4:ℕ)*((t-480)/480)) := by rw [Real.exp_nat_mul,mul_pow]; ring
    _ ≤ (exp 1)^m * exp (c*(t-480)) := by
      apply mul_le_mul (hb.trans (pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.exp_one_gt_d9] : 27/10 ≤ exp 1) _)) _ (exp_pos _).le (by positivity)
      apply Real.exp_le_exp.mpr
      norm_num
      nlinarith
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add,hm]; ring_nf

lemma grow₁ {t : ℝ} (ht : 480 ≤ t) : 10^15*t^4 ≤ exp (1/8*t) :=
  grow (m:=60) ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma grow₂ {t : ℝ} (ht : 480 ≤ t) : 2*10^20*t^4 ≤ exp (3/20*t) :=
  grow (m:=72) ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxRecDepth 4096 in
lemma log_big {x : ℕ} (hx : 260000000^25 ≤ x) : 480 ≤ log x := by
  have h : (2:ℝ)^696 ≤ x := by exact_mod_cast (le_trans (by decide +kernel : 2^696 ≤ 260000000^25) hx)
  have h' := Real.log_le_log (by norm_num) h
  rw [Real.log_pow] at h'
  push_cast at h'
  linarith [Real.log_two_gt_d9]
end OMA.Est195
namespace OMA.Factor195
open Real Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def lf (n : ℕ) := ∑ i ∈ Ioc 0 n, log i
def integ (x : ℝ) := x*log x - x

lemma lf_von (X i : ℕ) (hi : 0 < i) :
    lf (X/i) = ∑ m ∈ Ioc 0 X, ArithmeticFunction.vonMangoldt m * (↑(X/m/i : ℕ):ℝ) := by
  have hs := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (ArithmeticFunction.vonMangoldt) (X/i)
  rw [ArithmeticFunction.vonMangoldt_mul_zeta] at hs
  unfold lf
  simp only [ArithmeticFunction.log_apply] at hs
  rw [hs]
  refine sum_subset_zero_on_sdiff (Ioc_subset_Ioc le_rfl (Nat.div_le_self _ _)) ?_ ?_
  · intro m hm
    have hm' := mem_sdiff.mp hm
    have h0 := (mem_Ioc.mp hm'.1).1
    have hlt : X/i < m := lt_of_not_ge (fun h => hm'.2 (mem_Ioc.mpr ⟨h0,h⟩))
    rw [Nat.div_div_eq_div_mul, mul_comm m i, ← Nat.div_div_eq_div_mul,
      Nat.div_eq_of_lt hlt,Nat.cast_zero,mul_zero]
  · intro m _
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm i m]

lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)*log x ≤ integ y - integ x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have g := mul_le_mul_of_nonneg_right h hy.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hy.ne'] at g
  unfold integ
  linarith

lemma lf_bounds {n : ℕ} (hn : 1 ≤ n) :
    integ n + 1 ≤ lf n ∧ lf n ≤ integ (n+1) + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [lf,integ]
    all_goals linarith [Real.log_two_gt_d9]
  | succ k hk ih =>
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk
    have h₁ := tangent (x := k+1) (y := k) (by positivity) hk0
    have h₂ := tangent (x := k+1) (y := k+1+1) (by positivity) (by positivity)
    have he : lf (k+1) = lf k + log ((k:ℝ)+1) := by
      unfold lf
      rw [← sum_Ioc_consecutive _ (Nat.zero_le k) (Nat.le_succ k)]
      simp
    rw [he,Nat.cast_succ]
    constructor <;> linarith

lemma lf_approx {X i : ℕ} {t : ℝ} (hi : 0 < i) (hle : i ≤ X)
    (ht : 1 ≤ t) (hu : log ((X:ℝ)+1) ≤ 2*t) :
    |lf (X/i) - integ ((X:ℝ)/i)| ≤ 3*t := by
  let N := X/i
  let u := (X:ℝ)/i
  have hN : 1 ≤ N := Nat.div_pos hle hi
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hi0 : (0:ℝ) < i := by exact_mod_cast hi
  have hl : (N:ℝ) ≤ u := (le_div_iff₀ hi0).mpr (by exact_mod_cast Nat.div_mul_le_self X i)
  have hr : u ≤ N+1 := (div_le_iff₀ hi0).mpr (by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hi).mp (Nat.lt_succ_self (X/i))).le)
  have hu0 := hN0.trans_le hl
  have hnx : (N:ℝ) ≤ X := by exact_mod_cast Nat.div_le_self _ _
  have hl₁ : log u ≤ 2*t := (Real.log_le_log hu0 (by linarith : u ≤ (X:ℝ)+1)).trans hu
  have hl₂ : log (N+1) ≤ 2*t := (Real.log_le_log (by positivity)
    (by linarith : (N:ℝ)+1 ≤ (X:ℝ)+1)).trans hu
  obtain ⟨h₁,h₂⟩ := lf_bounds hN
  apply abs_le.mpr
  constructor
  · have h := tangent hu0 hN0
    have h' := mul_le_mul_of_nonneg_left hl₁ (sub_nonneg.mpr hl)
    change -(3*t) ≤ lf N - integ u
    nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ t by linarith)]
  · have h := tangent (x := N+1) (by positivity) hu0
    have h' := mul_le_mul_of_nonneg_left hl₂ (sub_nonneg.mpr hr)
    change lf N - integ u ≤ 3*t
    nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ t by linarith)]

end
end OMA.Factor195
namespace OMA.Factor195
open Real Finset
open scoped ArithmeticFunction.vonMangoldt

abbrev Line := ℕ × ℤ × ℕ

def valid (v : Line) : Bool :=
  (12 ≤ v.1 && v.1 ≤ 700 && 2^v.2.2 ≤ v.1^100000 && v.1^100000 ≤ 2^(v.2.2+1))

def mass : List Line → ℤ
  | [] => 0
  | (_,b,_) :: L => b + mass L

def err : List Line → ℤ
  | [] => 0
  | (i,b,_) :: L => (i:ℤ) * b.natAbs + err L

def gain : List Line → ℤ
  | [] => 0
  | (_,b,u) :: L => -(u:ℤ) * b - max b 0 + gain L

def debt : List Line → ℤ
  | [] => 0
  | (i,b,_) :: L => (i:ℤ) * max (-b) 0 + debt L

def wt (j : ℕ) : List Line → ℤ
  | [] => 0
  | (i,b,_) :: L => (i:ℤ) * b * ↑(j/i : ℕ) + wt j L

def coeff : List Line := [
  (12,833333333,358496),
  (13,-769230772,370043),
  (24,-416666667,458496),
  (26,384615385,470043),
  (36,-277777778,516992),
  (39,256410256,528540),
  (60,-166666667,590689),
  (65,153846154,602236),
  (72,138888889,616992),
  (78,-128205128,628540),
  (84,-119047619,639231),
  (91,109890110,650779),
  (120,83333333,690689),
  (130,-76923077,702236),
  (132,-75757576,704439),
  (143,69930070,715987),
  (156,-64102564,728540),
  (168,59523810,739231),
  (169,59171598,740087),
  (180,27724008,749185),
  (182,-27419348,750779),
  (195,-51282051,760733),
  (204,-49019608,767242),
  (221,45248869,778790),
  (228,-43859649,783289),
  (247,40485830,794836),
  (252,39682540,797727),
  (264,28390760,804439),
  (273,-27454801,809275),
  (276,-36231884,810852),
  (286,-34965035,815987),
  (299,16754778,822400),
  (300,16634405,822881),
  (312,32051282,828540),
  (338,-29585799,840087),
  (348,-14395628,844294),
  (351,-7136294,845532),
  (360,-20766121,849185),
  (364,-13762853,850779),
  (390,25641026,860733),
  (396,25252525,862935),
  (408,18370492,867242),
  (442,-11334114,878790),
  (444,-5597933,879441),
  (468,16015301,887036),
  (494,-15172390,894836),
  (504,-19841270,897727),
  (507,-9881023,898584),
  (540,4674438,907681),
  (546,4552165,909275),
  (552,18115942,910852),
  (598,-4188694,922400),
  (611,4099573,925502),
  (689,3635471,942836)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma numeric : coeff.all valid = true ∧ mass coeff = 0 ∧ err coeff = 432485482250 ∧
    gain coeff = 8455659370794 ∧ debt coeff = 214990320935 ∧ wt 12 coeff = 9999999996 := by
  decide +kernel


def plus (j : ℕ) := 9999999996*(j/12) +
    10000000010*(j/26) +
    9999999984*(j/39) +
    10000000010*(j/65) +
    10000000008*(j/72) +
    10000000010*(j/91) +
    9999999960*(j/120) +
    10000000010*(j/143) +
    10000000080*(j/168) +
    10000000062*(j/169) +
    4990321440*(j/180) +
    10000000049*(j/221) +
    10000000010*(j/247) +
    10000000080*(j/252) +
    7495160640*(j/264) +
    5009678622*(j/299) +
    4990321500*(j/300) +
    9999999984*(j/312) +
    10000000140*(j/390) +
    9999999900*(j/396) +
    7495160736*(j/408) +
    7495160868*(j/468) +
    2524196520*(j/540) +
    2485482090*(j/546) +
    9999999984*(j/552) +
    2504839103*(j/611) +
    2504839519*(j/689)
def minus (j : ℕ) := 10000000036*(j/13) +
    10000000008*(j/24) +
    10000000008*(j/36) +
    10000000020*(j/60) +
    9999999984*(j/78) +
    9999999996*(j/84) +
    10000000010*(j/130) +
    10000000032*(j/132) +
    9999999984*(j/156) +
    4990321336*(j/182) +
    9999999945*(j/195) +
    10000000032*(j/204) +
    9999999972*(j/228) +
    7495160673*(j/273) +
    9999999984*(j/276) +
    10000000010*(j/286) +
    10000000062*(j/338) +
    5009678544*(j/348) +
    2504839194*(j/351) +
    7475803560*(j/360) +
    5009678492*(j/364) +
    5009678388*(j/442) +
    2485482252*(j/444) +
    7495160660*(j/494) +
    10000000080*(j/504) +
    5009678661*(j/507) +
    2504839012*(j/598)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma eval_wt (j : ℕ) : wt j coeff = (plus j:ℤ) - (minus j:ℤ) := by
  simp only [wt, coeff, plus, minus, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

lemma eval_wt_nat (j : ℕ) : (wt j coeff).toNat = plus j - minus j := by
  rw [eval_wt]
  omega

def cost (j : ℕ) :=
  (100000000 * (plus j - minus j)) / (j*(j+1)) + 1

def batch (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => cost (a+n) + batch a n

def batches : ℕ → ℕ
  | 0 => 0
  | n+1 => batch (13+n*250) 250 + batches n

end OMA.Factor195
namespace OMA.Factor195
open Real Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

lemma line_log {i u : ℕ} (hi : 0 < i) (hl : 2^u ≤ i^100000) (hr : i^100000 ≤ 2^(u+1))
    (b : ℤ) : ((-(u:ℤ) * b - max b 0:ℤ):ℝ) * (log 2/100000) ≤ -(b:ℝ)*log i := by
  have hip : (0:ℝ) < i := by exact_mod_cast hi
  have h₁ := log_le_log (by positivity) (show (2:ℝ)^u ≤ (i:ℝ)^100000 by exact_mod_cast hl)
  have h₂ := log_le_log (by positivity) (show (i:ℝ)^100000 ≤ (2:ℝ)^(u+1) by exact_mod_cast hr)
  rw [log_pow,log_pow] at h₁ h₂
  push_cast at h₁ h₂
  rcases le_total b 0 with hb|hb
  · rw [max_eq_right hb]
    push_cast
    have hb' : (b:ℝ) ≤ 0 := by exact_mod_cast hb
    nlinarith only [mul_le_mul_of_nonpos_right h₁ hb']
  · rw [max_eq_left hb]
    push_cast
    have hb' : (0:ℝ) ≤ b := by exact_mod_cast hb
    nlinarith only [mul_le_mul_of_nonneg_right h₂ hb']

set_option maxHeartbeats 1800000 in
lemma weighted_sum {X : ℕ} {t : ℝ} (hX : 700 ≤ X) (ht : 1 ≤ t)
    (hu : log ((X:ℝ)+1) ≤ 2*t) (L : List Line) (hL : L.all valid = true) :
    (mass L:ℝ) * integ X + (gain L:ℝ)*(log 2/100000)*X - (err L:ℝ)*(3*t) ≤
      ∑ m ∈ Ioc 0 X, ArithmeticFunction.vonMangoldt m * (wt (X/m) L : ℝ) := by
  induction L with
  | nil => simp [mass, gain, err, wt]
  | cons v L ih =>
    rcases v with ⟨i,b,u⟩
    rw [List.all_cons,Bool.and_eq_true] at hL
    have hi := hL.1
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hi
    obtain ⟨⟨⟨hi₁,hi₂⟩,hlo⟩,hhi⟩ := hi
    have hi0 : 0 < i := by omega
    have hi' : (0:ℝ) < i := by exact_mod_cast hi0
    have hX' : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hlog := mul_le_mul_of_nonneg_right (line_log hi0 hlo hhi b) hX'.le
    have he := lf_approx hi0 (hi₂.trans hX) ht hu
    have he' : -((i:ℝ) * |(b:ℝ)| * (3*t)) ≤
        i*b*(lf (X/i)-integ ((X:ℝ)/i)) := by
      have h := mul_le_mul_of_nonneg_left he (show 0 ≤ |(i:ℝ)*b| by positivity)
      rw [← abs_mul,abs_mul (i:ℝ),abs_of_pos hi'] at h
      exact (abs_le.mp h).1
    have hf : (i:ℝ)*b*integ ((X:ℝ)/i) = (b:ℝ)*integ X - b*log i*X := by
      unfold integ
      rw [log_div hX'.ne' hi'.ne']
      field_simp
      ring
    have hh : (∑ m ∈ Ioc 0 X, ArithmeticFunction.vonMangoldt m * (wt (X/m) ((i,b,u)::L) : ℝ)) =
        (i:ℝ) * b * lf (X/i) + ∑ m ∈ Ioc 0 X, ArithmeticFunction.vonMangoldt m * (wt (X/m) L : ℝ) := by
      rw [lf_von X i hi0,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      rw [wt]
      simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast]
      ring
    rw [hh,mass,gain,err]
    push_cast at hlog ⊢
    linarith only [ih hL.2,hlog,he',hf]

lemma bound_wt (j : ℕ) (L : List Line) (hL : L.all valid = true) :
    wt j L ≤ j * mass L + debt L := by
  induction L with
  | nil => simp [wt,mass,debt]
  | cons v L ih =>
    rcases v with ⟨i,b,u⟩
    rw [wt,mass,debt]
    rw [List.all_cons,Bool.and_eq_true] at hL
    specialize ih hL.2
    have hi := hL.1
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hi
    have h : (j:ℤ) = i * (↑(j/i : ℕ):ℤ) + ↑(j%i) := by exact_mod_cast (Nat.div_add_mod j i).symm
    have h' : (↑(j%i):ℤ) ≤ i := by exact_mod_cast (Nat.mod_lt j (by omega : 0 < i)).le
    have h₁ := mul_le_mul_of_nonneg_right (le_max_left (-b) 0) (Int.natCast_nonneg (j%i))
    have h₂ := mul_le_mul_of_nonneg_right h' (le_max_right (-b) 0)
    nlinarith only [ih,h₁,h₂,congrArg (fun z => b*z) h]

end
end OMA.Factor195

namespace OMA.Factor195
open Real Finset Chebyshev OMA.Est195
noncomputable section

lemma lt_log4 : log 4 < 1.4 := by
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

lemma theta_window {a b x : ℝ} (hx : 1 ≤ x) (ht : 480 ≤ log x)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2*x) :
    theta b - theta a ≤ (↑((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card:ℝ) * (1.01*log x) := by
  have hf := Nat.floor_mono hab
  have ht' : log (2*x) ≤ 1.01 * log x := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_two_lt_d9]
  unfold theta
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hf,filter_union, sum_union
    (Disjoint.mono (filter_subset ..) (filter_subset ..) (Ioc_disjoint_Ioc_of_le le_rfl)),
    add_sub_cancel_left]
  calc
    _ ≤ ∑ _p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1.01*log x := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp,hpr⟩ := mem_filter.mp hp
      have h := (Nat.cast_le.mpr (mem_Ioc.mp hp).2).trans
        ((Nat.floor_le (ha.le.trans hab)).trans hb)
      exact (log_le_log (by exact_mod_cast hpr.pos) h).trans ht'
    _ = _ := by simp

lemma psi_root {y : ℝ} (_hy : 0 ≤ y) : psi y - theta y ≤ 18 * √y := by
  rcases le_total y 1 with h|h
  · rw [theta_eq_zero_of_le_one h, psi_eq_zero_of_le_one h, sub_self]
    positivity
  have hf (n : ℕ) (hn : 2 ≤ n) : psi (y^(1/(n:ℝ))) ≤ (log 4 + 4)*√y := by
    grw [psi_le_const_mul_self (by positivity),sqrt_eq_rpow y]
    gcongr
    norm_cast
  linarith [psi_sub_theta_le_psi_add_psi_add_psi y, hf 2 le_rfl, hf 3 (by decide),
    hf 5 (by decide), mul_le_mul_of_nonneg_right lt_log4.le (sqrt_nonneg y),sqrt_nonneg y]

lemma root_small {x y : ℝ} (hx : 260000000^25 ≤ x) (hy : 0 ≤ y) (hb : y ≤ 2*x) :
    psi y - theta y ≤ x/100000000000 := by
  refine (psi_root hy).trans ?_
  have hx' : 10^30 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 18),Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith only [hb,mul_le_mul_of_nonneg_right hx' hx0,hx0]

lemma sieve_err {x t : ℝ} (ht : 480 ≤ t) (hx : exp t = x) :
    6 * exp (7/8*t) * (1+7/8*t)^3 * (1.01*t) ≤ x/100000000000 := by
  have ht' : 0 < t := by linarith
  have h : (1+7/8*t)^3 ≤ t^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ = (6*(1+7/8*t)^3*(1.01*t))*exp (7/8*t) := by ring
    _ ≤ exp (1/8*t)/100000000000 * exp (7/8*t) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      nlinarith only [grow₁ ht,mul_le_mul_of_nonneg_right h ht'.le,pow_nonneg ht'.le 4]
    _ = _ := by rw [div_mul_eq_mul_div,← exp_add,show 1/8*t+7/8*t = t by ring,hx]

set_option maxHeartbeats 1500000 in
lemma psi_window {x a b : ℝ} (hx : 260000000^25 ≤ x) (ht : 480 ≤ log x)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ 2*x) :
    psi b - psi a ≤ 2.35 * (b-a) + x/10000000000 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < log x := by linarith
  have hz : 1 < exp (7/8*log x) := one_lt_exp_iff.mpr (by linarith)
  have hs := BrunTitchmarsh.primesBetween_le a (b-a) _ ha (sub_pos.mpr hab) hz
  rw [add_sub_cancel,Real.log_exp] at hs
  have ht' := theta_window hx1 ht ha hab.le hb
  have hc : ((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card ≤ BrunTitchmarsh.primesBetween a b := by
    apply card_le_card
    apply filter_subset_filter
    intro p hp
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hp
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (Nat.lt_of_floor_lt hl).le,hr⟩
  have hc' : (↑((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) ≤
      ↑(BrunTitchmarsh.primesBetween a b) := by exact_mod_cast hc
  have h := mul_le_mul_of_nonneg_right (hc'.trans hs) (show 0 ≤ 1.01*log x by positivity)
  rw [add_mul,show 2*(b-a)/(7/8*log x)*(1.01*log x) = 404/175*(b-a) by field_simp; ring] at h
  linarith only [h,ht',sieve_err ht (exp_log hx0),root_small hx (ha.trans hab).le hb,
    theta_le_psi a,hx0,hab]

end
end OMA.Factor195
namespace OMA.Factor195
/- 把正权重的累计费用分段计算，使各段的内核归约彼此独立。 -/
private def localCost (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => batch (13+(s+k)*250) 250 + localCost s k

private lemma cost_step (s k : ℕ) : batches (s+k) = localCost s k + batches s := by
  induction k with
  | zero => simp [localCost]
  | succ k ih =>
    rw [← Nat.add_assoc,batches,ih,localCost,Nat.add_assoc]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part0 : localCost 0 8 = 701628412435081 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part8 : localCost 8 8 = 118436032091960 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part16 : localCost 16 8 = 29121000805106 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part24 : localCost 24 8 = 12895260689440 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part32 : localCost 32 8 = 9720304042083 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part40 : localCost 40 8 = 6549436433911 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part48 : localCost 48 8 = 3672241574222 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part56 : localCost 56 8 = 3804522180137 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part64 : localCost 64 8 = 2577887689526 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part72 : localCost 72 8 = 1818229944868 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part80 : localCost 80 8 = 1885839246895 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part88 : localCost 88 8 = 1814978509049 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part96 : localCost 96 8 = 1329856567141 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part104 : localCost 104 8 = 1095795200593 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part112 : localCost 112 8 = 1094686770430 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part120 : localCost 120 8 = 781485955079 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part128 : localCost 128 8 = 619437225298 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part136 : localCost 136 8 = 623768218844 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part144 : localCost 144 8 = 410208630475 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part152 : localCost 152 8 = 576889446940 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part160 : localCost 160 8 = 370985769979 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part168 : localCost 168 8 = 431601243336 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part176 : localCost 176 8 = 364574696015 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part184 : localCost 184 8 = 367828776355 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part192 : localCost 192 8 = 399335584478 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part200 : localCost 200 8 = 315426588690 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part208 : localCost 208 8 = 288505542353 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part216 : localCost 216 8 = 313412303307 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part224 : localCost 224 8 = 210679333232 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part232 : localCost 232 8 = 219885466166 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part240 : localCost 240 8 = 225966184762 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part248 : localCost 248 8 = 180450598469 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part256 : localCost 256 8 = 133148800215 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part264 : localCost 264 8 = 193439565081 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part272 : localCost 272 8 = 138524926320 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part280 : localCost 280 8 = 194797860373 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part288 : localCost 288 8 = 147950128445 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part296 : localCost 296 8 = 161231416716 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part304 : localCost 304 8 = 150535939554 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part312 : localCost 312 8 = 146200262932 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part320 : localCost 320 8 = 106252192579 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part328 : localCost 328 8 = 140166636076 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part336 : localCost 336 8 = 108917003890 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part344 : localCost 344 8 = 89773434825 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part352 : localCost 352 8 = 93947938068 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part360 : localCost 360 8 = 83768302682 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part368 : localCost 368 8 = 85832044643 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part376 : localCost 376 8 = 114164263514 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part384 : localCost 384 8 = 94277806197 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma part392 : localCost 392 8 = 66829082464 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
lemma costBound : batches 400 ≤ 906500000000000 := by
  rw [show (400:ℕ) = 392+8 by decide,cost_step 392 8, part392]
  rw [show (392:ℕ) = 384+8 by decide,cost_step 384 8, part384]
  rw [show (384:ℕ) = 376+8 by decide,cost_step 376 8, part376]
  rw [show (376:ℕ) = 368+8 by decide,cost_step 368 8, part368]
  rw [show (368:ℕ) = 360+8 by decide,cost_step 360 8, part360]
  rw [show (360:ℕ) = 352+8 by decide,cost_step 352 8, part352]
  rw [show (352:ℕ) = 344+8 by decide,cost_step 344 8, part344]
  rw [show (344:ℕ) = 336+8 by decide,cost_step 336 8, part336]
  rw [show (336:ℕ) = 328+8 by decide,cost_step 328 8, part328]
  rw [show (328:ℕ) = 320+8 by decide,cost_step 320 8, part320]
  rw [show (320:ℕ) = 312+8 by decide,cost_step 312 8, part312]
  rw [show (312:ℕ) = 304+8 by decide,cost_step 304 8, part304]
  rw [show (304:ℕ) = 296+8 by decide,cost_step 296 8, part296]
  rw [show (296:ℕ) = 288+8 by decide,cost_step 288 8, part288]
  rw [show (288:ℕ) = 280+8 by decide,cost_step 280 8, part280]
  rw [show (280:ℕ) = 272+8 by decide,cost_step 272 8, part272]
  rw [show (272:ℕ) = 264+8 by decide,cost_step 264 8, part264]
  rw [show (264:ℕ) = 256+8 by decide,cost_step 256 8, part256]
  rw [show (256:ℕ) = 248+8 by decide,cost_step 248 8, part248]
  rw [show (248:ℕ) = 240+8 by decide,cost_step 240 8, part240]
  rw [show (240:ℕ) = 232+8 by decide,cost_step 232 8, part232]
  rw [show (232:ℕ) = 224+8 by decide,cost_step 224 8, part224]
  rw [show (224:ℕ) = 216+8 by decide,cost_step 216 8, part216]
  rw [show (216:ℕ) = 208+8 by decide,cost_step 208 8, part208]
  rw [show (208:ℕ) = 200+8 by decide,cost_step 200 8, part200]
  rw [show (200:ℕ) = 192+8 by decide,cost_step 192 8, part192]
  rw [show (192:ℕ) = 184+8 by decide,cost_step 184 8, part184]
  rw [show (184:ℕ) = 176+8 by decide,cost_step 176 8, part176]
  rw [show (176:ℕ) = 168+8 by decide,cost_step 168 8, part168]
  rw [show (168:ℕ) = 160+8 by decide,cost_step 160 8, part160]
  rw [show (160:ℕ) = 152+8 by decide,cost_step 152 8, part152]
  rw [show (152:ℕ) = 144+8 by decide,cost_step 144 8, part144]
  rw [show (144:ℕ) = 136+8 by decide,cost_step 136 8, part136]
  rw [show (136:ℕ) = 128+8 by decide,cost_step 128 8, part128]
  rw [show (128:ℕ) = 120+8 by decide,cost_step 120 8, part120]
  rw [show (120:ℕ) = 112+8 by decide,cost_step 112 8, part112]
  rw [show (112:ℕ) = 104+8 by decide,cost_step 104 8, part104]
  rw [show (104:ℕ) = 96+8 by decide,cost_step 96 8, part96]
  rw [show (96:ℕ) = 88+8 by decide,cost_step 88 8, part88]
  rw [show (88:ℕ) = 80+8 by decide,cost_step 80 8, part80]
  rw [show (80:ℕ) = 72+8 by decide,cost_step 72 8, part72]
  rw [show (72:ℕ) = 64+8 by decide,cost_step 64 8, part64]
  rw [show (64:ℕ) = 56+8 by decide,cost_step 56 8, part56]
  rw [show (56:ℕ) = 48+8 by decide,cost_step 48 8, part48]
  rw [show (48:ℕ) = 40+8 by decide,cost_step 40 8, part40]
  rw [show (40:ℕ) = 32+8 by decide,cost_step 32 8, part32]
  rw [show (32:ℕ) = 24+8 by decide,cost_step 24 8, part24]
  rw [show (24:ℕ) = 16+8 by decide,cost_step 16 8, part16]
  rw [show (16:ℕ) = 8+8 by decide,cost_step 8 8, part8]
  rw [show (8:ℕ) = 0+8 by decide,cost_step 0 8, part0]
  decide +kernel

end OMA.Factor195

namespace OMA.Factor195
open Real Finset Chebyshev OMA.Est195
noncomputable section

def T (X j : ℕ) : ℝ :=
  ∑ m ∈ Ioc 0 (X/j), ArithmeticFunction.vonMangoldt m * (wt (X/m) coeff : ℝ)

lemma wt_small {j : ℕ} (hj : j < 12) (L : List Line) (hv : L.all valid = true) :
    wt j L = 0 := by
  induction L with
  | nil => rfl
  | cons v l ih =>
    obtain ⟨i,b,g⟩ := v
    rw [List.all_cons,Bool.and_eq_true] at hv
    have hh := hv.1
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hh
    rw [wt,ih hv.2,Nat.div_eq_of_lt (by omega : j < i)]
    simp

lemma wt_upper (j : ℕ) : (wt j coeff:ℝ) ≤ 215000000000 := by
  have hh := bound_wt j coeff numeric.1
  rw [numeric.2.1, numeric.2.2.2.2.1] at hh
  exact_mod_cast (show wt j coeff ≤ (215000000000:ℤ) by omega)

lemma T_start (X : ℕ) :
    T X 12 = ∑ m ∈ Ioc 0 X, ArithmeticFunction.vonMangoldt m * (wt (X/m) coeff : ℝ) := by
  refine sum_subset (Ioc_subset_Ioc le_rfl (Nat.div_le_self _ _)) ?_
  intro m hm hn
  have hm' := (mem_Ioc.mp hm).1
  have hh : X / 12 < m := lt_of_not_ge (fun h => hn (mem_Ioc.mpr ⟨hm',h⟩))
  have h : X / m < 12 := (Nat.div_lt_iff_lt_mul hm').mpr (by
    rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 12)).mp hh)
  rw [wt_small h _ numeric.1, Int.cast_zero,mul_zero]

lemma T_step (X j : ℕ) (hj : 0 < j) :
    T X j = T X (j+1) + (wt j coeff:ℝ) * (psi ((X:ℝ)/j) - psi ((X:ℝ)/(j+1:ℕ))) := by
  have h : X/(j+1) ≤ X/j := Nat.div_le_div_left (by omega) hj
  unfold T psi
  rw [Nat.floor_div_eq_div,Nat.floor_div_eq_div,
    ← sum_Ioc_consecutive (fun m => ArithmeticFunction.vonMangoldt m * (wt (X/m) coeff : ℝ))
      (Nat.zero_le _) h,← sum_Ioc_consecutive _ (Nat.zero_le _) h,
    add_sub_cancel_left,mul_sum]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hm
  have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
  have hlow : j ≤ X/m := (Nat.le_div_iff_mul_le hm0).mpr (by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hj).mp hr)
  have hhigh : X/m < j+1 := (Nat.div_lt_iff_lt_mul hm0).mpr (by
    rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).mp hl)
  rw [show X/m = j by omega,mul_comm]

lemma T_tail (X j : ℕ) : T X j ≤ 215000000000 * psi ((X:ℝ)/j) := by
  unfold T psi
  rw [Nat.floor_div_eq_div,mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [mul_comm (215000000000:ℝ)]
  exact mul_le_mul_of_nonneg_left (wt_upper _) ArithmeticFunction.vonMangoldt_nonneg

lemma cost_ok (j : ℕ) (hj : 0 < j) :
    ((wt j coeff:ℤ).toNat:ℝ) / (j*((j:ℝ)+1)) ≤ (cost j:ℝ) / 100000000 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h := (Nat.div_lt_iff_lt_mul (show 0 < j*(j+1) by positivity)).mp
    (Nat.lt_succ_self (100000000*(wt j coeff).toNat/(j*(j+1))))
  rw [mul_comm _ (100000000:ℝ)]
  unfold cost
  rw [eval_wt_nat] at h ⊢
  exact_mod_cast h.le

set_option maxHeartbeats 1500000 in
lemma segment {x j : ℕ} (hx : 260000000^25 ≤ x) (hj : 13 ≤ j) :
    T (13*x) j ≤ T (13*x) (j+1) + 2.35*(13*(x:ℝ))*cost j/100000000 + 30*x := by
  let X := 13*x
  let a := (X:ℝ)/(↑(j+1:ℕ):ℝ)
  let b := (X:ℝ)/j
  have hx0 : 0 < x := by omega
  have hj0 : 0 < j := by omega
  have hX : (X:ℝ) = 13*x := by simp [X]
  have hX0 : (0:ℝ) < X := by rw [hX]; positivity
  have ha : 0 < a := by unfold a; positivity
  have hab : a < b := by
    unfold a b
    apply div_lt_div_of_pos_left hX0 (by positivity)
    exact_mod_cast Nat.lt_succ_self j
  have hb : b ≤ 2*x := by
    unfold b
    rw [div_le_iff₀ (by positivity),hX]
    have hh : (13:ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) x)]
  have hs := psi_window (by exact_mod_cast hx) (log_big hx) ha hab hb
  have hw : (wt j coeff:ℝ) ≤ (↑(wt j coeff).toNat:ℝ) := by exact_mod_cast Int.self_le_toNat _
  have hw' : ((wt j coeff).toNat:ℝ) ≤ 215000000000 := by
    have h : wt j coeff ≤ (215000000000:ℤ) := by exact_mod_cast wt_upper j
    exact_mod_cast (show (wt j coeff).toNat ≤ 215000000000 by omega)
  have hei : b-a = 13*(x:ℝ)/(j*((j:ℝ)+1)) := by
    unfold a b
    rw [hX,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [T_step _ _ hj0]
  have h₁ := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (psi_mono hab.le))
  have h₂ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (wt j coeff).toNat)
  rw [hei] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (cost_ok j hj0) (Nat.cast_nonneg (α:=ℝ) x)
  have h₄ := mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg (α:=ℝ) x)
  change T X (j+1) + (wt j coeff:ℝ)*(psi b - psi a) ≤ _
  unfold X at *
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄,Nat.cast_nonneg (α:=ℝ) x]

end
end OMA.Factor195

namespace OMA.Factor195
open Real Finset Chebyshev OMA.Est195
noncomputable section

lemma block_le {x : ℕ} (hx : 260000000^25 ≤ x) (a : ℕ) (ha : 13 ≤ a) (n : ℕ) :
    T (13*x) a ≤ T (13*x) (a+n) + 2.35*(13*(x:ℝ))*batch a n/100000000 + 30*n*x := by
  induction n with
  | zero => simp [batch]
  | succ k ih =>
    have h := segment (j := a+k) hx (by omega)
    rw [batch,Nat.cast_add,Nat.cast_succ,← Nat.add_assoc]
    linarith only [ih,h]

lemma blocks_le {x : ℕ} (hx : 260000000^25 ≤ x) (n : ℕ) :
    T (13*x) 13 ≤ T (13*x) (13+n*250) +
      2.35*(13*(x:ℝ))*batches n/100000000 + 30*n*250*x := by
  induction n with
  | zero => simp [batches]
  | succ k ih =>
    have h := block_le hx (13+k*250) (by omega) 250
    rw [batches,Nat.cast_add,Nat.cast_succ,show 13+(k+1)*250=13+k*250+250 by omega]
    push_cast at h
    linarith only [ih,h]

lemma T_large {x : ℕ} (hx : 260000000^25 ≤ x) :
    T (13*x) 100013 ≤ 40000000*x := by
  have hx' : 260000000^25 ≤ (x:ℝ) := by exact_mod_cast hx
  let y := (↑(13*x:ℕ):ℝ)/(↑(100013:ℕ):ℝ)
  have he : y = 13*(x:ℝ)/100013 := by simp [y]
  have hx0 : (0:ℝ) ≤ x := Nat.cast_nonneg _
  have hy : 0 ≤ y := by rw [he]; positivity
  have hh := root_small hx' hy (by rw [he]; linarith)
  have ht := (theta_le_log4_mul_x hy).trans (mul_le_mul_of_nonneg_right lt_log4.le hy)
  have h : T (13*x) 100013 ≤ 215000000000 * psi y := T_tail _ _
  linarith only [h,he,ht,hh,hx0]

lemma T_thirteen {x : ℕ} (hx : 260000000^25 ≤ x) :
    T (13*x) 13 ≤ 329000000*x := by
  have h := blocks_le hx 400
  norm_num only [Nat.cast_ofNat, show 13+400*250 = (100013:ℕ) by decide] at h
  have hc : (batches 400:ℝ) ≤ 906500000000000 := by exact_mod_cast costBound
  linarith only [h,T_large hx,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) x),
    Nat.cast_nonneg (α:=ℝ) x]

lemma T_lower {x : ℕ} (hx : 260000000^25 ≤ x) :
    761000000*(x:ℝ) ≤ T (13*x) 12 := by
  have ht := log_big hx
  have hx' : 260000000^25 ≤ (x:ℝ) := by exact_mod_cast hx
  have hx0 : (0:ℝ) < x := by linarith
  have hx14 : log ((↑(13*x:ℕ):ℝ)+1) ≤ 2*log x := by
    have h : (↑(13*x:ℕ):ℝ)+1 ≤ (x:ℝ)^2 := by
      push_cast
      nlinarith
    have hh := Real.log_le_log (by positivity) h
    simpa [log_pow] using hh
  have h := weighted_sum (by omega : 700 ≤ 13*x) (by linarith : 1 ≤ log x) hx14 coeff numeric.1
  rw [numeric.2.1,numeric.2.2.2.1,numeric.2.2.1,← T_start] at h
  push_cast at h
  have ht' : (10:ℝ)^15*log x ≤ x := by
    have hh : log x ^ 1 ≤ log x ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
    rw [pow_one] at hh
    have hg := (grow₁ ht).trans (Real.exp_le_exp.mpr (show 1/8*log x ≤ log x by linarith))
    rw [exp_log hx0] at hg
    linarith
  linarith only [h,ht',mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hx0.le,hx0]

set_option maxHeartbeats 1200000 in
theorem lower (x : ℕ) (hx : 260000000^25 ≤ x) :
    (x:ℝ)/24 < (↑((Ioc x ⌊13*(x:ℝ)/12⌋₊).filter Nat.Prime).card:ℝ) * log x := by
  have hx' : 260000000^25 ≤ (x:ℝ) := by exact_mod_cast hx
  have hx0 : (0:ℝ) < x := by linarith
  have he := T_step (13*x) 12 (by decide)
  rw [numeric.2.2.2.2.2] at he
  push_cast at he
  rw [show 13*(x:ℝ)/13 = x by ring] at he
  have ht := theta_window (x:=(x:ℝ)) (b:=13*x/12) (by linarith) (log_big hx)
    hx0 (by linarith) (by linarith)
  rw [Nat.floor_natCast] at ht
  have hr := root_small (y:=13*x/12) hx' (by positivity) (by linarith)
  linarith only [he,ht,hr,T_lower hx,T_thirteen hx,hx0,theta_le_psi x]

end
end OMA.Factor195

theorem OMA.solution : OMA.R_OeisA195441_conjecture_R4.H4 := OMA.Factor195.lower
