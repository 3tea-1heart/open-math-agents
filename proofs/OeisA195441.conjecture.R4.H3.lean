import OMAReductions.R_OeisA195441_conjecture_R4
import Mathlib

/-!
Selberg 筛改编自 AxiomMath/PrimeNumberTheoremAnd 的 Mathlib/NumberTheory/Sieve
及 BrunTitchmarsh，Apache-2.0。已展开局部记号并适配当前 Mathlib 版本。
-/

/-
Kusmin–Landau 和 van der Corput 估计改编自
ChironTheCentaur/rh-lab-powerful-numbers 的 LeanClassics，Apache-2.0。
将平方根右侧的区间分成一百段，使用 Fejér 核对每段内商的小数部分作上界估计。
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


/-
# Van der Corput estimates, rung V1: the Kusmin–Landau first-derivative test

`e x = exp(2πix)`.

`kusmin_landau_discrete`: let `x : ℕ → ℝ` have differences `δₙ = x(n+1) − x(n)` that are nondecreasing
and lie in `[k + λ, k + 1 − λ]` for one integer `k` and `0 < λ ≤ 1/2`, for every `n + 1 < N`. Then
`‖∑_{n<N} e(x n)‖ ≤ cot(πλ/2)`.

`kusmin_landau`: let `f` be differentiable with derivative `f'` on `[m, m + N − 1]` (`m : ℤ`), `f'` monotone
(nondecreasing or nonincreasing) there and `k + λ ≤ f' ≤ k + 1 − λ` there. Then
`‖∑_{n<N} e(f(m + n))‖ ≤ cot(πλ/2)`, and `kusmin_landau_inv` gives `≤ 1/λ`.

This is Graham–Kolesnik, *Van der Corput's method of exponential sums*, Theorem 2.1 (there `‖f'‖ ≥ λ` with
`f'` monotone; for a derivative that never reaches a near-integer value the two hypotheses are the same, since
`f'` has the intermediate value property), with Kusmin's and Landau's constant `cot(πλ/2)`. Only the integers
of the closed interval on which the hypotheses hold are summed.

Proof (Kusmin–Landau). Subtract `k n` from `x n` (it does not change `e(x n)`), so `λ ≤ δₙ ≤ 1 − λ`. With
`zₙ = e(xₙ)` and `cₙ = −1/2 − (i/2) cot(πδₙ)` one has `cₙ (e(δₙ) − 1) = 1`, so `zₙ = cₙ (zₙ₊₁ − zₙ)`.
Abel summation gives `∑_{n ≤ L+1} zₙ = (1 + c_L) z_{L+1} − c₀ z₀ + ∑_{n<L} (cₙ − cₙ₊₁) zₙ₊₁`. Here
`‖c₀‖, ‖1 + c_L‖ ≤ 1/(2 sin πλ)`, and `cₙ − cₙ₊₁ = (i/2)(cot πδₙ₊₁ − cot πδₙ)` telescopes because `cot` is
decreasing on `(0, π)`, to at most `cot πλ`. The total is `1/sin πλ + cot πλ = cot(πλ/2)`.
-/

namespace LeanClassics.VanDerCorput

open Real Finset

/-- `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  exact Complex.norm_exp_ofReal_mul_I _

theorem e_eq (x : ℝ) : e x = (Real.cos (2 * π * x) : ℂ) + (Real.sin (2 * π * x) : ℂ) * Complex.I := by
  unfold e
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem e_intCast_mul (k : ℤ) (n : ℕ) : e ((k : ℝ) * n) = 1 := by
  unfold e
  have : (((2 * π * ((k : ℝ) * n) : ℝ) : ℂ) * Complex.I) = ((k * n : ℤ) : ℂ) * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem e_neg (x : ℝ) : e (-x) = (starRingEnd ℂ) (e x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- `cot` is nonincreasing on `(0, π)`: for `0 < πa ≤ πb < π`, `cot πb ≤ cot πa` (as `cos/sin`). -/
theorem cot_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    Real.cos (π * b) / Real.sin (π * b) ≤ Real.cos (π * a) / Real.sin (π * a) := by
  have hsa : 0 < Real.sin (π * a) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsb : 0 < Real.sin (π * b) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [div_le_div_iff₀ hsb hsa]
  have h := Real.sin_sub (π * b) (π * a)
  have hnn : 0 ≤ Real.sin (π * b - π * a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  linarith

/-- On `[λ, 1 − λ]`, `sin(πδ) ≥ sin(πλ)`. -/
theorem sin_ge {lam δ : ℝ} (h1 : lam ≤ δ) (h2 : δ ≤ 1 - lam) (hlam : 0 < lam) :
    Real.sin (π * lam) ≤ Real.sin (π * δ) := by
  rcases le_total δ (1 / 2) with hd | hd
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  · have : Real.sin (π * δ) = Real.sin (π * (1 - δ)) := by
      rw [show π * (1 - δ) = π - π * δ by ring, Real.sin_pi_sub]
    rw [this]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

/-- The Kusmin–Landau coefficient `c(δ) = −1/2 − (i/2) cot(πδ)`. -/
noncomputable def cKL (δ : ℝ) : ℂ :=
  -1 / 2 - Complex.I / 2 * ((Real.cos (π * δ) / Real.sin (π * δ) : ℝ) : ℂ)

theorem cKL_mul (δ : ℝ) (h : Real.sin (π * δ) ≠ 0) : cKL δ * (e δ - 1) = 1 := by
  have h2 : 2 * π * δ = 2 * (π * δ) := by ring
  rw [e_eq, h2, Real.cos_two_mul, Real.sin_two_mul]
  unfold cKL
  have hpy := Real.sin_sq_add_cos_sq (π * δ)
  have hgs : Real.cos (π * δ) / Real.sin (π * δ) * Real.sin (π * δ) = Real.cos (π * δ) := by
    field_simp
  generalize Real.cos (π * δ) / Real.sin (π * δ) = g at *
  generalize hq : Real.cos (π * δ) ^ 2 = q at *
  generalize Real.sin (π * δ) = s at *
  generalize Real.cos (π * δ) = co at *
  apply Complex.ext
  · simp
    linear_combination co * hgs + hq
  · simp
    linear_combination s * hgs - g * hpy

theorem norm_cKL_aux (s co g : ℝ) (hs : 0 < s) (hpy : s ^ 2 + co ^ 2 = 1) (hg : g = co / s) :
    ‖(-1 / 2 - Complex.I / 2 * (g : ℂ) : ℂ)‖ = 1 / (2 * s) ∧
      ‖(1 + (-1 / 2 - Complex.I / 2 * (g : ℂ)) : ℂ)‖ = 1 / (2 * s) := by
  have hr : 0 ≤ 1 / (2 * s) := by positivity
  constructor
  · rw [← sq_eq_sq₀ (norm_nonneg _) hr, Complex.sq_norm, Complex.normSq_apply]
    simp
    rw [hg]
    field_simp
    linear_combination hpy
  · rw [← sq_eq_sq₀ (norm_nonneg _) hr, Complex.sq_norm, Complex.normSq_apply]
    simp
    rw [hg]
    field_simp
    linear_combination hpy

theorem norm_cKL (δ : ℝ) (h : 0 < Real.sin (π * δ)) : ‖cKL δ‖ = 1 / (2 * Real.sin (π * δ)) :=
  (norm_cKL_aux _ (Real.cos (π * δ)) _ h (Real.sin_sq_add_cos_sq _) rfl).1

theorem norm_one_add_cKL (δ : ℝ) (h : 0 < Real.sin (π * δ)) :
    ‖1 + cKL δ‖ = 1 / (2 * Real.sin (π * δ)) :=
  (norm_cKL_aux _ (Real.cos (π * δ)) _ h (Real.sin_sq_add_cos_sq _) rfl).2

theorem norm_cKL_sub (a b : ℝ) :
    ‖cKL a - cKL b‖ =
      |Real.cos (π * b) / Real.sin (π * b) - Real.cos (π * a) / Real.sin (π * a)| / 2 := by
  unfold cKL
  have : (-1 / 2 - Complex.I / 2 * ((Real.cos (π * a) / Real.sin (π * a) : ℝ) : ℂ)) -
      (-1 / 2 - Complex.I / 2 * ((Real.cos (π * b) / Real.sin (π * b) : ℝ) : ℂ)) =
      ((((Real.cos (π * b) / Real.sin (π * b) - Real.cos (π * a) / Real.sin (π * a)) / 2 : ℝ) : ℂ)) *
        Complex.I := by
    push_cast
    ring
  rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_two]

/-- Abel summation for `zₙ = cₙ (zₙ₊₁ − zₙ)`, `n < L + 1`. -/
theorem abel (z c : ℕ → ℂ) (L : ℕ) (hz : ∀ n, n < L + 1 → z n = c n * (z (n + 1) - z n)) :
    ∑ n ∈ range (L + 2), z n =
      (1 + c L) * z (L + 1) - c 0 * z 0 + ∑ n ∈ range L, (c n - c (n + 1)) * z (n + 1) := by
  have key : ∀ m, m < L + 1 → ∑ n ∈ range (m + 1), z n =
      c m * z (m + 1) - c 0 * z 0 + ∑ n ∈ range m, (c n - c (n + 1)) * z (n + 1) := by
    intro m
    induction m with
    | zero =>
      intro h
      simp only [zero_add, range_one, sum_singleton, range_zero, sum_empty, add_zero]
      have := hz 0 h
      linear_combination this
    | succ m ih =>
      intro h
      rw [sum_range_succ, ih (by omega), sum_range_succ]
      have := hz (m + 1) h
      linear_combination this
  rw [sum_range_succ, key L (by omega)]
  ring

/-- The constant: `(1 + cos πλ)/sin πλ = cot(πλ/2)`. -/
theorem cot_half (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1 / 2) :
    Real.cot (π * lam / 2) = (1 + Real.cos (π * lam)) / Real.sin (π * lam) := by
  have hu : π * lam = 2 * (π * lam / 2) := by ring
  have hs : 0 < Real.sin (π * lam / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hc : 0 < Real.cos (π * lam / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [Real.cot_eq_cos_div_sin, hu, Real.cos_two_mul, Real.sin_two_mul]
  field_simp
  ring

/-- **Kusmin–Landau, discrete form.** Nondecreasing differences in `[k + λ, k + 1 − λ]` give
`‖∑_{n<N} e(xₙ)‖ ≤ cot(πλ/2)`. -/
theorem kusmin_landau_discrete (x : ℕ → ℝ) (N : ℕ) (k : ℤ) (lam : ℝ) (hlam : 0 < lam)
    (hlam' : lam ≤ 1 / 2)
    (hδ : ∀ n, n + 1 < N → (k : ℝ) + lam ≤ x (n + 1) - x n ∧ x (n + 1) - x n ≤ k + 1 - lam)
    (hmono : ∀ n, n + 2 < N → x (n + 1) - x n ≤ x (n + 2) - x (n + 1)) :
    ‖∑ n ∈ range N, e (x n)‖ ≤ Real.cot (π * lam / 2) := by
  rw [cot_half lam hlam hlam']
  have hsl : 0 < Real.sin (π * lam) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hcl : 0 ≤ Real.cos (π * lam) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  -- shift by `k n`
  set y : ℕ → ℝ := fun n => x n - k * n with hy
  have hey : ∀ n, e (x n) = e (y n) := by
    intro n
    have : x n = y n + k * n := by simp [hy]
    rw [this, e_add, e_intCast_mul, mul_one]
  simp_rw [hey]
  set d : ℕ → ℝ := fun n => y (n + 1) - y n with hd
  have hd' : ∀ n, d n = x (n + 1) - x n - k := by
    intro n; simp only [hd, hy]; push_cast; ring
  match N with
  | 0 => simp; positivity
  | 1 =>
    simp only [range_one, sum_singleton, norm_e]
    rw [le_div_iff₀ hsl]
    nlinarith [Real.sin_le_one (π * lam)]
  | L + 2 =>
    have hdI : ∀ n, n < L + 1 → lam ≤ d n ∧ d n ≤ 1 - lam := by
      intro n hn
      obtain ⟨h1, h2⟩ := hδ n (by omega)
      rw [hd' n]; constructor <;> linarith
    have hsin : ∀ n, n < L + 1 → Real.sin (π * lam) ≤ Real.sin (π * d n) := by
      intro n hn
      exact sin_ge (hdI n hn).1 (hdI n hn).2 hlam
    set g : ℕ → ℝ := fun n => Real.cos (π * d n) / Real.sin (π * d n) with hg
    have hgG : ∀ n, n < L + 1 → g n ≤ Real.cos (π * lam) / Real.sin (π * lam) ∧
        -(Real.cos (π * lam) / Real.sin (π * lam)) ≤ g n := by
      intro n hn
      obtain ⟨h1, h2⟩ := hdI n hn
      constructor
      · exact cot_anti hlam h1 (by linarith)
      · have := cot_anti (a := d n) (b := 1 - lam) (by linarith) h2 (by linarith)
        have e1 : Real.cos (π * (1 - lam)) = -Real.cos (π * lam) := by
          rw [show π * (1 - lam) = π - π * lam by ring, Real.cos_pi_sub]
        have e2 : Real.sin (π * (1 - lam)) = Real.sin (π * lam) := by
          rw [show π * (1 - lam) = π - π * lam by ring, Real.sin_pi_sub]
        rw [e1, e2, neg_div] at this
        exact this
    have hganti : ∀ n, n < L → g (n + 1) ≤ g n := by
      intro n hn
      have hm := hmono n (by omega)
      have h1 := hdI n (by omega)
      have h2 := hdI (n + 1) (by omega)
      have : d n ≤ d (n + 1) := by
        rw [hd' n, hd' (n + 1)]; linarith
      exact cot_anti (by linarith [h1.1]) this (by linarith [h2.2])
    set c : ℕ → ℂ := fun n => cKL (d n) with hc
    have hz : ∀ n, n < L + 1 → e (y n) = c n * (e (y (n + 1)) - e (y n)) := by
      intro n hn
      have hyn : y (n + 1) = y n + d n := by simp only [hd]; ring
      rw [hyn, e_add]
      have := cKL_mul (d n) (ne_of_gt (lt_of_lt_of_le hsl (hsin n hn)))
      simp only [hc]
      linear_combination (-(e (y n))) * this
    rw [abel (fun n => e (y n)) c L hz]
    have hc0 : ‖c 0‖ ≤ 1 / (2 * Real.sin (π * lam)) := by
      simp only [hc]
      rw [norm_cKL _ (lt_of_lt_of_le hsl (hsin 0 (by omega)))]
      gcongr
      exact hsin 0 (by omega)
    have hcL : ‖1 + c L‖ ≤ 1 / (2 * Real.sin (π * lam)) := by
      simp only [hc]
      rw [norm_one_add_cKL _ (lt_of_lt_of_le hsl (hsin L (by omega)))]
      gcongr
      exact hsin L (by omega)
    have hmid : ∑ n ∈ range L, ‖(c n - c (n + 1)) * e (y (n + 1))‖ = (g 0 - g L) / 2 := by
      have : ∀ n ∈ range L, ‖(c n - c (n + 1)) * e (y (n + 1))‖ = (g n - g (n + 1)) / 2 := by
        intro n hn
        rw [mem_range] at hn
        rw [norm_mul, norm_e, mul_one]
        simp only [hc]
        rw [norm_cKL_sub]
        have := hganti n hn
        simp only [hg] at this
        rw [abs_of_nonpos (by linarith)]
        simp only [hg]
        ring
      rw [sum_congr rfl this, ← sum_div, sum_range_sub' g L]
    have hg0 := (hgG 0 (by omega)).1
    have hgL := (hgG L (by omega)).2
    calc ‖(1 + c L) * e (y (L + 1)) - c 0 * e (y 0) +
          ∑ n ∈ range L, (c n - c (n + 1)) * e (y (n + 1))‖
        ≤ ‖(1 + c L) * e (y (L + 1))‖ + ‖c 0 * e (y 0)‖ +
          ∑ n ∈ range L, ‖(c n - c (n + 1)) * e (y (n + 1))‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          · exact norm_sub_le _ _
          · exact norm_sum_le _ _
      _ = ‖1 + c L‖ + ‖c 0‖ + (g 0 - g L) / 2 := by
          rw [hmid, norm_mul, norm_mul, norm_e, norm_e, mul_one, mul_one]
      _ ≤ 1 / (2 * Real.sin (π * lam)) + 1 / (2 * Real.sin (π * lam)) +
          Real.cos (π * lam) / Real.sin (π * lam) := by
          linarith
      _ = (1 + Real.cos (π * lam)) / Real.sin (π * lam) := by
          field_simp
          ring

/-- **Kusmin–Landau, nondecreasing `f'`.** -/
theorem kusmin_landau_mono (f f' : ℝ → ℝ) (m : ℤ) (N : ℕ) (k : ℤ) (lam : ℝ) (hlam : 0 < lam)
    (hlam' : lam ≤ 1 / 2)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hmono : MonotoneOn f' (Set.Icc (m : ℝ) (m + N - 1)))
    (hk : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), (k : ℝ) + lam ≤ f' t ∧ f' t ≤ k + 1 - lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ Real.cot (π * lam / 2) := by
  -- the mean value theorem on `[m + n, m + n + 1]`
  have mvt : ∀ n : ℕ, n + 1 < N → ∃ ξ ∈ Set.Icc ((m : ℝ) + n) (m + n + 1),
      ξ ∈ Set.Icc (m : ℝ) (m + N - 1) ∧ f (m + (n + 1 : ℕ)) - f (m + n) = f' ξ := by
    intro n hn
    have hN : ((n : ℝ) + 1 + 1) ≤ N := by exact_mod_cast hn
    have hsub : Set.Icc ((m : ℝ) + n) (m + n + 1) ⊆ Set.Icc (m : ℝ) (m + N - 1) := by
      intro t ht
      exact ⟨by linarith [ht.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)], by linarith [ht.2]⟩
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f f' (show (m : ℝ) + n < m + n + 1 by linarith)
      (fun t ht => (hf t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hf t (hsub (Set.Ioo_subset_Icc_self ht)))
    refine ⟨ξ, Set.Ioo_subset_Icc_self hξ, hsub (Set.Ioo_subset_Icc_self hξ), ?_⟩
    rw [hξe]
    push_cast
    ring_nf
  apply kusmin_landau_discrete (fun n => f (m + n)) N k lam hlam hlam'
  · intro n hn
    obtain ⟨ξ, -, hξ, he⟩ := mvt n hn
    rw [he]
    exact hk ξ hξ
  · intro n hn
    obtain ⟨ξ₁, hξ₁, hξ₁', he₁⟩ := mvt n (by omega)
    obtain ⟨ξ₂, hξ₂, hξ₂', he₂⟩ := mvt (n + 1) hn
    rw [he₁, show n + 2 = (n + 1) + 1 by ring, he₂]
    apply hmono hξ₁' hξ₂'
    have := hξ₁.2
    have := hξ₂.1
    push_cast at *
    linarith

/-- **Kusmin–Landau** (Graham–Kolesnik Theorem 2.1, with the constant `cot(πλ/2)`). If `f' = f′` on
`[m, m + N − 1]`, `f'` is monotone there and `k + λ ≤ f' ≤ k + 1 − λ` there (`k ∈ ℤ`, `0 < λ ≤ 1/2`), then
`‖∑_{n<N} e(f(m + n))‖ ≤ cot(πλ/2)`. -/
theorem kusmin_landau (f f' : ℝ → ℝ) (m : ℤ) (N : ℕ) (k : ℤ) (lam : ℝ) (hlam : 0 < lam)
    (hlam' : lam ≤ 1 / 2)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hmono : MonotoneOn f' (Set.Icc (m : ℝ) (m + N - 1)) ∨
      AntitoneOn f' (Set.Icc (m : ℝ) (m + N - 1)))
    (hk : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), (k : ℝ) + lam ≤ f' t ∧ f' t ≤ k + 1 - lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ Real.cot (π * lam / 2) := by
  rcases hmono with hmono | hanti
  · exact kusmin_landau_mono f f' m N k lam hlam hlam' hf hmono hk
  · have h := kusmin_landau_mono (fun t => -f t) (fun t => -f' t) m N (-k - 1) lam hlam hlam'
      (fun t ht => (hf t ht).neg) (fun a ha b hb hab => neg_le_neg (hanti ha hb hab))
      (fun t ht => by
        obtain ⟨h1, h2⟩ := hk t ht
        push_cast
        constructor <;> linarith)
    simp_rw [e_neg, ← map_sum, Complex.norm_conj] at h
    exact h

/-- **Kusmin–Landau, `≪ 1/λ` form**: under the hypotheses of `kusmin_landau`,
`‖∑_{n<N} e(f(m + n))‖ ≤ 1/λ`. -/
theorem kusmin_landau_inv (f f' : ℝ → ℝ) (m : ℤ) (N : ℕ) (k : ℤ) (lam : ℝ) (hlam : 0 < lam)
    (hlam' : lam ≤ 1 / 2)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hmono : MonotoneOn f' (Set.Icc (m : ℝ) (m + N - 1)) ∨
      AntitoneOn f' (Set.Icc (m : ℝ) (m + N - 1)))
    (hk : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), (k : ℝ) + lam ≤ f' t ∧ f' t ≤ k + 1 - lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ 1 / lam := by
  refine (kusmin_landau f f' m N k lam hlam hlam' hf hmono hk).trans ?_
  rw [cot_half lam hlam hlam']
  have hsl : 2 * lam ≤ Real.sin (π * lam) := by
    have := Real.mul_le_sin (x := π * lam) (by positivity) (by nlinarith [Real.pi_pos])
    rw [show 2 / π * (π * lam) = 2 * lam by field_simp] at this
    exact this
  have hc : Real.cos (π * lam) ≤ 1 := Real.cos_le_one _
  rw [div_le_div_iff₀ (by linarith) hlam]
  nlinarith

/-- The hypotheses of `kusmin_landau` are met, and its bound attained, by `f(t) = t/2` (`λ = 1/2`, where
`cot(π/4) = 1` and the one-term sum has norm `1`): `‖∑_{n<N} e(n/2)‖ ≤ 1`. -/
theorem sum_e_half_le (N : ℕ) : ‖∑ n ∈ range N, e ((n : ℝ) / 2)‖ ≤ 1 := by
  have h := kusmin_landau (fun t => t / 2) (fun _ => 1 / 2) 0 N 0 (1 / 2) (by norm_num) le_rfl
    (fun t _ => by simpa using (hasDerivAt_id t).div_const 2)
    (Or.inl fun _ _ _ _ _ => le_rfl) (fun _ _ => by norm_num)
  have hc : Real.cot (π * (1 / 2) / 2) = 1 := by
    rw [show π * (1 / 2) / 2 = π / 4 by ring, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four, div_self (by positivity)]
  rw [hc] at h
  simpa using h

end LeanClassics.VanDerCorput



/-
# Van der Corput estimates, rung V2: the second-derivative test

`van_der_corput_second`: let `f` have derivative `f'` and `f'` have derivative `f''` on `[m, m + N − 1]`
(`m : ℤ`), with `λ ≤ f'' ≤ αλ` there and `λ > 0`. Then
`‖∑_{n<N} e(f(m + n))‖ ≤ 4 α N √λ + 7/√λ`.

`van_der_corput_second_delta` is the form with a free cut-off `0 < δ ≤ 1/2`: for `N ≥ 1`,
`‖∑_{n<N} e(f(m + n))‖ ≤ (αλ(N − 1) + 2) · (2δ/λ + 1 + 1/δ)`.

This is Graham–Kolesnik, *Van der Corput's method of exponential sums*, Theorem 2.2
(`∑ e(f(n)) ≪ α (b − a) λ^{1/2} + λ^{−1/2}`), with explicit constants.

Proof. Put `w = f' + δ` and cut `[m, m + N − 1]` into maximal blocks of integers on which `⌊w⌋` is a
constant `j`; there are at most `⌊w(end)⌋ − ⌊w(m)⌋ + 1 ≤ αλ(N − 1) + 2` of them. Inside a block `f'` rises
through `[j − δ, j + 1 − δ)`. Its first part, where `f' < j + δ`, has fewer than `2δ/λ + 1` points (`f'` grows
by at least `λ` per step and the part spans less than `2δ`), and is bounded trivially. On the rest
`j + δ ≤ f' ≤ j + 1 − δ` on the whole real interval (since `f'` is monotone), so Kusmin–Landau
(`kusmin_landau_inv`) bounds it by `1/δ`. Taking `δ = √λ` (when `λ ≤ 1/4`; otherwise the trivial bound `N`
already suffices, as `α ≥ 1`) gives the stated form.
-/

namespace LeanClassics.VanDerCorput

open Real Finset

/-- The trivial bound `‖∑_{n<N} e(xₙ)‖ ≤ N`. -/
theorem norm_sum_e_le (x : ℕ → ℝ) (N : ℕ) : ‖∑ n ∈ range N, e (x n)‖ ≤ N := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_e]

/-- Splitting `∑_{n<N} g(m + n)` at `r ≤ N`. -/
theorem sum_split (g : ℝ → ℂ) (m : ℤ) (N r : ℕ) (hr : r ≤ N) :
    ∑ n ∈ range N, g (m + n) =
      ∑ n ∈ range r, g (m + n) + ∑ n ∈ range (N - r), g (((m + r : ℤ) : ℝ) + n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_sub_cancel_left, sum_range_add]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  congr 1
  push_cast
  ring

/-- A sub-block `[m + s, m + s + q − 1]` of `[m, m + N − 1]` when `s + q ≤ N`. -/
theorem Icc_sub (m : ℤ) (N s q : ℕ) (h : s + q ≤ N) :
    Set.Icc ((m + s : ℤ) : ℝ) ((m + s : ℤ) + (q : ℝ) - 1) ⊆ Set.Icc (m : ℝ) (m + N - 1) := by
  intro t ⟨h1, h2⟩
  have hsq : (s : ℝ) + q ≤ N := by exact_mod_cast h
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  push_cast at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- The mean value theorem for `f'`: `a ≤ f'' ≤ b` on `I = [m, m + N − 1]` gives
`a (t − s) ≤ f' t − f' s ≤ b (t − s)` for `s ≤ t` in `I`. -/
theorem mvt_bounds (f' f'' : ℝ → ℝ) (lo hi : ℝ) (a b : ℝ)
    (hf' : ∀ t ∈ Set.Icc lo hi, HasDerivAt f' (f'' t) t)
    (ha : ∀ t ∈ Set.Icc lo hi, a ≤ f'' t) (hb : ∀ t ∈ Set.Icc lo hi, f'' t ≤ b)
    (s t : ℝ) (hs : s ∈ Set.Icc lo hi) (ht : t ∈ Set.Icc lo hi) (hst : s ≤ t) :
    a * (t - s) ≤ f' t - f' s ∧ f' t - f' s ≤ b * (t - s) := by
  rcases hst.eq_or_lt with h | h
  · subst h; simp
  have hsub : Set.Icc s t ⊆ Set.Icc lo hi := Set.Icc_subset_Icc hs.1 ht.2
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f' f'' h
    (fun x hx => (hf' x (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx => hf' x (hsub (Set.Ioo_subset_Icc_self hx)))
  have hξI := hsub (Set.Ioo_subset_Icc_self hξ)
  have hpos : 0 < t - s := by linarith
  have key : f' t - f' s = f'' ξ * (t - s) := by
    rw [hξe]; field_simp
  rw [key]
  exact ⟨mul_le_mul_of_nonneg_right (ha ξ hξI) hpos.le,
    mul_le_mul_of_nonneg_right (hb ξ hξI) hpos.le⟩

/-- One block. With `j = ⌊f'(m) + δ⌋` there is `1 ≤ r ≤ N` such that the first `r` terms have
`‖∑_{n<r} e(f(m + n))‖ ≤ 2δ/λ + 1 + 1/δ`, and if `r < N` then `f'(m + r) + δ ≥ j + 1`. -/
theorem block (f f' : ℝ → ℝ) (lam δ : ℝ) (hlam : 0 < lam) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (m : ℤ) (N : ℕ) (hN : 1 ≤ N)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hg : ∀ s ∈ Set.Icc (m : ℝ) (m + N - 1), ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), s ≤ t →
      lam * (t - s) ≤ f' t - f' s) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ N ∧
      (r < N → (⌊f' m + δ⌋ : ℝ) + 1 ≤ f' (m + r) + δ) ∧
      ‖∑ n ∈ range r, e (f (m + n))‖ ≤ 2 * δ / lam + 1 + 1 / δ := by
  classical
  set j : ℤ := ⌊f' m + δ⌋ with hj
  have hj1 : (j : ℝ) ≤ f' m + δ := Int.floor_le _
  have hj2 : f' m + δ < j + 1 := Int.lt_floor_add_one _
  have hmem : ∀ n : ℕ, n < N → ((m : ℝ) + n) ∈ Set.Icc (m : ℝ) (m + N - 1) := by
    intro n hn
    have : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
    exact ⟨by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], by linarith⟩
  have hmono : ∀ s ∈ Set.Icc (m : ℝ) (m + N - 1), ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), s ≤ t →
      f' s ≤ f' t := by
    intro s hs t ht hst
    have := hg s hs t ht hst
    nlinarith
  -- the block end `r`
  obtain ⟨r, hrN, hrspec, hrmin⟩ : ∃ r : ℕ, r ≤ N ∧ (r = N ∨ (j : ℝ) + 1 ≤ f' (m + r) + δ) ∧
      ∀ n < r, f' (m + n) + δ < j + 1 := by
    have hex : ∃ n : ℕ, n = N ∨ (j : ℝ) + 1 ≤ f' (m + n) + δ := ⟨N, Or.inl rfl⟩
    refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl rfl), Nat.find_spec hex, fun n hn => ?_⟩
    have := Nat.find_min hex hn
    push Not at this
    exact this.2
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      rcases hrspec with h | h
      · omega
      · simp at h; linarith
    · exact h
  -- the end `s` of the near-integer part
  obtain ⟨s, hsr, hsspec, hsmin⟩ : ∃ s : ℕ, s ≤ r ∧ (s = r ∨ (j : ℝ) + δ ≤ f' (m + s)) ∧
      ∀ n < s, f' (m + n) < j + δ := by
    have hex : ∃ n : ℕ, n = r ∨ (j : ℝ) + δ ≤ f' (m + n) := ⟨r, Or.inl rfl⟩
    refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl rfl), Nat.find_spec hex, fun n hn => ?_⟩
    have := Nat.find_min hex hn
    push Not at this
    exact this.2
  refine ⟨r, hr1, hrN, fun h => (hrspec.resolve_left (by omega)), ?_⟩
  rw [sum_split (fun x => e (f x)) m r s hsr]
  refine (norm_add_le _ _).trans ?_
  have hpart1 : ‖∑ n ∈ range s, e (f (m + n))‖ ≤ 2 * δ / lam + 1 := by
    refine (norm_sum_e_le (fun n => f (m + n)) s).trans ?_
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp; positivity
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have h1 := hsmin s' (by omega)
    have h2 := hg m (by simpa using hmem 0 (by omega)) (m + s') (hmem s' (by omega))
      (by linarith [(Nat.cast_nonneg s' : (0 : ℝ) ≤ s')])
    have hlt : lam * s' < 2 * δ := by
      have : (m : ℝ) + s' - m = s' := by ring
      rw [this] at h2
      linarith
    have : (s' : ℝ) ≤ 2 * δ / lam := by
      rw [le_div_iff₀ hlam]; linarith
    push_cast
    linarith
  have hpart2 : ‖∑ n ∈ range (r - s), e (f (((m + s : ℤ) : ℝ) + n))‖ ≤ 1 / δ := by
    rcases hsr.eq_or_lt with h | h
    · rw [h, Nat.sub_self]; simp; positivity
    have hsub := Icc_sub m N s (r - s) (by omega)
    have hcast : ((m + s : ℤ) : ℝ) + ((r - s : ℕ) : ℝ) - 1 = m + ((r - 1 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hsr, Nat.cast_sub hr1]
      ring
    have hlast := hrmin (r - 1) (by omega)
    have hfirst : (j : ℝ) + δ ≤ f' (m + s) := hsspec.resolve_left (by omega)
    refine kusmin_landau_inv f f' (m + s) (r - s) j δ hδ hδ' (fun t ht => hf t (hsub ht))
      (Or.inl fun a ha b hb hab => hmono a (hsub ha) b (hsub hb) hab) ?_
    intro t ht
    have htI := hsub ht
    constructor
    · have hsI := hmem s (by omega)
      have := hmono (m + s) hsI t htI (by have := ht.1; push_cast at this; linarith)
      linarith
    · have hlI := hmem (r - 1) (by omega)
      have := hmono t htI (m + ((r - 1 : ℕ) : ℝ)) hlI (by rw [← hcast]; exact ht.2)
      linarith
  linarith

/-- The block decomposition, by induction on the number `K` of integers crossed by `f' + δ`. -/
theorem blocks (f f' : ℝ → ℝ) (lam δ : ℝ) (hlam : 0 < lam) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (K : ℕ) :
    ∀ (m : ℤ) (N : ℕ), 1 ≤ N →
      (∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t) →
      (∀ s ∈ Set.Icc (m : ℝ) (m + N - 1), ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), s ≤ t →
        lam * (t - s) ≤ f' t - f' s) →
      ⌊f' (m + N - 1) + δ⌋ ≤ ⌊f' m + δ⌋ + K →
      ‖∑ n ∈ range N, e (f (m + n))‖ ≤ (K + 1) * (2 * δ / lam + 1 + 1 / δ) := by
  have hC : 0 ≤ 2 * δ / lam + 1 + 1 / δ := by positivity
  induction K with
  | zero =>
    intro m N hN hf hg hK
    obtain ⟨r, hr1, hrN, hrnext, hr⟩ := block f f' lam δ hlam hδ hδ' m N hN hf hg
    rcases hrN.eq_or_lt with h | h
    · subst h; simpa using hr
    · exfalso
      have h1 := hrnext h
      have hrI : ((m : ℝ) + r) ∈ Set.Icc (m : ℝ) (m + N - 1) := by
        have : (r : ℝ) + 1 ≤ N := by exact_mod_cast h
        exact ⟨by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)], by linarith⟩
      have hNI : ((m : ℝ) + N - 1) ∈ Set.Icc (m : ℝ) (m + N - 1) := ⟨hrI.1.trans hrI.2, le_rfl⟩
      have h2 := hg _ hrI _ hNI hrI.2
      have h2' : 0 ≤ lam * ((m : ℝ) + N - 1 - (m + r)) := mul_nonneg hlam.le (by linarith [hrI.2])
      have h3 : (⌊f' m + δ⌋ : ℝ) + 1 ≤ f' (m + N - 1) + δ := by linarith
      have h4 : ⌊f' m + δ⌋ + 1 ≤ ⌊f' (m + N - 1) + δ⌋ := by
        rw [Int.le_floor]; push_cast; exact h3
      push_cast at hK
      omega
  | succ K ih =>
    intro m N hN hf hg hK
    obtain ⟨r, hr1, hrN, hrnext, hr⟩ := block f f' lam δ hlam hδ hδ' m N hN hf hg
    rcases hrN.eq_or_lt with h | h
    · subst h
      refine hr.trans ?_
      have : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
      nlinarith
    rw [sum_split (fun x => e (f x)) m N r hrN]
    refine (norm_add_le _ _).trans ?_
    have hsub := Icc_sub m N r (N - r) (by omega)
    have hend : ((m + r : ℤ) : ℝ) + ((N - r : ℕ) : ℝ) - 1 = m + N - 1 := by
      push_cast [Nat.cast_sub hrN]
      ring
    have hstart : ((m + r : ℤ) : ℝ) = m + r := by push_cast; ring
    have h1 := hrnext h
    have hfl : ⌊f' m + δ⌋ + 1 ≤ ⌊f' ((m + r : ℤ) : ℝ) + δ⌋ := by
      rw [Int.le_floor, hstart]; push_cast; exact h1
    have hrest := ih (m + r) (N - r) (by omega) (fun t ht => hf t (hsub ht))
      (fun s hs t ht hst => hg s (hsub hs) t (hsub ht) hst)
      (by rw [hend]; push_cast at hK; omega)
    have hrest' : ‖∑ n ∈ range (N - r), e (f (((m + r : ℤ) : ℝ) + n))‖ ≤
        (K + 1) * (2 * δ / lam + 1 + 1 / δ) := hrest
    have hc : ((K + 1 : ℕ) : ℝ) + 1 = (K + 1) + 1 := by push_cast; ring
    rw [hc]
    linarith

/-- **Van der Corput's second-derivative test, with a free cut-off `δ`.** If `f' = f′` and `f'' = f′′` on
`[m, m + N − 1]`, `N ≥ 1`, and `λ ≤ f'' ≤ αλ` there (`λ > 0`), then for every `0 < δ ≤ 1/2`,
`‖∑_{n<N} e(f(m + n))‖ ≤ (αλ(N − 1) + 2)(2δ/λ + 1 + 1/δ)`. -/
theorem van_der_corput_second_delta (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (hN : 1 ≤ N)
    (lam alpha δ : ℝ) (hlam : 0 < lam) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), lam ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f'' t ≤ alpha * lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ (alpha * lam * (N - 1) + 2) * (2 * δ / lam + 1 + 1 / δ) := by
  have hg : ∀ s ∈ Set.Icc (m : ℝ) (m + N - 1), ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), s ≤ t →
      lam * (t - s) ≤ f' t - f' s :=
    fun s hs t ht hst => (mvt_bounds f' f'' _ _ lam (alpha * lam) hf' hlo hhi s t hs ht hst).1
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmI : (m : ℝ) ∈ Set.Icc (m : ℝ) (m + N - 1) := ⟨le_rfl, by linarith⟩
  have heI : ((m : ℝ) + N - 1) ∈ Set.Icc (m : ℝ) (m + N - 1) := ⟨by linarith, le_rfl⟩
  have hS := (mvt_bounds f' f'' _ _ lam (alpha * lam) hf' hlo hhi _ _ hmI heI (by linarith)).2
  have hS0 := hg _ hmI _ heI (by linarith)
  set D : ℤ := ⌊f' (m + N - 1) + δ⌋ - ⌊f' m + δ⌋ with hD
  have hD0 : 0 ≤ D := by
    rw [hD, sub_nonneg]
    exact Int.floor_mono (by nlinarith)
  have hDr : (D : ℝ) ≤ f' (m + N - 1) - f' m + 1 := by
    rw [hD]; push_cast
    have := Int.floor_le (f' (m + N - 1) + δ)
    have := Int.sub_one_lt_floor (f' m + δ)
    linarith
  have hK := blocks f f' lam δ hlam hδ hδ' D.toNat m N hN hf hg
    (by have := Int.self_le_toNat D; omega)
  have hKr : ((D.toNat : ℕ) : ℝ) = D := by
    have := Int.toNat_of_nonneg hD0
    exact_mod_cast this
  rw [hKr] at hK
  refine hK.trans ?_
  have hC : 0 ≤ 2 * δ / lam + 1 + 1 / δ := by positivity
  apply mul_le_mul_of_nonneg_right _ hC
  have : (m : ℝ) + N - 1 - m = N - 1 := by ring
  rw [this] at hS
  linarith

/-- **Van der Corput's second-derivative test** (Graham–Kolesnik Theorem 2.2, explicit). If `f' = f′` and
`f'' = f′′` on `[m, m + N − 1]` and `λ ≤ f'' ≤ αλ` there (`λ > 0`), then
`‖∑_{n<N} e(f(m + n))‖ ≤ 4 α N √λ + 7/√λ`. -/
theorem van_der_corput_second (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (lam alpha : ℝ) (hlam : 0 < lam)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), lam ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f'' t ≤ alpha * lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ 4 * alpha * N * √lam + 7 / √lam := by
  have hsq : 0 < √lam := Real.sqrt_pos.mpr hlam
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0; simp; positivity
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmI : (m : ℝ) ∈ Set.Icc (m : ℝ) (m + N - 1) := ⟨le_rfl, by linarith⟩
  have halpha : 1 ≤ alpha := by
    have := (hlo m hmI).trans (hhi m hmI)
    nlinarith
  rcases le_or_gt lam (1 / 4) with hl | hl
  · set δ := √lam with hδdef
    have hδsq : δ ^ 2 = lam := Real.sq_sqrt hlam.le
    have hδ' : δ ≤ 1 / 2 := by nlinarith
    have h := van_der_corput_second_delta f f' f'' m N hN lam alpha δ hlam hsq hδ' hf hf' hlo hhi
    refine h.trans ?_
    rw [← hδsq]
    have hP : 0 ≤ alpha * δ ^ 2 * (N - 1) := by
      have : (0 : ℝ) ≤ N - 1 := by linarith
      positivity
    have e1 : (alpha * δ ^ 2 * (N - 1) + 2) * (2 * δ / δ ^ 2 + 1 + 1 / δ) =
        (alpha * δ ^ 2 * (N - 1) + 2) * (3 + δ) / δ := by
      field_simp
      ring
    have e2 : 4 * alpha * N * δ + 7 / δ = (4 * alpha * N * δ ^ 2 + 7) / δ := by
      field_simp
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ hsq.le
    have hPd : alpha * δ ^ 2 * (N - 1) * δ ≤ alpha * δ ^ 2 * (N - 1) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hδ' hP
    have hN' : alpha * δ ^ 2 * (N - 1) ≤ alpha * δ ^ 2 * N := by
      have : 0 ≤ alpha * δ ^ 2 := by positivity
      nlinarith
    nlinarith
  · refine (norm_sum_e_le (fun n => f (m + n)) N).trans ?_
    have hs : 1 / 2 < √lam := by
      rw [show (1 : ℝ) / 2 = √((1 / 2) ^ 2) by rw [Real.sqrt_sq]; norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have h7 : 0 ≤ 7 / √lam := by positivity
    have : (N : ℝ) ≤ 4 * alpha * N * √lam := by
      have : 2 ≤ 4 * alpha * √lam := by nlinarith
      nlinarith
    linarith

end LeanClassics.VanDerCorput


namespace OMA.Kernel195
open LeanClassics.VanDerCorput Real Finset
noncomputable section

def peak (L : ℕ) (x : ℝ) : ℝ := ‖∑ j ∈ range L, e (j * x)‖ ^ 2

lemma peak_nonneg (L : ℕ) (x : ℝ) : 0 ≤ peak L x := sq_nonneg _

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_pow (x : ℝ) (i : ℕ) : e (i*x) = e x ^ i := by
  induction i with
  | zero => simp [e_zero]
  | succ i ih => rw [Nat.cast_succ, add_mul, one_mul, e_add, ih, pow_succ]

lemma e_nat (j : ℕ) : e j = 1 := by
  simpa using e_intCast_mul 1 j

lemma e_re_neg (x : ℝ) : (e (-x)).re = (e x).re := by rw [e_neg]; rfl

lemma peak_period (L j : ℕ) (x : ℝ) : peak L (x+j) = peak L x := by
  have h (i : ℕ) : e ((i:ℝ)*(x+j)) = e (i*x) := by
    rw [mul_add, e_add, ← Nat.cast_mul, e_nat, mul_one]
  simp only [peak,h]

lemma peak_fourier (L : ℕ) (x : ℝ) :
    peak L x = ∑ i ∈ range L, ∑ j ∈ range L, (e (((i:ℝ)-j)*x)).re := by
  let S := ∑ i ∈ range L, e (i*x)
  have hs : peak L x = (S * (starRingEnd ℂ) S).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rfl
  rw [hs]
  simp only [S, map_sum, sum_mul, mul_sum, Complex.re_sum]
  rw [sum_comm]
  simp only [sub_eq_add_neg, add_mul, neg_mul, e_add, e_neg]

set_option maxHeartbeats 1000000 in
lemma peak_mass {L : ℕ} (S : Finset ℕ) (f : ℕ → ℝ) (r : ℝ) (C : ℝ) (hc : 0 ≤ C)
    (hf : ∀ h : ℕ, 0 < h → h < L → ‖∑ m ∈ S, e (h * f m)‖ ≤ C) :
    |∑ m ∈ S, peak L (f m+r) - (S.card:ℝ)*L| ≤ L^2*C := by
  let A := fun (i j : ℕ) => ∑ m ∈ S, (e (((i:ℝ)-j)*(f m+r))).re
  have aux (i j : ℕ) (hi : i < L) (hij : j < i) : |A i j| ≤ C := by
    have hh := hf (i-j) (by omega) (by omega)
    have co : (i:ℝ) - j = ((i-j : ℕ) : ℝ) := (Nat.cast_sub hij.le).symm
    dsimp [A]
    rw [← Complex.re_sum]
    simp_rw [co, mul_add, e_add, ← sum_mul]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_e, mul_one]
    exact hh
  have h (i j : ℕ) (hi : i < L) (hj : j < L) :
      |A i j - (if i = j then (S.card:ℝ) else 0)| ≤ C := by
    rcases lt_trichotomy i j with h|h|h
    · have he : A i j = A j i := by
        dsimp [A]
        apply sum_congr rfl
        intro m _
        rw [← neg_sub (j:ℝ) i, neg_mul, e_re_neg]
      rw [he, if_neg h.ne, sub_zero]
      exact aux j i hj h
    · subst j; simpa [A,e_zero] using hc
    · rw [if_neg h.ne',sub_zero]
      exact aux i j hi h
  have hn : (S.card:ℝ)*L = ∑ i ∈ range L, ∑ j ∈ range L,
      if i = j then (S.card:ℝ) else 0 := by
    trans ∑ _i ∈ range L, (S.card:ℝ)
    · simp [mul_comm]
    exact sum_congr rfl fun i hi => by simp [hi]
  have hm : ∑ m ∈ S, peak L (f m+r) = ∑ i ∈ range L, ∑ j ∈ range L, A i j := by
    simp_rw [peak_fourier]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [hn,hm,← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range L, ∑ _ ∈ range L, C := by
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro i hi
      rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj =>
        h i j (mem_range.mp hi) (mem_range.mp hj))
    _ = _ := by simp; ring

lemma peak_all {L : ℕ} (r : ℝ) :
    ∑ j ∈ range L, peak L (j / (L:ℝ) + r) = (L:ℝ)^2 := by
  have aux (h : ℕ) (hp : 0 < h) (hl : h < L) :
      ‖∑ j ∈ range L, e ((h:ℝ) * (j / (L:ℝ)))‖ ≤ 0 := by
    have hz : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    let t := h / (L:ℝ)
    have ht : 0 < t := by unfold t; positivity
    have ht' : t < 1 := (div_lt_one hz).mpr (by exact_mod_cast hl)
    have hs := Real.sin_pos_of_mem_Ioo
      (show π * t ∈ Set.Ioo 0 π from ⟨by positivity,by nlinarith [Real.pi_pos]⟩)
    have hne : e t - 1 ≠ 0 := by
      intro eq
      have hc := cKL_mul t hs.ne'
      simp [eq] at hc
    have hr : ∑ j ∈ range L, e ((h:ℝ) * (j / (L:ℝ))) = ∑ j ∈ range L, (e t)^j := by
      refine sum_congr rfl fun j _ => ?_
      rw [← e_pow, show (h:ℝ)*(j/L) = j*t by dsimp [t]; ring]
    have he : e t ^ L = 1 := by
      rw [← e_pow, show (L:ℝ)*t = h by dsimp [t]; field_simp, e_nat]
    rw [hr]
    apply le_of_eq
    rw [norm_eq_zero]
    apply mul_right_cancel₀ hne
    rw [geom_sum_mul, he, sub_self, zero_mul]
  have hm := peak_mass (L:=L) (range L) (fun j => (j:ℝ)/L) r 0 le_rfl aux
  simpa [sq, abs_nonpos_iff, sub_eq_zero] using hm

lemma peak_far {x : ℝ} (hx : 1/1000 ≤ x) (hy : x ≤ 1-1/1000) (L : ℕ) :
    peak L (-x) ≤ 250000 := by
  have hs : 2/1000 ≤ Real.sin (π*x) := by
    have h := Real.le_sin_mul (x := 2/1000) (by norm_num) (by norm_num)
    rw [show π/2*(2/1000) = π*(1/1000) by ring] at h
    exact h.trans (sin_ge hx hy (by norm_num))
  have hs' : 0 < Real.sin (π*x) := by linarith
  have h1 : ‖cKL x‖ ≤ 250 := by
    rw [norm_cKL _ hs']
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have he : ∑ j ∈ range L, e (j*(-x)) = (starRingEnd ℂ) (∑ j ∈ range L, e x ^ j) := by
    simp only [map_sum,mul_neg,e_neg,e_pow]
  have h2 : (∑ j ∈ range L, e x ^ j) = (e x ^ L - 1) * cKL x := by
    rw [← geom_sum_mul, mul_assoc, mul_comm _ (cKL x), cKL_mul x hs'.ne', mul_one]
  have h3 : ‖e x ^ L - 1‖ ≤ 2 := by
    apply (norm_sub_le ..).trans
    simp [norm_e]; norm_num
  rw [peak, he, RCLike.norm_conj, h2, norm_mul]
  exact (pow_le_pow_left₀ (by positivity)
    (mul_le_mul h3 h1 (norm_nonneg _) (by norm_num)) 2).trans (by norm_num)
end
end OMA.Kernel195

namespace OMA.Kernel195
open LeanClassics.VanDerCorput Real Finset
noncomputable section

set_option maxHeartbeats 2000000 in
lemma phase_range (n d h x : ℝ) (m N : ℕ) (hx : 0 < x)
    (hn : x^2 ≤ n) (hn' : n ≤ 2*x^2) (hd : 1 ≤ d)
    (hh : 1 ≤ h) (hh' : h ≤ 100000000)
    (hm : x ≤ m*d) (hm' : (m+N-1:ℝ)*d ≤ 2*x) :
    ‖∑ i ∈ range N, e (h * (n / (((m:ℝ)+i)*d)))‖ ≤ 2000000 * √x := by
  have hd0 : 0 < d := by linarith
  have hh0 : 0 < h := by linarith
  have hn0 : 0 < n := by linarith [sq_pos_of_pos hx]
  have hm0 : 1 ≤ m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at hm
    linarith
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm0
  let lam := h*d^2/(4*x)
  have hl : 0 < lam := by unfold lam; positivity
  have hbound (t : ℝ) (ht : t ∈ Set.Icc ((m:ℤ) : ℝ) (((m:ℤ):ℝ) + N - 1)) :
      0 < t ∧ x ≤ t*d ∧ t*d ≤ 2*x := by
    simp only [Set.mem_Icc, Int.cast_natCast] at ht
    exact ⟨by linarith [ht.1], hm.trans (by gcongr; exact ht.1),
      (mul_le_mul_of_nonneg_right ht.2 hd0.le).trans hm'⟩
  let f := fun t : ℝ => h * (n/(t*d))
  let f' := fun t : ℝ => -(h*n*d)/(t*d)^2
  let f'' := fun t : ℝ => 2*h*n*d^2/(t*d)^3
  have hv := van_der_corput_second f f' f'' m N lam 16 hl
  have hv' : ‖∑ i ∈ range N, e (h * (n / (((m:ℝ)+i)*d)))‖ ≤
      4 * 16 * N * √lam + 7 / √lam := by
    simp only [Int.cast_natCast] at hv hbound
    apply hv
    · intro t ht
      have ht0 := (hbound t ht).1
      dsimp [f, f']
      rw [show -(h*n*d)/(t*d)^2 = h * ((0 * (t*d) - n*(1*d))/(t*d)^2) by ring]
      exact ((hasDerivAt_const t n).fun_div ((hasDerivAt_id' t).mul_const d)
        (by positivity : t*d ≠ 0)).const_mul h
    · intro t ht
      have ht0 := (hbound t ht).1
      dsimp [f', f'']
      rw [show 2*h*n*d^2/(t*d)^3 =
        (0 * (t*d)^2 - (-(h*n*d)) * ((↑(2:ℕ):ℝ)*(t*d)^(2-1:ℕ)*(1*d))) / ((t*d)^2)^2 by
          norm_num
          field_simp]
      exact (hasDerivAt_const t (-(h*n*d))).fun_div (((hasDerivAt_id' t).mul_const d).fun_pow 2)
        (by positivity : (t*d)^2 ≠ 0)
    · intro t ht
      obtain ⟨ht0,_,ht2⟩ := hbound t ht
      dsimp [lam,f'']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ h*d^2*(2*x)^3 := by gcongr
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ 8*h*d^2*x by positivity)]
    · intro t ht
      obtain ⟨ht0,ht1,_⟩ := hbound t ht
      dsimp [lam,f'']
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ 2*h*(2*x^2)*d^2*(4*x) := by gcongr
        _ = 16*(h*d^2)*x^3 := by ring
        _ ≤ _ := by gcongr
  have hN : N*d ≤ 2*x := by
    apply le_trans _ hm'
    gcongr
    linarith
  have hs : 0 < √x := by positivity
  have hr : 0 < √lam := by positivity
  have hup : √lam * √x ≤ 10000*d := by
    rw [← Real.sqrt_mul hl.le, Real.sqrt_le_iff]
    dsimp [lam]
    refine ⟨by positivity, ?_⟩
    field_simp
    linarith only [hh']
  have hlo : 1 ≤ 2 * (√lam * √x) := by
    rw [← Real.sqrt_mul hl.le]
    have aux : (1/2:ℝ) ≤ √(lam*x) := by
      apply Real.le_sqrt (by norm_num) (by positivity) |>.mpr
      dsimp [lam]
      field_simp
      have : 1 ≤ h*d^2 := one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ hd)
      linarith
    linarith
  apply hv'.trans
  have hfirst : 4 * 16 * N * √lam ≤ 1280000 * √x := by
    apply le_of_mul_le_mul_right _ hs
    nlinarith only [mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg (α := ℝ) N),
      hN,Real.sq_sqrt hx.le]
  have hlast : 7 / √lam ≤ 14 * √x := (div_le_iff₀ hr).mpr (by linarith)
  linarith

end
end OMA.Kernel195

namespace OMA.Kernel195
open Real Finset SelbergSieve BoundingSieve Sieve
open scoped ArithmeticFunction ArithmeticFunction.zeta
noncomputable section

lemma sieve_peak {a b : ℕ} {z X C : ℝ} {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hz : 1 < z)
    (ha : z ≤ a) (hX : 0 ≤ X)
    (h : ∀ d : ℕ, 0 < d → |(∑ m ∈ (Ioc a b).filter (d ∣ ·), w m) - X/d| ≤ C) :
    (∑ p ∈ (Ioc a b).filter Nat.Prime, w p) ≤
      2 * X / log z + C * z * (1+log z)^3 := by
  let s : SelbergSieve := { BrunTitchmarsh.primeInterSieve 1 1 z hz.le with
    support := Ioc a b
    weights := w
    weights_nonneg := hw
    totalMass := X }
  have hP : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes := by
    intro p hp hle
    exact (prime_dvd_primorial_iff _ _ hp).mpr (Nat.le_floor hle)
  have hsub : (∑ p ∈ (Ioc a b).filter Nat.Prime, w p) ≤ siftedSum (s := s.toBoundingSieve) := by
    change _ ≤ ∑ p ∈ Ioc a b, if Nat.Coprime (primorial ⌊z⌋₊) p then w p else 0
    rw [sum_filter]
    refine sum_le_sum fun p hp => ?_
    by_cases hpp : p.Prime
    · have hcop : Nat.Coprime (primorial ⌊z⌋₊) p := by
        apply Nat.Coprime.symm
        apply hpp.coprime_iff_not_dvd.mpr
        rw [prime_dvd_primorial_iff _ _ hpp]
        have : ⌊z⌋₊ ≤ a := Nat.floor_le_of_le ha
        exact not_le.mpr (lt_of_le_of_lt this (mem_Ioc.mp hp).1)
      rw [if_pos hpp, if_pos hcop]
    rw [if_neg hpp]
    split_ifs <;> simp [hw]
  have hr : ∀ d : ℕ, 0 < d → |rem (s := s.toBoundingSieve) d| ≤ C := by
    intro d hd
    change |(∑ m ∈ Ioc a b, if d ∣ m then w m else 0) -
      ((ζ : ArithmeticFunction ℝ).pdiv .id d)*X| ≤ C
    rw [← sum_filter, ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply_ne hd.ne', Nat.cast_one, one_div, inv_mul_eq_div]
    exact h d hd
  refine (hsub.trans s.selberg_bound_simple).trans (add_le_add ?_ (rem_sum_le_of_const s C hr))
  change X / s.selbergBoundingSum ≤ 2 * X / log z
  rw [show 2*X/log z = X/(log z/2) by ring]
  exact div_le_div_of_nonneg_left hX (by have := log_pos hz; positivity)
    (boundingSum_ge_log s rfl hP)

end
end OMA.Kernel195
namespace OMA.Kernel195
open LeanClassics.VanDerCorput Real Finset
noncomputable section

set_option maxHeartbeats 1200000 in
lemma phase_mult {a b d h : ℕ} {x n : ℝ} (hx : 0 < x)
    (hn : x^2 ≤ n) (hn' : n ≤ 2*x^2) (hd : 0 < d)
    (hh : 0 < h) (hh' : h < 60000000)
    (ha : x ≤ a) (hab : a ≤ b) (hb : (b:ℝ) ≤ 2*x) :
    ‖∑ p ∈ (Ioc a b).filter (d ∣ ·), e (h * (n / p))‖ ≤ 2000000 * √x := by
  rw [BrunTitchmarsh.Ioc_filter_dvd_eq d a b hd.ne',
    sum_image (mul_left_injective₀ hd.ne').injOn]
  let m := a/d+1
  let N := b/d-a/d
  have hi : Ioc (a/d) (b/d) = Ico m (b/d+1) := by
    ext i
    simp only [mem_Ioc, mem_Ico, m]
    omega
  have hle : a/d ≤ b/d := Nat.div_le_div_right hab
  have h1 : x ≤ (m:ℝ)*d := by
    apply ha.trans
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (show a/d < m by exact Nat.lt_succ_self _)).le
  have h2 : ((m:ℝ)+N-1)*d ≤ 2*x := by
    have he : (m:ℝ) + N - 1 = (↑(b/d):ℝ) := by
      dsimp [N,m]
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
      ring
    rw [he]
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self b d : (↑(b/d):ℝ)*d ≤ b) hb
  have hr := phase_range n d h x m N hx hn hn' (by exact_mod_cast hd)
    (by exact_mod_cast hh) (by exact_mod_cast (by omega : h ≤ 100000000)) h1 h2
  rw [hi, sum_Ico_eq_sum_range,show b/d+1-m = N by dsimp [m,N]; omega]
  simpa only [Nat.cast_mul,Nat.cast_add,add_comm (m:ℝ)] using hr

set_option maxHeartbeats 1200000 in
lemma prime_peak {a b : ℕ} {x n z : ℝ} (hx : 1 ≤ x) (hz : 1 < z) (hz' : z ≤ x)
    (hn : x^2 ≤ n) (hn' : n ≤ 2*x^2) (ha : x ≤ a) (hab : a ≤ b)
    (hb : (b:ℝ) ≤ 2*x) (r : ℝ) :
    (∑ p ∈ (Ioc a b).filter Nat.Prime, peak 60000000 (n/p+r)) ≤
      2 * (((b:ℝ)-a)*60000000) / log z +
      (60000000^2 * 3000000 * √x) * z * (1+log z)^3 := by
  have hba : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hx0 : 0 < x := by linarith
  refine sieve_peak (w := fun p => peak 60000000 (n/p+r)) (fun _ => peak_nonneg ..)
    hz (hz'.trans ha) (by positivity) ?_
  intro d hd
  let S := (Ioc a b).filter (d ∣ ·)
  have hh := peak_mass (L := 60000000) S (fun p => n/p) r (2000000*√x) (by positivity)
    (fun _ h h' => phase_mult hx0 hn hn' hd h h' ha hab hb)
  have hc : |(S.card:ℝ)-((b:ℝ)-a)/d| ≤ 2 := by
    obtain ⟨u,hu,he⟩ := BrunTitchmarsh.nat_div_approx a d
    obtain ⟨v,hv,hf⟩ := BrunTitchmarsh.nat_div_approx b d
    dsimp [S]
    rw [BrunTitchmarsh.card_Ioc_filter_dvd _ _ _ hd.ne', Nat.cast_sub (Nat.div_le_div_right hab),
      he,hf,sub_div]
    rw [abs_le] at hu hv ⊢
    constructor <;> linarith
  have hx1 : 1 ≤ √x := Real.one_le_sqrt.mpr hx
  change |(∑ p ∈ S, peak 60000000 (n/p+r)) - ((b:ℝ)-a)*60000000/d| ≤ _
  rw [show ((b:ℝ)-a)*60000000/d = ((b:ℝ)-a)/d * 60000000 by ring]
  norm_num only [Nat.cast_ofNat] at hh
  rw [abs_le] at hh hc ⊢
  constructor <;> linarith

end
end OMA.Kernel195
namespace OMA.Kernel195
open LeanClassics.VanDerCorput Real Finset
noncomputable section

lemma peak_even (L : ℕ) (x : ℝ) : peak L (-x) = peak L x := by
  simp only [peak, mul_neg, e_neg, ← map_sum, RCLike.norm_conj]

def cut (i : ℕ) := 100000*(i+1)+120000
def shift (j : ℕ) : ℝ := 1/1000-(j:ℝ)/60000000

set_option maxHeartbeats 1000000 in
lemma capture {i : ℕ} (hi : i < 100) {t : ℝ} {q : ℕ}
    (h : q ≤ t) (h' : t ≤ q + ((i:ℝ)+1)/600) :
    (3585000000000000:ℝ) ≤ ∑ j ∈ range (cut i), peak 60000000 (t + shift j) := by
  have hsum : ∑ j ∈ range 60000000, peak 60000000 (t+shift j) = (60000000:ℝ)^2 := by
    have h0 := peak_all (L:=60000000) (-(t + 1/1000))
    simp only [Nat.cast_ofNat] at h0
    refine Eq.trans (sum_congr rfl ?_) h0
    intro j _
    rw [← peak_even, shift, show -(t+(1/1000-(j:ℝ)/60000000)) =
      j/60000000 + -(t+1/1000) by ring]
  have hc : cut i ≤ 60000000 := by unfold cut; omega
  have htail : ∑ j ∈ Ico (cut i) 60000000, peak 60000000 (t+shift j)
      ≤ (60000000:ℝ)*250000 := by
    calc
      _ ≤ ∑ _ ∈ Ico (cut i) 60000000, (250000:ℝ) := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hl,hu⟩ := mem_Ico.mp hj
        have hl' : 100000*((i:ℝ)+1)+120000 ≤ j := by exact_mod_cast hl
        have hu' : (j:ℝ) < 60000000 := by exact_mod_cast hu
        let x := (j:ℝ)/60000000 - (t-q+1/1000)
        rw [show t + shift j = -x + q by dsimp [x,shift]; ring, peak_period]
        exact peak_far (by dsimp [x]; linarith) (by dsimp [x]; linarith) _
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le 60000000 (cut i)) (by norm_num)
  rw [← sum_range_add_sum_Ico _ hc] at hsum
  linarith

set_option maxHeartbeats 1000000 in
lemma digit_phase {n p x i : ℕ} (hp : p.Prime) (hx : x = n.sqrt) (hx0 : 0 < x)
    (hlt : x < p) (hu : (p:ℝ) ≤ x + x * ((i:ℝ)+1)/1200)
    (hs : (p.digits n).sum < p) :
    (↑(n/p) : ℝ) ≤ (n:ℝ)/p ∧ (n:ℝ)/p ≤ ↑(n/p) + ((i:ℝ)+1)/600 := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hx1 : (0:ℝ) < x := by exact_mod_cast hx0
  have hx2 : (x:ℝ)^2 ≤ n := by exact_mod_cast (show x^2 ≤ n by simpa [sq] using (Nat.eq_sqrt.mp hx).1)
  have hxp : (x:ℝ) ≤ p := by exact_mod_cast hlt.le
  have hl : n/p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr
    (Nat.sqrt_lt.mp (hx ▸ hlt))
  have hq : (p.digits (n/p)).sum = n/p := by
    rcases Nat.eq_zero_or_pos (n/p) with h|h
    · simp [h]
    rw [Nat.digits_of_lt _ _ h.ne' hl,List.sum_singleton]
  have hn : n ≠ 0 := by intro h; simp [h] at hx; omega
  rw [Nat.digits_eq_cons_digits_div hp.one_lt hn,List.sum_cons,hq] at hs
  have hm : ((n%p:ℕ):ℝ)+↑(n/p)+1 ≤ p := by exact_mod_cast hs
  have hd : ((n%p:ℕ):ℝ) + (p:ℝ)*↑(n/p) = n := by exact_mod_cast Nat.mod_add_div n p
  have hr : ((n%p:ℕ):ℝ) ≤ p := by exact_mod_cast (Nat.mod_lt n hp.pos).le
  have hr' : ((n%p:ℕ):ℝ) ≤ 2*((p:ℝ)-x) := by
    apply le_of_mul_le_mul_right _ hp0
    nlinarith only [hx2,hd,hr,mul_le_mul_of_nonneg_right hm hp0.le,sq_nonneg ((p:ℝ)-x)]
  constructor
  · exact (le_div_iff₀ hp0).mpr (by exact_mod_cast Nat.div_mul_le_self n p)
  rw [div_le_iff₀ hp0]
  nlinarith only [hd,hr',hu,mul_le_mul_of_nonneg_right hxp (show 0 ≤ (i:ℝ)+1 by positivity)]

end
end OMA.Kernel195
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
namespace OMA.Kernel195
open Real Finset OMA.Est195
noncomputable section

lemma tiny {t : ℝ} (ht : 480 ≤ t) : 1000000*t ≤ exp t := by
  calc
    _ ≤ 10^15*t^4 := by
      have h : t^1 ≤ t^4 := pow_le_pow_right₀ (by linarith) (by decide)
      rw [pow_one] at h
      linarith
    _ ≤ _ := (grow₁ ht).trans (Real.exp_le_exp.mpr (by linarith))

set_option maxHeartbeats 1000000 in
lemma peak_error {x t : ℝ} (ht : 480 ≤ t) (he : exp t = x) :
    (60000000^2 * 3000000 * √x) * exp (7/20*t) * (1+7/20*t)^3 * t ≤ 60*x := by
  have ht0 : 0 < t := by linarith
  have hs : √x = exp (t/2) := by
    rw [← he, Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  rw [hs]
  have h : (1+7/20*t)^3 ≤ t^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  calc
    _ = 60000000^2 * 3000000 * (1+7/20*t)^3 * t * exp (17/20*t) := by
      rw [show 17/20*t = t/2+7/20*t by ring, Real.exp_add]
      ring
    _ ≤ 60 * exp (3/20*t) * exp (17/20*t) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      nlinarith only [mul_le_mul_of_nonneg_right h ht0.le, grow₂ ht, pow_nonneg ht0.le 4]
    _ = _ := by
      rw [mul_assoc,← Real.exp_add,show 3/20*t + 17/20*t = t by ring,he]

set_option maxHeartbeats 1500000 in
lemma prime_peak' {a b : ℕ} {x n : ℝ} (hx : 1 ≤ x) (ht : 480 ≤ log x)
    (hn : x^2 ≤ n) (hn' : n ≤ 2*x^2) (ha : x ≤ a) (hab : a ≤ b)
    (hb : (b:ℝ) ≤ 2*x) (hw : (b:ℝ)-a ≤ x/1200+1) (r : ℝ) :
    (∑ p ∈ (Ioc a b).filter Nat.Prime, peak 60000000 (n/p+r)) * log x ≤ 286000 * x := by
  have ht0 : 0 < log x := by linarith
  have he := exp_log (by linarith : 0 < x)
  have hz : 1 < exp (7/20*log x) := one_lt_exp_iff.mpr (by linarith)
  have hz' : exp (7/20*log x) ≤ x :=
    (Real.exp_le_exp.mpr (show 7/20*log x ≤ log x by linarith)).trans_eq he
  have hp := mul_le_mul_of_nonneg_right (prime_peak hx hz hz' hn hn' ha hab hb r) ht0.le
  rw [log_exp, add_mul, show 2 * (((b:ℝ)-a)*60000000) / (7/20*log x) * log x =
    (b-a) * (2400000000 / 7:ℝ) by field_simp; ring] at hp
  have hm := tiny ht
  rw [he] at hm
  linarith only [hp,hw,peak_error ht he,hm,ht]

def endpoint (x i : ℕ) := ⌊(x:ℝ)+x*i/1200⌋₊

lemma endpoints (x i : ℕ) (hi : i < 100) :
    (x ≤ endpoint x i) ∧ (endpoint x i ≤ endpoint x (i+1)) ∧
    (endpoint x (i+1):ℝ) ≤ 2*x ∧
    (endpoint x (i+1):ℝ)-endpoint x i ≤ (x:ℝ)/1200+1 ∧
    (endpoint x (i+1):ℝ) ≤ x + x * ((i:ℝ)+1)/1200 := by
  unfold endpoint
  have hh := Nat.floor_le (show (0:ℝ) ≤ x+x*↑(i+1:ℕ)/1200 by positivity)
  have hl := Nat.lt_floor_add_one ((x:ℝ)+x*i/1200)
  push_cast at hh ⊢
  have h : (i:ℝ) ≤ 100 := by exact_mod_cast hi.le
  refine ⟨Nat.le_floor (by exact le_add_of_nonneg_right (by positivity)), Nat.floor_mono (by gcongr; linarith),?_,?_,hh⟩
  · nlinarith only [hh,Nat.cast_nonneg (α := ℝ) x,
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) x)]
  · linarith

end
end OMA.Kernel195
namespace OMA.Kernel195
open Real Finset OMA.Est195
noncomputable section

def okPrimes (n a b : ℕ) := ((Ioc a b).filter Nat.Prime).filter (fun p => ¬p ∣ n+1)

set_option maxHeartbeats 1500000 in
lemma piece {x n i : ℕ} (hx : x = n.sqrt) (hbig : 260000000^25 ≤ x)
    (hd : ∀ q : ℕ, q.Prime → q ≤ (q.digits n).sum → q ∣ n+1) (hi : i < 100) :
    3585000000000000 * (↑(okPrimes n (endpoint x i) (endpoint x (i+1))).card : ℝ) * log x
      ≤ cut i * (286000 * (x:ℝ)) := by
  obtain ⟨ha,hab,hb,hw,hu⟩ := endpoints x i hi
  have ht := log_big hbig
  have ht0 : 0 < log x := by linarith
  have hx0 : 0 < x := by omega
  have hn : (x:ℝ)^2 ≤ n := by exact_mod_cast (show x^2 ≤ n by simpa [sq] using (Nat.eq_sqrt.mp hx).1)
  have hn' : (n:ℝ) ≤ 2*(x:ℝ)^2 := by
    have hh : n ≤ x*x+x+x := hx.symm ▸ Nat.sqrt_le_add n
    exact_mod_cast (show n ≤ 2*x^2 by nlinarith [show 2 ≤ x by omega])
  have hstep : (endpoint x (i+1):ℝ)-endpoint x i ≤ (x:ℝ)/1200+1 := hw
  let G := okPrimes n (endpoint x i) (endpoint x (i+1))
  let P := (Ioc (endpoint x i) (endpoint x (i+1))).filter Nat.Prime
  let W := fun p j : ℕ => peak 60000000 ((n:ℝ)/p + shift j)
  have hpeak (p : ℕ) (hp : p ∈ G) : (3585000000000000:ℝ) ≤ ∑ j ∈ range (cut i), W p j := by
    obtain ⟨hP,hnd⟩ := mem_filter.mp hp
    obtain ⟨hm,hp'⟩ := mem_filter.mp hP
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hm
    have hh := digit_phase (i:=i) hp' hx hx0 (ha.trans_lt hl) ((Nat.cast_le.mpr hr).trans hu)
      (lt_of_not_ge (fun e => hnd (hd p hp' e)))
    exact capture hi hh.1 hh.2
  have hP' (j : ℕ) : (∑ p ∈ G, W p j) * log x ≤ 286000 * x := by
    have hv : (∑ p ∈ G, W p j) ≤ ∑ p ∈ P, W p j :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => peak_nonneg ..)
    exact (mul_le_mul_of_nonneg_right hv ht0.le).trans
      (prime_peak' (by exact_mod_cast hx0 : (1:ℝ) ≤ x) ht hn hn'
        (Nat.cast_le.mpr ha) hab hb hstep (shift j))
  calc
    _ = (∑ _p ∈ G, (3585000000000000:ℝ)) * log x := by simp [G,mul_comm]
    _ ≤ (∑ p ∈ G, ∑ j ∈ range (cut i), W p j) * log x :=
      mul_le_mul_of_nonneg_right (sum_le_sum hpeak) ht0.le
    _ ≤ _ := by
      rw [sum_comm, sum_mul]
      exact (sum_le_sum fun j _ => hP' j).trans_eq (by simp)

set_option maxHeartbeats 1200000 in
lemma joined {x n : ℕ} (hx : x = n.sqrt) (hbig : 260000000^25 ≤ x)
    (hd : ∀ q : ℕ, q.Prime → q ≤ (q.digits n).sum → q ∣ n+1) (j : ℕ) (hj : j ≤ 100) :
    3585000000000000 * (↑(okPrimes n x (endpoint x j)).card : ℝ) * log x
      ≤ (↑(∑ i ∈ range j, cut i):ℝ) * (286000 * x) := by
  induction j with
  | zero => simp [endpoint,okPrimes]
  | succ i ih =>
    have hi : i < 100 := hj
    obtain ⟨ha,hab,_⟩ := endpoints x i hi
    have hU : (okPrimes n x (endpoint x (i+1))).card = (okPrimes n x (endpoint x i)).card +
        (okPrimes n (endpoint x i) (endpoint x (i+1))).card := by
      unfold okPrimes
      rw [← Ioc_union_Ioc_eq_Ioc ha hab, filter_union, filter_union,card_union_of_disjoint]
      exact Disjoint.mono (filter_subset .. |>.trans (filter_subset ..))
        (filter_subset .. |>.trans (filter_subset ..)) (Ioc_disjoint_Ioc_of_le le_rfl)
    rw [hU,sum_range_succ,Nat.cast_add,Nat.cast_add]
    linarith only [ih hi.le,piece hx hbig hd hi]

set_option maxHeartbeats 1400000 in
theorem upper {x n : ℕ} (hx : x = n.sqrt) (hbig : 260000000^25 ≤ x)
    (hd : ∀ q : ℕ, q.Prime → q ≤ (q.digits n).sum → q ∣ n+1) :
    (↑((Ioc x ⌊13*(x:ℝ)/12⌋₊).filter Nat.Prime).card:ℝ) * log x ≤ (x:ℝ)/24 := by
  let P := (Ioc x (endpoint x 100)).filter Nat.Prime
  let D := P.filter (fun p => p ∣ n+1)
  have hond : D.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp,hpd⟩ := mem_filter.mp hp
    obtain ⟨hq,hqd⟩ := mem_filter.mp hq
    obtain ⟨hpm,hpp⟩ := mem_filter.mp hp
    obtain ⟨hqm,hqp⟩ := mem_filter.mp hq
    have hxp := (mem_Ioc.mp hpm).1
    have hxq := (mem_Ioc.mp hqm).1
    by_contra hne
    have hdv := ((Nat.coprime_primes hpp hqp).mpr hne).mul_dvd_of_dvd_of_dvd hpd hqd
    have hu := Nat.le_of_dvd (Nat.succ_pos n) hdv
    have hlt : (x + 1) * (x + 1) < p * q := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact Nat.mul_lt_mul_of_le_of_lt hxp (by omega) (by omega)
      · rw [mul_comm p q]
        exact Nat.mul_lt_mul_of_le_of_lt hxq (by omega) (by omega)
    exact (not_lt_of_ge (Nat.succ_le_of_lt (Nat.eq_sqrt.mp hx).2)) (hlt.trans_le hu)
  have hu : (P.card:ℝ) ≤ (okPrimes n x (endpoint x 100)).card + (1:ℝ) := by
    have hc : D.card + (okPrimes n x (endpoint x 100)).card = P.card :=
      card_filter_add_card_filter_not (s:=P) (fun p => p ∣ n+1)
    exact_mod_cast (show P.card ≤ (okPrimes n x (endpoint x 100)).card + 1 by omega)
  have ht := log_big hbig
  have hh := joined hx hbig hd 100 le_rfl
  rw [show ∑ i ∈ range 100, cut i = 517000000 by decide +kernel] at hh
  push_cast at hh
  have ht' := tiny ht
  rw [exp_log (by exact_mod_cast (show 0 < x by omega))] at ht'
  have he : ⌊13*(x:ℝ)/12⌋₊ = endpoint x 100 := by
    unfold endpoint
    push_cast
    congr 1
    ring
  rw [he]
  change (P.card:ℝ)*log x ≤ _
  linarith only [mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ log x),ht',hh,ht]

end
end OMA.Kernel195

theorem OMA.solution : OMA.R_OeisA195441_conjecture_R4.H3 := by
  intro n x hx hbig hd
  exact OMA.Kernel195.upper hx hbig hd
