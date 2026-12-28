import OMAReductions.R_mo_403839_R1_H2_R2
import Mathlib.NumberTheory.Chebyshev

-- Step mo-403839.R1.H2.R2.H2: hypothesis H2 of reduction mo-403839.R1.H2.R2
-- Credit: @chrisneeley

open Finset Filter Asymptotics ArithmeticFunction

namespace QED403839

lemma log_ge_one_half {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log n :=
  Real.log_pos (by exact_mod_cast (show 1 < n by omega))

lemma term_le_one {n : ℕ} (hn : 2 ≤ n) : vonMangoldt n / Real.log n ≤ 1 :=
  (div_le_one (log_ge_one_half hn)).mpr vonMangoldt_le_log

lemma term_nonneg (n : ℕ) : 0 ≤ vonMangoldt n / Real.log n :=
  div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg _)

lemma primes_eq (N : ℕ) :
    (Nat.primeCounting N : ℝ) = ∑ n ∈ Icc 2 N, if n.Prime then (1 : ℝ) else 0 := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext p
  simp only [Nat.mem_primesLE, mem_filter, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.two_le, h1⟩, h2⟩
  · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩

lemma diff_eq (N : ℕ) :
    (∑ n ∈ Icc 2 N, vonMangoldt n / Real.log n) - (Nat.primeCounting N : ℝ) =
      ∑ n ∈ Icc 2 N, if n.Prime then 0 else vonMangoldt n / Real.log n := by
  rw [primes_eq, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  split_ifs with hp
  · rw [vonMangoldt_apply_prime hp, div_self (log_ge_one_half (mem_Icc.mp hn).1).ne', sub_self]
  · simp

lemma bound {t C : ℝ} (ht : 16 ≤ t) (hC : Chebyshev.psi t - Chebyshev.theta t ≤ C * Real.sqrt t) :
    (∑ n ∈ Icc 2 ⌊t⌋₊, if n.Prime then 0 else vonMangoldt n / Real.log n) ≤
      Real.sqrt (Real.sqrt t) + 4 * (C * Real.sqrt t) / Real.log t := by
  have ht0 : 0 < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  set s := Real.sqrt (Real.sqrt t) with hs
  have hs1 : 1 < s := by
    rw [hs, Real.lt_sqrt (by norm_num), Real.lt_sqrt (by norm_num)]; norm_num; linarith
  have hlogs : Real.log s = Real.log t / 4 := by
    rw [hs, Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt ht0.le]; ring
  have key : ∀ n ∈ Icc 2 ⌊t⌋₊, (if n.Prime then 0 else vonMangoldt n / Real.log n) ≤
      (if (n : ℝ) ≤ s then 1 else 0) + 4 / Real.log t * (if n.Prime then 0 else vonMangoldt n) := by
    intro n hn
    have hn2 := (mem_Icc.mp hn).1
    have hnn : 0 ≤ (if n.Prime then 0 else vonMangoldt n) := by
      split_ifs
      · exact le_rfl
      · exact vonMangoldt_nonneg
    by_cases hns : (n : ℝ) ≤ s
    · rw [if_pos hns]
      have h1 : (if n.Prime then 0 else vonMangoldt n / Real.log n) ≤ 1 := by
        split_ifs
        · norm_num
        · exact term_le_one hn2
      have : 0 ≤ 4 / Real.log t * (if n.Prime then 0 else vonMangoldt n) := by positivity
      linarith
    · rw [if_neg hns, zero_add]
      split_ifs with hp
      · simp
      · have hln : Real.log t / 4 ≤ Real.log n := by
          rw [← hlogs]; exact Real.log_le_log (by linarith) (le_of_not_ge hns)
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog, div_mul_eq_mul_div,
          div_le_iff₀ (log_ge_one_half hn2)]
        nlinarith [vonMangoldt_nonneg (n := n)]
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have hA : (∑ n ∈ Icc 2 ⌊t⌋₊, if (n : ℝ) ≤ s then (1 : ℝ) else 0) ≤ s := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Icc 2 ⌊t⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ s) ⊆ Icc 1 ⌊s⌋₊ := by
      intro n hn
      rw [mem_filter, mem_Icc] at hn
      rw [mem_Icc]
      exact ⟨by omega, Nat.le_floor hn.2⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith))
  have hB : (∑ n ∈ Icc 2 ⌊t⌋₊, if n.Prime then 0 else vonMangoldt n) ≤ C * Real.sqrt t := by
    refine le_trans ?_ hC
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, sum_filter]
    have hsub : Icc 2 ⌊t⌋₊ ⊆ Ioc 0 ⌊t⌋₊ := by
      intro n hn; rw [mem_Icc] at hn; rw [mem_Ioc]; omega
    have he : (∑ n ∈ Icc 2 ⌊t⌋₊, if n.Prime then (0 : ℝ) else vonMangoldt n) =
        ∑ n ∈ Icc 2 ⌊t⌋₊, if ¬ n.Prime then vonMangoldt n else 0 :=
      sum_congr rfl fun n _ => by split_ifs <;> simp_all
    rw [he]
    refine sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => ?_
    split_ifs
    · exact le_rfl
    · exact vonMangoldt_nonneg
  have hB' : 4 / Real.log t * (∑ n ∈ Icc 2 ⌊t⌋₊, if n.Prime then 0 else vonMangoldt n) ≤
      4 * (C * Real.sqrt t) / Real.log t := by
    rw [div_mul_eq_mul_div]
    gcongr
  linarith

end QED403839

theorem OMA.solution : OMA.R_mo_403839_R1_H2_R2.H2 := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine isBigO_iff.mpr ⟨1 + 4 * C, ?_⟩
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).bound zero_lt_one
  filter_upwards [small, eventually_ge_atTop (16 : ℝ)] with t hsm ht
  have ht0 : 0 < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  rw [QED403839.diff_eq]
  have hD0 : 0 ≤ ∑ n ∈ Icc 2 ⌊t⌋₊, if n.Prime then 0 else vonMangoldt n / Real.log n :=
    sum_nonneg fun n _ => by split_ifs; exacts [le_rfl, QED403839.term_nonneg n]
  have hG : 0 ≤ Real.sqrt t / Real.log t := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hD0, abs_of_nonneg hG]
  refine (QED403839.bound ht (hC t)).trans ?_
  have hq : Real.sqrt (Real.sqrt t) = t ^ (1/4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; norm_num
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlog, one_mul,
    abs_of_nonneg (Real.rpow_nonneg ht0.le _)] at hsm
  have hsq : Real.sqrt (Real.sqrt t) * Real.sqrt (Real.sqrt t) = Real.sqrt t :=
    Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have h1 : Real.sqrt (Real.sqrt t) ≤ Real.sqrt t / Real.log t := by
    rw [le_div_iff₀ hlog]
    calc Real.sqrt (Real.sqrt t) * Real.log t = t ^ (1/4 : ℝ) * Real.log t := by rw [hq]
      _ ≤ t ^ (1/4 : ℝ) * t ^ (1/4 : ℝ) := by
        exact mul_le_mul_of_nonneg_left hsm (Real.rpow_nonneg ht0.le _)
      _ = Real.sqrt t := by rw [← hq, hsq]
  have h2 : (1 + 4 * C) * (Real.sqrt t / Real.log t) =
      Real.sqrt t / Real.log t + 4 * (C * Real.sqrt t) / Real.log t := by ring
  rw [h2]
  linarith
