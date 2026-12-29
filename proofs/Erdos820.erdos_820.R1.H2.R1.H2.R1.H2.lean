import OMAReductions.R_Erdos820_erdos_820_R1_H2_R1_H2_R1

import Mathlib
/-! Erdos 820 step: a Chebyshev lower bound for primes in each tail. -/

-- Credit: @bigdegenenergy
-- Chebyshev lower bound psi x >= 0.916 x adapted from the merged LTS proof
-- proofs/oeis-a262439.R1.H2.lean (Apache 2.0).

namespace OMA.P_Erdos820_erdos_820_R1_H2_R1_H2_R1_H2

open Finset

private theorem floor_23530 (t : ℕ) :
    t + t / 30 ≤ 1 + t / 2 + t / 3 + t / 5 := by
  omega

theorem factorial_lcm_bound (n : ℕ) :
    n.factorial * (n / 30).factorial ∣
      Nat.lcmUpto n * (n / 2).factorial * (n / 3).factorial * (n / 5).factorial := by
  have hlcm : 0 < Nat.lcmUpto n := Nat.lcmUpto_pos n
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity [Nat.lcmUpto_pos n])).mp
  intro p
  by_cases hp : p.Prime
  · simp only [Nat.factorization_mul (by positivity : n.factorial ≠ 0)
        (by positivity : (n / 30).factorial ≠ 0),
      Nat.factorization_mul (by positivity : Nat.lcmUpto n * (n / 2).factorial * (n / 3).factorial ≠ 0)
        (by positivity : (n / 5).factorial ≠ 0),
      Nat.factorization_mul (by positivity : Nat.lcmUpto n * (n / 2).factorial ≠ 0)
        (by positivity : (n / 3).factorial ≠ 0),
      Nat.factorization_mul (Nat.lcmUpto_ne_zero n) (by positivity : (n / 2).factorial ≠ 0),
      Finsupp.add_apply, Nat.factorization_lcmUpto n hp]
    have hf (d : ℕ) : ((n / d).factorial).factorization p =
        ∑ i ∈ Ico 1 (Nat.log p n + 1), (n / d) / p ^ i :=
      Nat.factorization_factorial hp ((Nat.log_mono_right (Nat.div_le_self n d)).trans_lt (Nat.lt_succ_self _))
    rw [Nat.factorization_factorial hp (Nat.lt_succ_self (Nat.log p n)), hf 30, hf 2, hf 3, hf 5]
    have hsum := Finset.sum_le_sum (s := Ico 1 (Nat.log p n + 1)) fun i hi =>
      floor_23530 (n / p ^ i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel,
      smul_eq_mul, mul_one] at hsum
    simpa only [Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.succ_eq_add_one] using hsum
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem factorial_log_lower_psi (n : ℕ) :
    Real.log (n.factorial : ℝ) + Real.log ((n / 30).factorial : ℝ) -
      Real.log ((n / 2).factorial : ℝ) - Real.log ((n / 3).factorial : ℝ) -
      Real.log ((n / 5).factorial : ℝ) ≤ Chebyshev.psi n := by
  have hlcm : 0 < Nat.lcmUpto n := Nat.lcmUpto_pos n
  have hn := Nat.le_of_dvd (by positivity :
      0 < Nat.lcmUpto n * (n / 2).factorial * (n / 3).factorial * (n / 5).factorial)
    (factorial_lcm_bound n)
  have hnR : (n.factorial : ℝ) * (n / 30).factorial ≤
      (Nat.lcmUpto n : ℝ) * (n / 2).factorial * (n / 3).factorial * (n / 5).factorial := by
    exact_mod_cast hn
  have hlog := Real.log_le_log (by positivity : 0 < (n.factorial : ℝ) * (n / 30).factorial) hnR
  simp only [Real.log_mul (by positivity : (n.factorial : ℝ) ≠ 0)
      (by positivity : ((n / 30).factorial : ℝ) ≠ 0),
    Real.log_mul (by positivity : (Nat.lcmUpto n : ℝ) * (n / 2).factorial * (n / 3).factorial ≠ 0)
      (by positivity : ((n / 5).factorial : ℝ) ≠ 0),
    Real.log_mul (by positivity : (Nat.lcmUpto n : ℝ) * (n / 2).factorial ≠ 0)
      (by positivity : ((n / 3).factorial : ℝ) ≠ 0),
    Real.log_mul (by positivity : (Nat.lcmUpto n : ℝ) ≠ 0)
      (by positivity : ((n / 2).factorial : ℝ) ≠ 0)] at hlog
  rw [Chebyshev.psi_eq_log_lcmUpto]
  linarith

theorem factorial_log_lower_psi_mul30 (m : ℕ) :
    Real.log ((30 * m).factorial : ℝ) + Real.log (m.factorial : ℝ) -
      Real.log ((15 * m).factorial : ℝ) - Real.log ((10 * m).factorial : ℝ) -
      Real.log ((6 * m).factorial : ℝ) ≤ Chebyshev.psi (30 * m) := by
  have h30 : 30 * m / 30 = m := by omega
  have h2 : 30 * m / 2 = 15 * m := by omega
  have h3 : 30 * m / 3 = 10 * m := by omega
  have h5 : 30 * m / 5 = 6 * m := by omega
  simpa only [h30, h2, h3, h5, Nat.cast_mul, Nat.cast_ofNat] using
    factorial_log_lower_psi (30 * m)

open Real

lemma log_factorial_lower (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * log n - n ≤ log (n.factorial : ℝ) := by
  have h := Stirling.le_log_factorial_stirling (Nat.ne_of_gt hn)
  have hl : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
  have hp : 0 ≤ log (2 * Real.pi) := log_nonneg (by linarith [Real.two_le_pi])
  linarith

lemma log_factorial_upper (n : ℕ) (hn : 0 < n) :
    log (n.factorial : ℝ) ≤ (n : ℝ) * log n - n + log n / 2 + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have h := Stirling.log_stirlingSeq'_antitone (show 0 ≤ k by omega)
  change log (Stirling.stirlingSeq (k + 1)) ≤ log (Stirling.stirlingSeq 1) at h
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one] at h
  simp only [log_div (by positivity : rexp 1 ≠ 0) (by positivity : √(2 : ℝ) ≠ 0),
    log_exp, log_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [log_mul (by norm_num) (by positivity), log_div (by positivity) (by positivity), log_exp] at h
  push_cast at h ⊢
  linarith

lemma chebyshev_coefficient :
    (138 : ℝ) / 5 ≤ 14 * log 2 + 9 * log 3 + 5 * log 5 := by
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

lemma psi_mul30_lower (m : ℕ) (hm : 0 < m) :
    (23 : ℝ) / 25 * (30 * m) - 3 / 2 * log (30 * m) - 3 ≤
      Chebyshev.psi (30 * m) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 := log_factorial_lower (30 * m) (by omega)
  have h1 := log_factorial_lower m hm
  have h2 := log_factorial_upper (15 * m) (by omega)
  have h3 := log_factorial_upper (10 * m) (by omega)
  have h5 := log_factorial_upper (6 * m) (by omega)
  have hq := factorial_log_lower_psi_mul30 m
  have hl2 : log (15 * (m : ℝ)) ≤ log (30 * m) :=
    log_le_log (by positivity) (by linarith)
  have hl3 : log (10 * (m : ℝ)) ≤ log (30 * m) :=
    log_le_log (by positivity) (by linarith)
  have hl5 : log (6 * (m : ℝ)) ≤ log (30 * m) :=
    log_le_log (by positivity) (by linarith)
  have hl30 : log (30 : ℝ) = log 2 + log 3 + log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
  have hl15 : log (15 : ℝ) = log 3 + log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]
  have hl10 : log (10 : ℝ) = log 2 + log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]
  have hl6 : log (6 : ℝ) = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
  have hc := mul_le_mul_of_nonneg_right chebyshev_coefficient hmR.le
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at h0 h2 h3 h5 hq
  simp only [log_mul (by norm_num : (30 : ℝ) ≠ 0) hmR.ne',
    log_mul (by norm_num : (15 : ℝ) ≠ 0) hmR.ne',
    log_mul (by norm_num : (10 : ℝ) ≠ 0) hmR.ne',
    log_mul (by norm_num : (6 : ℝ) ≠ 0) hmR.ne',
    hl30, hl15, hl10, hl6] at h0 h2 h3 h5 hl2 hl3 hl5 ⊢
  nlinarith

lemma psi_lower (N : ℕ) (hN : 16384 ≤ N) :
    (229 : ℝ) / 250 * N ≤ Chebyshev.psi N := by
  let m := N / 30
  have hm : 0 < m := by dsimp [m]; omega
  have hmN : 30 * m ≤ N := by dsimp [m]; omega
  have hNm : N < 30 * m + 30 := by dsimp [m]; omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hNR : (16384 : ℝ) ≤ N := by exact_mod_cast hN
  have hmNR : (30 : ℝ) * m ≤ N := by exact_mod_cast hmN
  have hNmR : (N : ℝ) < 30 * m + 30 := by exact_mod_cast hNm
  have hq := psi_mul30_lower m hm
  have hmono : Chebyshev.psi (30 * (m : ℝ)) ≤ Chebyshev.psi N :=
    Chebyshev.psi_mono hmNR
  have hlog : log (30 * (m : ℝ)) ≤ log N :=
    log_le_log (by positivity) hmNR
  have htan := log_le_sub_one_of_pos (show (0 : ℝ) < N / 4096 by positivity)
  rw [log_div (by positivity) (by norm_num)] at htan
  have hl4096 : log (4096 : ℝ) ≤ 9 := by
    rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hlogN : log (N : ℝ) ≤ N / 4096 + 8 := by linarith
  nlinarith

lemma primeCounting_le_card_add (N X : ℕ) :
    Nat.primeCounting X ≤ ((Icc N X).filter Nat.Prime).card + N := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  calc ((range (X + 1)).filter Nat.Prime).card
      ≤ ((range N ∪ Icc N X).filter Nat.Prime).card := by
        apply card_le_card
        intro x hx
        simp only [mem_filter, mem_union, mem_range, mem_Icc] at hx ⊢
        exact ⟨by omega, hx.2⟩
    _ ≤ ((range N).filter Nat.Prime).card + ((Icc N X).filter Nat.Prime).card := by
        rw [filter_union]; exact card_union_le _ _
    _ ≤ N + ((Icc N X).filter Nat.Prime).card := by
        have h := card_filter_le (range N) Nat.Prime
        rw [card_range] at h
        omega
    _ = _ := by ring

end OMA.P_Erdos820_erdos_820_R1_H2_R1_H2_R1_H2

open OMA.P_Erdos820_erdos_820_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Erdos820_erdos_820_R1_H2_R1_H2_R1.H2 := by
  intro N
  refine ⟨16384 + 1000 * (N + 1) ^ 2, fun X hX => ?_⟩
  have hX16 : 16384 ≤ X := by omega
  have hXbig : 1000 * (N + 1) ^ 2 ≤ X := by omega
  have hpsi := psi_lower X hX16
  have hpi := Chebyshev.psi_le_primeCounting_mul_log X
  have hcard := primeCounting_le_card_add N X
  have hx : (16384 : ℝ) ≤ X := by exact_mod_cast hX16
  have hxb : (1000 : ℝ) * ((N : ℝ) + 1) ^ 2 ≤ X := by exact_mod_cast hXbig
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hl0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
  have hM : (0 : ℝ) < 100 * ((N : ℝ) + 1) := by positivity
  have hlogM := Real.log_le_sub_one_of_pos hM
  have htan := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < (X : ℝ) / (100 * ((N : ℝ) + 1)) by positivity)
  rw [Real.log_div (by positivity) hM.ne'] at htan
  have hdiv : (N : ℝ) * ((X : ℝ) / (100 * ((N : ℝ) + 1))) ≤ (X : ℝ) / 100 := by
    rw [mul_div_assoc', div_le_iff₀ hM]
    nlinarith
  have hlx : Real.log (X : ℝ) ≤ (X : ℝ) / (100 * ((N : ℝ) + 1)) + 100 * ((N : ℝ) + 1) := by
    linarith
  have hNl : (N : ℝ) * Real.log (X : ℝ) ≤ (X : ℝ) / 100 + (N : ℝ) * (100 * ((N : ℝ) + 1)) := by
    have := mul_le_mul_of_nonneg_left hlx hN0
    rw [mul_add] at this
    linarith
  have hNN : (N : ℝ) * (100 * ((N : ℝ) + 1)) ≤ 100 * ((N : ℝ) + 1) ^ 2 := by nlinarith
  have hcR : (Nat.primeCounting X : ℝ) ≤ (((Finset.Icc N X).filter Nat.Prime).card : ℝ) + N := by
    exact_mod_cast hcard
  have h1 := mul_le_mul_of_nonneg_right hcR hl0
  rw [add_mul] at h1
  linarith
