import OMAReductions.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R3_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Oppermann_oppermann_conjecture_parts_i_R1_H2_R3_H1_R1_H1

open Finset ArithmeticFunction

private lemma initial_count (b d : ℕ) : ((Ioc 0 b).filter (d ∣ ·)).card = b / d := by
  rw [← Nat.card_multiples' b d]
  congr 1
  ext k
  simp only [mem_filter, mem_Ioc, mem_range]
  omega

private lemma interval_count (a b d : ℕ) (hab : a ≤ b) :
    ((Ioc a b).filter (d ∣ ·)).card = b / d - a / d := by
  have he : (Ioc a b).filter (d ∣ ·) =
      (Ioc 0 b).filter (d ∣ ·) \ (Ioc 0 a).filter (d ∣ ·) := by
    ext k
    simp only [mem_filter, mem_Ioc, mem_sdiff]
    omega
  rw [he, card_sdiff_of_subset, initial_count, initial_count]
  intro k
  simp only [mem_filter, mem_Ioc]
  omega

private lemma factorial_sum (x : ℕ) :
    (∑ d ∈ Icc 1 x, (x / d : ℕ) * vonMangoldt d) = Real.log (x.factorial : ℝ) := by
  have hlog : (∑ n ∈ Ioc 0 x, Real.log (n : ℝ)) = Real.log (x.factorial : ℝ) := by
    induction x with
    | zero => simp
    | succ x ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le x), ih, Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
      exact add_comm _ _
  rw [← hlog]
  have hsplit : (∑ n ∈ Ioc 0 x, Real.log (n : ℝ)) =
      ∑ n ∈ Ioc 0 x, ∑ d ∈ Icc 1 x with d ∣ n, vonMangoldt d := by
    refine sum_congr rfl fun n hn => ?_
    have hn' := mem_Ioc.mp hn
    rw [← vonMangoldt_sum]
    congr 1
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h hn'.1, (Nat.le_of_dvd hn'.1 h).trans hn'.2⟩, h⟩
    · exact fun h => ⟨h.2, hn'.1.ne'⟩
  rw [hsplit]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, initial_count]

private lemma log_factorial_bound {x : ℕ} (hx : 1 ≤ x) :
    Real.log (x.factorial : ℝ) ≤ ((x : ℝ) + 1) * Real.log x - x + 1 := by
  induction x with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    have hq : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have ht := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne'] at ht
    have hu := mul_le_mul_of_nonneg_right ht hq.le
    have hv : ((n : ℝ) / ((n : ℝ) + 1) - 1) * ((n : ℝ) + 1) = -1 := by
      field_simp
      ring
    rw [hv] at hu
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Real.log_mul hq.ne' (by positivity)]
    nlinarith only [ih (by omega), hu]

private lemma log_bound {x : ℕ} (hx : 1000 ≤ x) :
    1 + Real.log (x : ℝ) ≤ x / 64 := by
  have hp : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have ht := Real.log_le_sub_one_of_pos (show 0 < (x : ℝ) / 1024 by positivity)
  have hl : Real.log (1024 : ℝ) ≤ 10 := by
    rw [show (1024 : ℝ) = 2 ^ (10 : ℕ) by norm_num, Real.log_pow]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  rw [Real.log_div hp.ne' (by norm_num)] at ht
  have hx' : (1000 : ℝ) ≤ x := by exact_mod_cast hx
  linarith

private lemma small_bound (x : ℕ) :
    (∑ d ∈ Ioc 0 (x / 128), vonMangoldt d) ≤ (3 / 64) * (x : ℝ) := by
  have h := Chebyshev.psi_le_const_mul_self (x := ((x / 128 : ℕ) : ℝ)) (by positivity)
  simp only [Chebyshev.psi, Nat.floor_natCast] at h
  have hl : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at ht ⊢
    linarith
  have hd : ((x / 128 : ℕ) : ℝ) * 128 ≤ x := by
    exact_mod_cast (Nat.div_mul_le_self x 128)
  calc
    _ ≤ (Real.log 4 + 4) * ((x / 128 : ℕ) : ℝ) := h
    _ ≤ 6 * ((x / 128 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by linarith

private lemma mangoldt_le_log {x d : ℕ} (hx : 0 < x) (hd : d ≤ x) :
    vonMangoldt d ≤ Real.log x := by
  rw [vonMangoldt_apply]
  split_ifs with hd'
  · apply Real.log_le_log (by exact_mod_cast Nat.minFac_pos d)
    exact_mod_cast (Nat.minFac_le (Nat.pos_of_ne_zero hd'.ne_zero)).trans hd
  · exact Real.log_nonneg (by exact_mod_cast hx)

open Classical in
private lemma carry_sum (x a : ℕ) (hx : 0 < x) :
    (∑ d ∈ Icc 1 x, if d ≤ a % d + x % d then vonMangoldt d else 0) ≤
      (3 / 64) * (x : ℝ) +
      (((Ioc (x / 128) x).filter fun d => IsPrimePow d ∧ d ≤ a % d + x % d).card : ℝ) *
        Real.log x := by
  classical
  have hparts : Icc 1 x = Ioc 0 (x / 128) ∪ Ioc (x / 128) x := by
    have hd := Nat.div_le_self x 128
    ext d
    simp only [mem_union, mem_Ioc, mem_Icc]
    omega
  have hdis : Disjoint (Ioc 0 (x / 128)) (Ioc (x / 128) x) := by
    rw [Finset.disjoint_left]
    simp only [mem_Ioc]
    omega
  rw [hparts, sum_union hdis]
  refine add_le_add ((sum_le_sum fun d _ => ?_).trans (small_bound x)) ?_
  · split_ifs
    · rfl
    · exact vonMangoldt_nonneg
  · have hs : (∑ d ∈ Ioc (x / 128) x,
        if d ≤ a % d + x % d then vonMangoldt d else 0) =
        ∑ d ∈ Ioc (x / 128) x with IsPrimePow d ∧ d ≤ a % d + x % d, vonMangoldt d := by
      rw [sum_filter]
      refine sum_congr rfl fun d _ => ?_
      by_cases hp : IsPrimePow d
      · simp [hp]
      · simp [hp, vonMangoldt_eq_zero_iff.mpr hp]
    rw [hs, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun d hd => mangoldt_le_log hx (mem_Ioc.mp (mem_filter.mp hd).1).2

end OMA.P_Oppermann_oppermann_conjecture_parts_i_R1_H2_R3_H1_R1_H1

open Finset ArithmeticFunction OMA.P_Oppermann_oppermann_conjecture_parts_i_R1_H2_R3_H1_R1_H1 in
theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R3_H1_R1.H1 := by
  intro x a hx
  have hexpand :
      (∑ d ∈ Icc 1 x, ∑ n ∈ Ioc a (a + x) with d ∣ n, vonMangoldt d) =
        Real.log (x.factorial : ℝ) +
          ∑ d ∈ Icc 1 x, if d ≤ a % d + x % d then vonMangoldt d else 0 := by
    rw [← factorial_sum, ← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    have hpos : 0 < d := (mem_Icc.mp hd).1
    rw [sum_const, nsmul_eq_mul, interval_count _ _ _ (by omega), Nat.add_div hpos]
    by_cases hc : d ≤ a % d + x % d
    · rw [if_pos hc, if_pos hc]
      have h : a / d + x / d + 1 - a / d = x / d + 1 := by
        rw [add_assoc, Nat.add_sub_cancel_left]
      rw [h, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    · rw [if_neg hc, if_neg hc]
      have h : a / d + x / d + 0 - a / d = x / d := by
        rw [add_zero, Nat.add_sub_cancel_left]
      rw [h, add_zero]
  rw [hexpand]
  linarith [log_factorial_bound (show 1 ≤ x by omega), log_bound hx,
    carry_sum x a (by omega)]
