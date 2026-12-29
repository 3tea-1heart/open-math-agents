import OMAReductions.R_Lemoine_lemoine_conjecture_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.P_Lemoine_lemoine_conjecture_R1_H2_R2_H1_R1_H1
open OMA.R_Lemoine_lemoine_conjecture_R1_H2_R2_H1_R1
open Finset Real Chebyshev

def rough (n : ℕ) : Finset ℕ :=
  (Icc 2 (n / 2)).filter fun q => n < q.minFac ^ 3

noncomputable def rate (n : ℕ) : ℝ :=
  if n < 65536 then 7 / 6 else 5 * (log n)^2 / (2 * (n.sqrt : ℝ))

private def go (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => go P j + if Nat.gcd (j + 2) P = 1 then 1 else 0

private theorem go_sound (P j : ℕ) :
    go P j = ((Icc 2 (j + 1)).filter fun q => Nat.gcd q P = 1).card := by
  induction j with
  | zero => simp [go]
  | succ j ih =>
    have he : Icc 2 (j + 2) = insert (j + 2) (Icc 2 (j + 1)) := by
      ext q
      simp only [mem_Icc, mem_insert]
      omega
    rw [go, ih, he, filter_insert]
    have h : j + 2 ∉ ((Icc 2 (j + 1)).filter fun q => Nat.gcd q P = 1) := by simp
    split <;> simp_all

private lemma block (n P k j r t e : ℕ) (hn : 10001 < n)
    (hl : j + 1 ≤ n / 2) (hk : n < (k + 1)^3) (ht : n < (t+1)^2)
    (he : n ≤ 2^e) (cov : ∀ d : ℕ, d ≤ k → 2 ≤ d → Nat.gcd d P ≠ 1)
    (cnt : go P j = r) (target : 5 * t * (7 * e) ≤ 70 * r) :
    5 * (n.sqrt : ℝ) * log n ≤ 7 * (rough n).card := by
  have hr : r ≤ (rough n).card := by
    rw [← cnt, go_sound]
    apply card_le_card
    intro q hq
    obtain ⟨hq, hcop⟩ := mem_filter.mp hq
    obtain ⟨h2, hle⟩ := mem_Icc.mp hq
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h2, hle.trans hl⟩, ?_⟩
    have hmin : k + 1 ≤ q.minFac := by
      by_contra! bad
      apply cov q.minFac (by omega) (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      exact Nat.eq_one_of_dvd_one (hcop ▸ Nat.gcd_dvd_gcd_of_dvd_left P (Nat.minFac_dvd q))
    exact lt_of_lt_of_le hk (Nat.pow_le_pow_left hmin 3)
  have hs : n.sqrt ≤ t := by have := Nat.sqrt_lt'.mpr ht; omega
  have hlog : log (n : ℝ) ≤ (7 * (e : ℝ)) / 10 := by
    calc
      _ ≤ log ((2 : ℝ)^e) := log_le_log (by positivity) (by exact_mod_cast he)
      _ = (e : ℝ) * log 2 := log_pow _ _
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) e)]
  have htarg : 5 * (t : ℝ) * (7 * (e : ℝ)) ≤ 70 * (r : ℝ) := by exact_mod_cast target
  calc
    _ ≤ 5 * (n.sqrt : ℝ) * (7 * (e : ℝ) / 10) := by gcongr
    _ ≤ 5 * (t : ℝ) * (7 * (e : ℝ) / 10) := by gcongr
    _ ≤ 7 * (r : ℝ) := by linarith
    _ ≤ _ := by gcongr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in

private theorem small (n : ℕ) (hn : 10001 < n) (hh : n < 65536) :
    5 * (n.sqrt : ℝ) * log n ≤ 7 * (rough n).card := by
  by_cases h1 : n ≤ 12100
  · exact block n 9699690 22 5000 850 110 14 hn (by omega) (by norm_num; omega)
      (by norm_num; omega) (by norm_num; omega) (by decide +kernel) (by decide +kernel) (by decide)
  by_cases h2 : n ≤ 16384
  · exact block n 223092870 25 6049 983 128 14 hn (by omega) (by norm_num; omega)
      (by norm_num; omega) (by norm_num; omega) (by decide +kernel) (by decide +kernel) (by decide)
  by_cases h3 : n ≤ 22500
  · exact block n 223092870 28 8191 1336 150 16 hn (by omega) (by norm_num; omega)
      (by norm_num; omega) (by norm_num; omega) (by decide +kernel) (by decide +kernel) (by decide)
  by_cases h4 : n ≤ 40000
  · exact block n 200560490130 34 11249 1706 200 16 hn (by omega) (by norm_num; omega)
      (by norm_num; omega) (by norm_num; omega) (by decide +kernel) (by decide +kernel) (by decide)
  exact block n 7420738134810 40 19999 2962 256 16 hn (by omega) (by norm_num; omega)
      (by norm_num; omega) (by norm_num; omega) (by decide +kernel) (by decide +kernel) (by decide)

private lemma log_bound (n : ℕ) (hn : 65536 ≤ n) :
    log (n : ℝ) ≤ n.sqrt / (20 : ℝ) := by
  have ht : 256 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have ht' : (256 : ℝ) ≤ n.sqrt := by exact_mod_cast ht
  have h := log_le_sub_one_of_pos (show 0 < ((n.sqrt : ℝ) + 1) / 256 by positivity)
  rw [log_div (by positivity) (by norm_num), show (256 : ℝ) = 2^8 by norm_num, log_pow] at h
  have aux : (n : ℝ) < ((n.sqrt : ℝ) + 1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  have hs := log_le_log (by positivity : (0 : ℝ) < n) aux.le
  rw [log_pow] at hs
  norm_num at h hs
  linarith [log_two_lt_d9]

private lemma large (n : ℕ) (hn : 65536 ≤ n) :
    (n.sqrt : ℝ)^2 ≤ 3 * (rough n).card * log n := by
  have ht : 256 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hc : 216 * n < n.sqrt ^ 3 := by
    have h := Nat.lt_succ_sqrt' n
    change n < (n.sqrt + 1)^2 at h
    nlinarith [Nat.mul_le_mul_right (n.sqrt * n.sqrt) ht, Nat.mul_le_mul_right n.sqrt ht]
  have hpi : (n / 2).primeCounting ≤ (rough n).card + n.sqrt / 6 := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have hsub : (n / 2).primesLE ⊆ rough n ∪ Icc 1 (n.sqrt / 6) := by
      intro p hp
      obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
      by_cases h : n < p^3
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, hle⟩, by rwa [hpr.minFac_eq]⟩)
      have hl : 6 * p < n.sqrt := by
        by_contra! bad
        nlinarith [Nat.pow_le_pow_left bad 3]
      exact mem_union_right _ (mem_Icc.mpr ⟨hpr.one_le, by omega⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by simp))
  have hA := (psi_ge (n / 2)).trans (psi_le_primeCounting_mul_log (n / 2))
  have hs : (n.sqrt : ℝ)^2 ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by have := Nat.sqrt_le' n; omega : n.sqrt^2 ≤ 2 * (n / 2) + 1)
  have hl : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have ht' : (256 : ℝ) ≤ n.sqrt := by exact_mod_cast ht
  have hmul : ((n / 2).primeCounting : ℝ) * log (n / 2 : ℕ) ≤
      ((rough n).card + (n.sqrt : ℝ) / 6) * log n := by
    apply le_trans (mul_le_mul_of_nonneg_left (log_le_log
      (by exact_mod_cast (by omega : 0 < n / 2)) (by exact_mod_cast (by omega : n / 2 ≤ n) : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ)))
      (Nat.cast_nonneg _))
    apply mul_le_mul_of_nonneg_right _ hl
    rw [← sub_le_iff_le_add', le_div_iff₀ (by norm_num : (0 : ℝ) < 6), sub_mul,
      sub_le_iff_le_add]
    exact_mod_cast (by omega : (n / 2).primeCounting * 6 ≤ n.sqrt + (rough n).card * 6)
  have hle : log (((n / 2 : ℕ) : ℝ) + 1) ≤ log n :=
    log_le_log (by positivity) (by exact_mod_cast (by omega : n / 2 + 1 ≤ n))
  have hlog := log_bound n hn
  nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) (n / 2)),
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n.sqrt),
    mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) n.sqrt)]

theorem density : H1 := by
  intro n hn
  change 5 * (n.sqrt : ℝ) * log n ≤ 6 * rate n * (rough n).card
  unfold rate
  split_ifs with h
  · linarith [small n hn h]
  have hh := large n (by omega)
  have hl : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have ht : 0 < (n.sqrt : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < n)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hh hl]

end OMA.P_Lemoine_lemoine_conjecture_R1_H2_R2_H1_R1_H1

theorem OMA.solution : OMA.R_Lemoine_lemoine_conjecture_R1_H2_R2_H1_R1.H1 := OMA.P_Lemoine_lemoine_conjecture_R1_H2_R2_H1_R1_H1.density
