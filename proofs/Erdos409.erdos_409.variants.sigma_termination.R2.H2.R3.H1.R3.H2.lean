import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3
import Mathlib

-- Step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H1.R3.H2
-- Credit: @benfavre

section
open Finset Real

lemma block (N k : ℕ) (hk : 1 ≤ k) (g : ℕ → ℝ) (hg : 0 ≤ g k) :
    ∑ p ∈ N.primesLE with Nat.log 2 p = k, g (Nat.log 2 p) / ((p:ℝ)-1) ≤ 8 * g k / k := by
  set B := N.primesLE.filter (Nat.log 2 · = k)
  have hB : ∀ p ∈ B, p.Prime ∧ 2^k ≤ p ∧ p < 2^(k+1) := fun p hp => by
    simp [B, Nat.mem_primesLE] at hp
    obtain ⟨⟨-, hp⟩, rfl⟩ := hp
    exact ⟨hp, Nat.pow_log_le_self 2 hp.ne_zero, Nat.lt_pow_succ_log_self one_lt_two p⟩
  have hcard : k * #B ≤ 2 * 2^(k+1) := by
    rw [← Nat.pow_le_pow_iff_right one_lt_two, pow_mul]
    exact (pow_card_le_prod B (fun p => p) _ fun p hp => (hB p hp).2.1).trans <|
      (prod_le_prod_of_subset_of_one_le'
        (fun p hp => mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_lt (hB p hp).2.2), (hB p hp).1⟩)
        fun p hp _ => (mem_filter.1 hp).2.one_le).trans <|
      (primorial_le_four_pow _).trans_eq (pow_mul 2 2 _).symm
  have : (k:ℝ) * #B / 2^(k+1) ≤ 2 := (div_le_iff₀ (by positivity)).2 (mod_cast hcard)
  refine (sum_le_card_nsmul _ _ (g k * 2 / 2^k) fun p hp => ?_).trans ?_
  · obtain ⟨hp1, hp2, -⟩ := hB p hp
    have := hp1.two_le
    rify at this hp2
    rw [(mem_filter.1 hp).2, div_le_div_iff₀ (by linarith) (by positivity), mul_assoc]
    gcongr
    linarith
  · rw [nsmul_eq_mul, le_div_iff₀ (by positivity)]
    linear_combination 4 * g k * this

theorem OMA.solution :
    OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3.H2 := by
  obtain ⟨S, hS⟩ : Summable fun k : ℕ => 8 * (1 / (Nat.nthRoot 4 k + 1 : ℕ)) / (k:ℝ) := by
    refine (((summable_nat_rpow_inv (p := 4⁻¹ + 1)).2 (by norm_num)).mul_left 8).of_nonneg_of_le
      (fun _ => by positivity) fun k => ?_
    rcases k.eq_zero_or_pos with rfl | hk
    · simp; positivity
    rw [rpow_add_one' k.cast_nonneg (by norm_num), mul_div_assoc, div_div, one_div]
    gcongr
    rw [rpow_inv_le_iff_of_pos k.cast_nonneg (Nat.cast_nonneg _) four_pos, rpow_ofNat]
    exact_mod_cast (Nat.lt_pow_nthRoot_add_one four_ne_zero k).le
  have := hS.nonneg fun _ => by positivity
  refine ⟨32 + S, by positivity, fun N _ => ?_⟩
  have hm : ∀ p ∈ N.primesLE, Nat.log 2 p ∈ Icc 1 (Nat.log 2 N) := fun p hp => by
    rw [Nat.mem_primesLE] at hp
    exact mem_Icc.2 ⟨Nat.le_log_of_pow_le one_lt_two hp.2.two_le, Nat.log_mono_right hp.1⟩
  simp_rw [← div_div, ← sum_fiberwise_of_maps_to hm]
  constructor
  · refine (sum_le_card_nsmul _ _ 16 fun k hk => ?_).trans ?_
    · have hk := (mem_Icc.1 hk).1
      refine (block N k hk (fun k => (Nat.nthRoot 4 k + 1 : ℕ)) (by positivity)).trans ?_
      have := (Nat.nthRoot_lt_iff four_ne_zero).2 (Nat.le_self_pow four_ne_zero (k+1))
      rw [div_le_iff₀ (by positivity)]
      norm_cast
      omega
    · have := (natLog_le_logb N 2).trans_eq (log_div_log (b := 2)).symm
      rw [le_div_iff₀ (log_pos one_lt_two)] at this
      simp
      nlinarith [log_natCast_nonneg N, log_two_gt_d9]
  · exact (sum_le_sum fun k hk => block N k (mem_Icc.1 hk).1
        (fun k => 1 / (Nat.nthRoot 4 k + 1 : ℕ)) (by positivity)).trans
      ((sum_le_hasSum _ (fun _ _ => by positivity) hS).trans (by linarith))
end
