import OMAStatements.S_mo_335283
import Mathlib

open OMA.S_mo_335283 Filter

theorem b {q : ℂ} (h : ‖q‖ < 1) {k : ℕ} (l : 1 ≤ k) : 1 - ‖q‖ ≤ ‖1 + q ^ k‖ ∧ 1 + q ^ k ≠ 0 := by
  have : 1 ≤ ‖1 + q ^ k‖ + ‖q‖ ^ k := by simpa using norm_add_le (1 + q ^ k) (-q ^ k)
  have := pow_le_of_le_one (norm_nonneg q) h.le (by omega : k ≠ 0)
  exact ⟨by linarith, norm_pos_iff.1 (by linarith)⟩

abbrev z {q : ℂ} (h : ‖q‖ < 1) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h

-- Ratio test for both series at once: the ratio of consecutive terms is q^(2n+1) / c (n+1), which tends to 0.
theorem S {q : ℂ} (h : ‖q‖ < 1) {c : ℕ → ℂ} (t : Tendsto c atTop (nhds 1)) :
    Summable fun n => q ^ n ^ 2 / ∏ k ∈ Finset.Icc 1 n, c k := by
  refine summable_of_ratio_norm_eventually_le one_half_lt_one ?_
  filter_upwards [((((z h).mul (z h)).mul_const q).div (t.comp (tendsto_add_atTop_nat 1))
    one_ne_zero).norm.eventually_le_const (u := 1 / 2) (by simp)] with n l
  grw [← l, ← norm_mul, Finset.prod_Icc_succ_top (by simp)]
  simp
  ring_nf
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_335283.main := by
  refine ⟨fun q h => ?_, by
    constructor <;> rw [tsum_eq_single 0] <;> simp +contextual [mockFTerm, mockPhiTerm]⟩
  have g : ‖q ^ 2‖ < 1 := by simp [h]
  simp_rw [← norm_pow, pow_mul]
  exact ⟨fun k l => and_assoc.1 ⟨b h l, b g l⟩, S h (by simpa using ((z h).const_add 1).pow 2),
    S h (by simpa [pow_mul] using (z g).const_add 1)⟩
