import OMAReductions.R_Erdos685_erdos_685_parts_i_R3_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
open Filter

-- In fact the admissible range is empty already at the fourth-root threshold.
private theorem emptyRange {n k : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : 1 / 4 ≤ ε)
    (hlo : (n : ℝ) ^ ε < k) (hhi : k ^ 4 < n) : False := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have lt : (k : ℝ) ^ 4 < (n : ℝ) := by exact_mod_cast hhi
  have le : (n : ℝ) ≤ ((n : ℝ) ^ ε) ^ 4 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    exact Real.self_le_rpow_of_one_le hn' (by push_cast; linarith)
  exact (not_lt_of_ge le) ((pow_lt_pow_left₀ hlo (by positivity) (by decide : 4 ≠ 0)).trans lt)

theorem OMA.solution : OMA.R_Erdos685_erdos_685_parts_i_R3_H2_R1_H2_R1.H2 := by
  intro ε _ hε τ _
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn k hlo hhi
  exact (emptyRange hn (by linarith) hlo hhi).elim
