import OMAReductions.R_Erdos685_erdos_685_parts_i_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Above the midpoint, the upper power bound cannot exceed the strict lower bound. -/

open Filter

private theorem empty_interval {n k : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : 1 / 2 ≤ ε)
    (lo : (n : ℝ) ^ ε < (k : ℝ)) (hi : (k : ℝ) ≤ (n : ℝ) ^ (1 - ε)) : False := by
  have hpow : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  exact (not_lt_of_ge (hi.trans hpow)) lo

theorem OMA.solution : OMA.R_Erdos685_erdos_685_parts_i_R1_H2_R1.H2 := by
  intro ε _ hε δ _
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  intro k lo hi
  exact (empty_interval hn (by linarith) lo hi).elim
