import OMAReductions.R_oeis_a370394_R1_H1_R1_H3_R2
import Mathlib

-- Credit: @jmillertasirio
/-! The strict ratio of the exponential rates absorbs any fixed overhead. -/

theorem OMA.solution : OMA.R_oeis_a370394_R1_H1_R1_H3_R2.H2 := by
  intro C
  let a := (15003 / 1000 : ℝ)
  have h : 1 < (3 : ℝ)^5 / a^2 := by norm_num [a]
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt (a ^ C) h
  refine ⟨B, fun k hk => ?_⟩
  have hlt := hB.trans_le (pow_le_pow_right₀ h.le hk)
  rw [div_pow ((3:ℝ)^5) (a^2) k, lt_div_iff₀ (by unfold a; positivity)] at hlt
  change a ^ (2*k + C) < ((3 : ℝ) ^ k) ^ 5
  rw [pow_add, pow_mul, mul_comm]
  rw [← pow_mul (3 : ℝ), mul_comm k 5, pow_mul]
  exact hlt
