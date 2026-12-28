import OMAReductions.R_oeis_a190638_R2_H2_R1_H1_R1
import Mathlib
-- Step oeis-a190638.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a190638.R2.H2.R1.H1.R1
-- Credit: @yidakra
lemma OMA.key : ∀ p : ℕ, p < 301 → 2 ≤ p → ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by decide +kernel
theorem OMA.solution : OMA.R_oeis_a190638_R2_H2_R1_H1_R1.H1 := by
  intro p e hhi hp he _ hdvd
  exact absurd (dvd_trans (pow_dvd_pow p he) hdvd) (OMA.key p (by omega) hp.two_le)
