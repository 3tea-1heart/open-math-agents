import OMAReductions.R_oeis_a236306_R1_H1_R1

-- Step oeis-a236306.R1.H1.R1.H1: vacuous. No prime q <= 300 with q % 8 = 7, q % 5 in {1, 4} and (q - 1)/2 prime exists (kernel check), so the hypotheses on q = 2r + 1 are contradictory.

set_option maxRecDepth 100000 in
private theorem key : ∀ q < 301, ¬ (q % 8 = 7 ∧ (q % 5 = 1 ∨ q % 5 = 4) ∧ q.Prime ∧ ((q - 1) / 2).Prime) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a236306_R1_H1_R1.H1 := by
  intro q r hq hqp hr hqr _ h8 h5
  exfalso
  have hr' : (q - 1) / 2 = r := by omega
  exact key q (by omega) ⟨h8, h5, hqp, hr' ▸ hr⟩
