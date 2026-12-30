import OMAReductions.R_oeis_a239963_R2_H1_R1

-- Step oeis-a239963.R2.H1.R1.H1: vacuous. No prime p <= 300 with p % 8 = 7, p % 5 not in {2, 3}, p % 7 not in {1, 2, 4} and (p - 1)/2 prime exists (kernel check).

set_option maxRecDepth 100000 in
private theorem key : ∀ p < 301, ¬ (p % 8 = 7 ∧ p % 5 ≠ 2 ∧ p % 5 ≠ 3 ∧ p % 7 ≠ 1 ∧ p % 7 ≠ 2 ∧
    p % 7 ≠ 4 ∧ p.Prime ∧ ((p - 1) / 2).Prime) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a239963_R2_H1_R1.H1 := by
  intro p r hp hpp hr hpr _ h8 h52 h53 h71 h72 h74
  exfalso
  have hr' : (p - 1) / 2 = r := by omega
  exact key p (by omega) ⟨h8, h52, h53, h71, h72, h74, hpp, hr' ▸ hr⟩
