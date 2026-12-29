import OMAReductions.R_oeis_a263977_R1_H2_R1_H2_R1

-- Step oeis-a263977.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a263977.R1.H2.R1.H2.R1
-- Credit: @sdphadke
-- H1 := ∀ d q : ℕ, d ≤ 300 → 300 < d → Even d → q.Prime →     (∃ p : ℕ, p.Prime ∧ ((d * q) ^ 2 + p ^ 2).Prime) →     ∃ p : ℕ, p.Prime ∧ (d ^ 2 + p ^ 2).Prime

theorem OMA.solution : OMA.R_oeis_a263977_R1_H2_R1_H2_R1.H1 := by
  intro d q h1 h2
  omega
