import OMAReductions.R_oeis_a002149_R1_H2_R1

/-!
Proof of oeis-a002149.R1.H2.R1.H2.
The hypotheses `300 < n` and `2 * n + 1 ≤ 41` are contradictory over `ℕ`.
-/

theorem OMA.solution : OMA.R_oeis_a002149_R1_H2_R1.H2 := by
  intro n p hn hle _ _ _
  omega
