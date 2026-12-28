import OMAReductions.R_oeis_a002048_R1_H2_R1

/-!
Proof of oeis-a002048.R1.H2.R1.H1.
Membership 0 in S contradicts the characterization m in S <-> 1 <= m and ..., which gives 1 <= 0.
-/

theorem OMA.solution : OMA.R_oeis_a002048_R1_H2_R1.H1 := by
  intro S h0 hspec
  have h1 : 1 ≤ 0 := ((hspec 0).mp h0).1
  omega
