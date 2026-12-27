import OMAReductions.R_OeisA250131_conjecture_1_R2_H2_R1_H2_R1

/-
For any x > 1, x.minFac <= x, so x <= 301 and 42359 <= x.minFac is impossible.
-/

theorem OMA.solution : OMA.R_OeisA250131_conjecture_1_R2_H2_R1_H2_R1.H1 := by
  intro x hx1 hx301 _ hmin _
  have hle : x.minFac ≤ x := Nat.minFac_le (by omega)
  omega
