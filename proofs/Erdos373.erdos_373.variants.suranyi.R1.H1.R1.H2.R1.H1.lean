import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R1_H1_R1_H2_R1

/-! The whole band lies below the first admissible factorial. -/
theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_suranyi_R1_H1_R1_H2_R1.H1 := by
  intro a b _ hi hb _ he
  have x : (2*a+3)^2 ≤ 1203^2 := Nat.pow_le_pow_left (by omega) 2
  have y : 10 ≤ b := by omega
  have z : 3628800 ≤ b.factorial := by
    exact (show 3628800 ≤ Nat.factorial 10 by decide).trans (Nat.factorial_le y)
  omega
