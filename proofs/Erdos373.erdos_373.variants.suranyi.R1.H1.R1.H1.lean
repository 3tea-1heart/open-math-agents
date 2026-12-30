import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R1_H1_R1

-- Step Erdos373.erdos_373.variants.suranyi.R1.H1.R1.H1: vacuous: a <= 300 gives (2a + 3)^2 <= 603^2 = 363609, while b >= 33 gives 4 * b! + 1 >= 4 * 33! + 1 > 363609.

theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_suranyi_R1_H1_R1.H1 := by
  intro a b ha hb _ heq
  have h1 : (2 * a + 3) ^ 2 ≤ 603 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : Nat.factorial 33 ≤ Nat.factorial b := Nat.factorial_le (by omega)
  have h3 : 603 ^ 2 < 4 * Nat.factorial 33 + 1 := by decide +kernel
  omega
