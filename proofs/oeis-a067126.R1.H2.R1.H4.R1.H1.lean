import OMAReductions.R_oeis_a067126_R1_H2_R1_H4_R1

-- Credit: @SultanovIlnur
-- Step oeis-a067126.R1.H2.R1.H4.R1.H1: vacuous window.
-- p ≤ 300 and 32 q < p ^ 2 give q < 2813, so a < p q ≤ 300 q < 843900,
-- which contradicts 70500000000000 ^ 2 ≤ a.

theorem OMA.solution : OMA.R_oeis_a067126_R1_H2_R1_H4_R1.H1 := by
  intro p q a _ hp _ _ _ _ hq ha _ _ hapq
  exfalso
  have h1 : p ^ 2 ≤ 300 ^ 2 := Nat.pow_le_pow_left hp 2
  have h2 : p * q ≤ 300 * q := Nat.mul_le_mul_right q hp
  omega
