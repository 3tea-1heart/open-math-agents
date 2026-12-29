import OMAReductions.R_oeis_a067803_R1_H2_R2_H1_R1

-- Step oeis-a067803.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a067803.R1.H2.R2.H1.R1
-- Credit: @J3FaRR
-- H1 := ∀ n s p : ℕ, n ≤ 300 → n % 4 = 3 → Even s → n + 1 = s ^ 2 →     p.Prime → p % 4 = 1 → p ^ 2 ∣ n + 1 → sigma 1 (n + 1) % 4 = 1 →     11 * n + 7 ≤ 4 * sigma 1 n → sigma 1 n ≠ sigma 1 (n + 1) + n

open ArithmeticFunction

-- For every even s < 18, n = s^2 - 1 is far from abundant enough: 4 σ(n) < 11 n + 7.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma a067803_aux : ∀ s : ℕ, s < 18 → Even s →
    4 * sigma 1 (s ^ 2 - 1) < 11 * (s ^ 2 - 1) + 7 := by
  decide

theorem OMA.solution : OMA.R_oeis_a067803_R1_H2_R2_H1_R1.H1 := by
  intro n s p hn _ hs hsq _ _ _ _ hab
  exfalso
  have hs17 : s < 18 := by nlinarith
  have hn' : n = s ^ 2 - 1 := by
    generalize s ^ 2 = S at hsq ⊢
    omega
  rw [hn'] at hab
  exact absurd hab (not_le.mpr (a067803_aux s hs17 hs))
