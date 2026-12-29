import OMAReductions.R_oeis_a002383_R1_H2_R1_H3_R1

-- Step oeis-a002383.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a002383.R1.H2.R1.H3.R1
-- Credit: @huurou
-- H1 := ∀ p b c q r : ℕ, p ≤ 300 → Nat.Prime p → 1000000000000000 ≤ p → 2 ≤ b → 3 ≤ c → b < c →     Nat.Prime q → Nat.Prime r → 11 ≤ r → r + 2 ≤ q →     (∑ i ∈ Finset.range q, b ^ i) = p → p * (c + 1) = c ^ r + 1 →     p % (2 * q * r) = 1 → b ^ (q - 1) < c ^ (r - 1) →     ∃ k : ℕ, p = k ^ 2 + k + 1

theorem OMA.solution : OMA.R_oeis_a002383_R1_H2_R1_H3_R1.H1 := by
  intro p b c q r hp_le _ hp_large
  omega

