import OMAReductions.R_oeis_a064807_R1_H3_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a064807.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a064807.R1.H3.R1.H2.R1.H1.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 600 → n % 9 = 5 → ¬5 ∣ n → 2 ∣ n → ArithmeticFunction.sigma 1 n = 3*n →     7 ≤ n.primeFactors.card → (∃ p ∈ n.primeFactors, 23 ≤ p) → 14872858 ≤ n → False

theorem OMA.solution : OMA.R_oeis_a064807_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro x
  repeat' (first | (exfalso; omega) | (exfalso; linarith) | intro _)
