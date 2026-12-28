import OMAReductions.R_opg_divisibility_of_central_binomial_coefficients_R1_H2_R2

-- Step opg-divisibility-of-central-binomial-coefficients.R1.H2.R2.H1: hypothesis H1 of reduction opg-divisibility-of-central-binomial-coefficients.R1.H2.R2
-- Credit: @dchaplinsky
-- H1 := ∀ M a n : ℕ, 0 < M → M ≤ 10^10500 → (∃ b c d : ℕ, |(5:ℝ)^b/(3:ℝ)^a-1| < 1 / (4*(M:ℝ)) ∧     |(7:ℝ)^c/(3:ℝ)^a-1| < 1 / (4*(M:ℝ)) ∧     |(11:ℝ)^d/(3:ℝ)^a-1| < 1 / (4*(M:ℝ))) →     n < M * 3^a → ((∀ d ∈ Nat.digits 3 n, d ≤ 1) ∧ (∀ d ∈ Nat.digits 5 n, d ≤ 2) ∧        (∀ d ∈ Nat.digits 7 n, d ≤ 3) ∧ (∀ d ∈ Nat.digits 11 n, d ≤ 5)) →       n / 3^a = 0 ∨ n / 3^a = 1 ∨ n / 3^a = 3160

theorem OMA.solution : OMA.R_opg_divisibility_of_central_binomial_coefficients_R1_H2_R2.H1 :=
  OMA.R_opg_divisibility_of_central_binomial_coefficients_R1_H2_R2.done139
