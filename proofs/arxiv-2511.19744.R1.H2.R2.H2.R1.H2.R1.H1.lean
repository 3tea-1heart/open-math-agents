import OMAReductions.R_arxiv_2511_19744_R1_H2_R2_H2_R1_H2_R1

-- Step arxiv-2511.19744.R1.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2511.19744.R1.H2.R2.H2.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ number missing : ℕ, 300 < number → number ≤ 600 → 10 ^ 100 < number → 273 ∣ number → 5 ∣ number →     IsTodaPrime 273 missing → ¬ missing ∣ number →     (∀ prime : ℕ, IsTodaPrime (Nat.gcd (273 * 5 * 29 * 43 * 53 * 79 * 157 * 547 * 1093) number) prime →       prime ≠ missing → prime ∣ number) → ∃ extra : ℕ, extra ≠ missing ∧ IsTodaPrime number extra

theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro number missing _ hle hgt
  have h1 : 600 < 10 ^ 3 := by decide
  have h2 : 10 ^ 3 ≤ 10 ^ 100 := Nat.pow_le_pow_right (by decide) (by decide)
  omega

