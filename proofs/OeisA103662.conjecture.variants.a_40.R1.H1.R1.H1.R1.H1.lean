import OMAReductions.R_OeisA103662_conjecture_variants_a_40_R1_H1_R1_H1_R1

-- Step OeisA103662.conjecture.variants.a_40.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction OeisA103662.conjecture.variants.a_40.R1.H1.R1.H1.R1
-- Credit: @Stewasev
-- H1 := ∀ k s : ℕ, k ≤ 300 → 1024 ≤ k → ¬ 5 ∣ k →     s < 10 ^ 229 → 2 ^ 229 ∣ s →     s ≡ 2 ^ (40 * (k % 5 ^ 227)) [MOD 5 ^ 229] →     (∀ i < 229, (s / 10 ^ i) % 10 ≠ 0) →     0 ∈ Nat.digits 10 (2 ^ (40 * k))

theorem OMA.solution : OMA.R_OeisA103662_conjecture_variants_a_40_R1_H1_R1_H1_R1.H1 := by
  intro k s h1 h2
  omega
