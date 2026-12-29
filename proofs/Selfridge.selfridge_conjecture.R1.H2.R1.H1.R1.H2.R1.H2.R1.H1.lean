import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step Selfridge.selfridge_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Selfridge.selfridge_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ k p : ℕ, 300 < k → k ≤ 600 → 1024 < k → Squarefree k → p.Prime → p.Coprime k →     10000 < p * k → Odd (p * k) → (p * k ≡ 2 [MOD 5] ∨ p * k ≡ 3 [MOD 5]) →     2 ^ (k - 1) ≡ 1 [MOD p] →     p ∣ (p + 1).fib.gcd (k - 1).fib →     2 ^ (p * k - 1) ≡ 1 [MOD k] → ¬ k ∣ (p * k + 1).fib

theorem OMA.solution : OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k p _ hle hgt
  omega

