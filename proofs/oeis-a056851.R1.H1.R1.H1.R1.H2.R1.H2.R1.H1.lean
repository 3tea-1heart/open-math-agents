import OMAReductions.R_oeis_a056851_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a056851.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a056851.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- Credit: @koganei
-- H1 := ∀ n k : ℕ, 300 < n → n ≤ 600 → 257 ≤ k → Even n → n % 128 = 0 → n % 9 = 0 →     (n % 5 = 1 ∨ n % 5 = 4) → (n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 6) →     n ^ 3 - n ≠ k.factorial

theorem OMA.solution : OMA.R_oeis_a056851_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n k h1 h2 _ _ h128 h9
  exfalso
  omega

