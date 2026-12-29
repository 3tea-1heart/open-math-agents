import OMAReductions.R_oeis_a056851_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a056851.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a056851.R1.H2.R1.H1.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ n k : ℕ, 300 < n → n ≤ 600 → 8 ≤ k → Odd n → (n % 128 = 1 ∨ n % 128 = 63 ∨ n % 128 = 65 ∨ n % 128 = 127) → n % 9 = 0 →     (n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4) → (n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 6) →     n ^ 3 - n ≠ k.factorial

theorem OMA.solution : OMA.R_oeis_a056851_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n k hlo hhi _ _ h128 h9 h5
  rcases h128 with h | h | h | h
  · have hn : n = 513 := by omega
    subst hn
    omega
  · omega
  · omega
  · omega

