import OMAReductions.R_oeis_a056851_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a056851.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a056851.R1.H2.R1.H2.R1.H2.R1
-- Credit: @billylubanski with Codex (gpt-6.3-astra)
-- Ed Pegg Jr's conjecture, stated by @divmxnd0x. Reductions by @jarrettbranch,
-- @loopstudioapp and @walterreade. Prior numerical observations by @Bazzuri-oss.
-- In this band the mod 128 and mod 9 tests leave only 577, which fails mod 5.
-- H1 := ∀ n k : ℕ, 300 < n → n ≤ 600 → 8 ≤ k → Odd n → (n % 128 = 1 ∨ n % 128 = 63 ∨ n % 128 = 65 ∨ n % 128 = 127) → n % 9 = 1 →     (n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4) → (n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 6) →     n ^ 3 - n ≠ k.factorial

theorem OMA.solution : OMA.R_oeis_a056851_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k hlo hhi _ _ h128 h9
  have hn : n = 577 := by
    have hq : n / 128 = 2 ∨ n / 128 = 3 ∨ n / 128 = 4 := by omega
    rcases hq with h | h | h <;> rcases h128 with r | r | r | r <;> omega
  subst n
  intro h5
  have hbad : ¬ (577 % 5 = 0 ∨ 577 % 5 = 1 ∨ 577 % 5 = 4) := by decide
  exact (hbad h5).elim
