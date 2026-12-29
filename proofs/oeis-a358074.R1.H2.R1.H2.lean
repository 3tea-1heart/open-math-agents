import OMAReductions.R_oeis_a358074_R1_H2_R1

-- Step oeis-a358074.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a358074.R1.H2.R1
-- Credit: @Stewasev
-- H2 := ∀ a b : ℕ, 300 < a → (a = 1 ∨ a = 4 ∨ a = 5) → 6 ≤ b →     ∀ u v c d : ℕ, 0 < u → u ≤ v → u % 2 = v % 2 → u * v = b.factorial - a.factorial → b < c → c < d →     ∀ x y : ℕ, x ^ 2 + c.factorial = ((u + v) / 2) ^ 2 + a.factorial →       y ^ 2 + d.factorial = ((u + v) / 2) ^ 2 + a.factorial → False

theorem OMA.solution : OMA.R_oeis_a358074_R1_H2_R1.H2 := by
  intro a b h1 h2
  omega
