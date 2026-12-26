import OMAReductions.R_mo_321773_R1_H2_R1

-- Step mo-321773.R1.H2.R1.H2: hypothesis H2 of reduction mo-321773.R1.H2.R1
-- Credit: @Stewasev
-- H2 := ∀ N B : ℕ, 300 < N → N < 3 → 4 ≤ B → ∃ k : ℕ, B < period1 (2 ^ N * (2 * k + 1))

theorem OMA.solution : OMA.R_mo_321773_R1_H2_R1.H2 := by
  intro N B h1 h2
  omega
