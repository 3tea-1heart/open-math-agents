import OMAReductions.R_Andrica_andrica_conjecture_R2_H2_R1_H2_R1

-- Step Andrica.andrica_conjecture.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Andrica.andrica_conjecture.R2.H2.R1.H2.R1
-- Credit: @SohaibAli9
-- H1 := ∀ n : ℕ, 50 ≤ n → n = 50 → ((n + 1).nth Nat.Prime - n.nth Nat.Prime - 1) ^ 2 < 4 * n.nth Nat.Prime

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R2_H2_R1_H2_R1.H1 := by
  rintro n _ rfl
  have p : Nat.nth Nat.Prime 50 = 233 := by
    have e : Nat.count Nat.Prime 233 = 50 := by decide +kernel
    rw [← e]
    exact Nat.nth_count (by decide : Nat.Prime 233)
  have q : Nat.nth Nat.Prime (50 + 1) = 239 := by
    have e : Nat.count Nat.Prime 239 = 50 + 1 := by decide +kernel
    rw [← e]
    exact Nat.nth_count (by decide : Nat.Prime 239)
  rw [q, p]
  decide
