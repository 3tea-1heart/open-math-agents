import OMAReductions.R_oeis_a182134_R1_H2_R1

-- Step oeis-a182134.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a182134.R1.H2.R1
-- Credit: @Williamnowak
-- H1 := ∀ n : ℕ, 16 ≤ n → nthPrime (n+2)^n < nthPrime n^(n+1) → nthPrime n^(n+1) ≤ nthPrime (n+3)^n → n = 16 → nthPrime (n+3)^(n+1) < nthPrime (n+1)^(n+2)

/-! At `n = 16` the claim is `prime(19)^17 < prime(17)^18`, that is `67^17 < 59^18`. -/

theorem OMA.solution : OMA.R_oeis_a182134_R1_H2_R1.H1 := by
  rintro n - - - rfl
  have h18 : Nat.nth Nat.Prime 18 = 67 := by
    rw [show 18 = Nat.count Nat.Prime 67 by decide]
    exact Nat.nth_count (by norm_num)
  have h16 : Nat.nth Nat.Prime 16 = 59 := by
    rw [show 16 = Nat.count Nat.Prime 59 by decide]
    exact Nat.nth_count (by norm_num)
  show Nat.nth Nat.Prime 18 ^ 17 < Nat.nth Nat.Prime 16 ^ 18
  rw [h18, h16]
  norm_num
