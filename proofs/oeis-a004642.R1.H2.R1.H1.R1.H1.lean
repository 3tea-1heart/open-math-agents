import OMAReductions.R_oeis_a004642_R1_H2_R1_H1_R1

-- Step oeis-a004642.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a004642.R1.H2.R1.H1.R1
-- Credit: @AIandLabor
-- H1 := ∀ n : ℕ, 1457 < n → n % 1458 ∈ [15, 45, 101, 135, 143, 153, 155, 159, 263, 267, 269, 299, 305, 315, 317, 393] → n = 1458 → 0 ∈ Nat.digits 3 (2 ^ n)

theorem OMA.solution : OMA.R_oeis_a004642_R1_H2_R1_H1_R1.H1 := by
  intro n _ h_mod h_eq
  subst h_eq
  have h_abs : ¬ (1458 % 1458 ∈ [15, 45, 101, 135, 143, 153, 155, 159, 263, 267, 269, 299, 305, 315, 317, 393]) := by decide
  exact False.elim (h_abs h_mod)