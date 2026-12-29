import OMAReductions.R_oeis_a344146_R1_H1_R2_H4_R1

-- Step oeis-a344146.R1.H1.R2.H4.R1.H1: hypothesis H1 of reduction oeis-a344146.R1.H1.R2.H4.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ (n : Nat), n ≤ 10 → 4347 ≤ n → n < 5001 → 4 ≤ n → n ≤ 5000 →      ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧      Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

theorem OMA.solution : OMA.R_oeis_a344146_R1_H1_R2_H4_R1.H1 := by
  intro n h10 h4347
  exact absurd (Nat.le_trans h4347 h10) (by decide)
