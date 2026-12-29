import OMAReductions.R_oeis_a344146_R1_H1_R2_H2_R1

-- Step oeis-a344146.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a344146.R1.H1.R2.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ (n : Nat), n ≤ 10 → 2541 ≤ n → n < 3567 → 4 ≤ n → n ≤ 5000 →      ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧      Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

theorem OMA.solution : OMA.R_oeis_a344146_R1_H1_R2_H2_R1.H1 := λ n ↦ by lia
