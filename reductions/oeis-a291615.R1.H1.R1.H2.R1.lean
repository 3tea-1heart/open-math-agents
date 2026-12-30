import OMAReductions.R_oeis_a291615_R1_H1_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a291615_R1_H1_R1_H2_R1

open OMA.S_oeis_a291615

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 600 → Nat.Prime p → 100 < p → p % 4 = 1 → (¬ ∃ a : ℕ, p = 2 ^ a + 1) →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ OMA.S_oeis_a291615.IsPrimitiveRootMod q p ∧
      OMA.S_oeis_a291615.IsPrimitiveRootMod q (OMA.S_oeis_a291615.nthPrime q)

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → Nat.Prime p → 100 < p → p % 4 = 1 → (¬ ∃ a : ℕ, p = 2 ^ a + 1) →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ OMA.S_oeis_a291615.IsPrimitiveRootMod q p ∧
      OMA.S_oeis_a291615.IsPrimitiveRootMod q (OMA.S_oeis_a291615.nthPrime q)

theorem main : H1 → H2 → OMA.R_oeis_a291615_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a291615_R1_H1_R1_H2_R1
