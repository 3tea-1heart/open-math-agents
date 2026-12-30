import OMAReductions.R_oeis_a261878_R1_H1_R1_H2_R1

/-!
Refine H2 at a = 600.
-/

namespace OMA.R_oeis_a261878_R1_H1_R1_H2_R1_H2_R1

open scoped BigOperators
open OMA.S_oeis_a261878 (H)

def H1 : Prop :=
  ∀ a b c d : ℕ, 300 < a → a ≤ 600 → 2 ≤ a → a ≤ b → 7 < b → b + 1 < c → c ≤ d →
    Int.fract (-OMA.S_oeis_a261878.H a b) ≠ Int.fract (OMA.S_oeis_a261878.H c d)

def H2 : Prop :=
  ∀ a b c d : ℕ, 600 < a → 2 ≤ a → a ≤ b → 7 < b → b + 1 < c → c ≤ d →
    Int.fract (-OMA.S_oeis_a261878.H a b) ≠ Int.fract (OMA.S_oeis_a261878.H c d)

theorem main : H1 → H2 → OMA.R_oeis_a261878_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a b c d hlo
  by_cases h : a ≤ 600
  · exact h1 a b c d hlo h
  · exact h2 a b c d (Nat.lt_of_not_ge h)

end OMA.R_oeis_a261878_R1_H1_R1_H2_R1_H2_R1
