import OMAReductions.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1

/-!
Split H2 at i = 300.
-/

namespace OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1_H2_R1

open scoped BigOperators
open Finset OMA.S_oeis_a006093

def H1 : Prop :=
  ∀ i j s t : ℕ, i ≤ 300 → 2 ≤ i → i ≤ j → j < s → j - i < t - s →
    intervalSum 1 2 i j ≠ intervalSum 1 2 s t

def H2 : Prop :=
  ∀ i j s t : ℕ, 300 < i → 2 ≤ i → i ≤ j → j < s → j - i < t - s →
    intervalSum 1 2 i j ≠ intervalSum 1 2 s t

theorem main : H1 → H2 → OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 i j s t
  by_cases h : i ≤ 300
  · exact h1 i j s t h
  · exact h2 i j s t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1_H2_R1
