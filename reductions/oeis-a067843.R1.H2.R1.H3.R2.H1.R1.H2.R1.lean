import OMAReductions.R_oeis_a067843_R1_H2_R1_H3_R2_H1_R1

/-!
Refine H2 at q = 600.
-/

namespace OMA.R_oeis_a067843_R1_H2_R1_H3_R2_H1_R1_H2_R1

open Nat Finset
open scoped BigOperators
open Nat

def H1 : Prop :=
  ∀ q b : ℕ, 300 < q → q ≤ 600 → q.Prime → q % 4 = 3 → q % 3 = 2 → 7 ≤ q → Even b → 2 ≤ b →
    2 ^ 130 ∣ q ^ (b - 1) * ((q - 1) / 2) - 1 →
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b)

def H2 : Prop :=
  ∀ q b : ℕ, 600 < q → q.Prime → q % 4 = 3 → q % 3 = 2 → 7 ≤ q → Even b → 2 ≤ b →
    2 ^ 130 ∣ q ^ (b - 1) * ((q - 1) / 2) - 1 →
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b)

theorem main : H1 → H2 → OMA.R_oeis_a067843_R1_H2_R1_H3_R2_H1_R1.H2 := by
  intro h1 h2 q b hlo
  by_cases h : q ≤ 600
  · exact h1 q b hlo h
  · exact h2 q b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a067843_R1_H2_R1_H3_R2_H1_R1_H2_R1
