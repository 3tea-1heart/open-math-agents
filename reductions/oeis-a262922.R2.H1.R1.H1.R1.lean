import OMAReductions.R_oeis_a262922_R2_H1_R1

/-!
Bisect H1 at R = 150.
-/

namespace OMA.R_oeis_a262922_R2_H1_R1_H1_R1

open Finset
open OMA.S_oeis_a262922
open OMA.S_oeis_a262922
open OMA.S_oeis_a262922

def H1 : Prop :=
  ∀ R seed T : ℕ, R ≤ 150 → 4 ≤ R → 0 < T →
    (seed = R ∨ seed = R + 2 ∨ seed = 2 * R ∨ seed = 2 * R + 2) →
    ∃ j, (sequence R seed (j + T)).gcd (j + T + 2) ≠
      (sequence R seed j).gcd (j + 2)

def H2 : Prop :=
  ∀ R seed T : ℕ, 150 < R → R ≤ 300 → 4 ≤ R → 0 < T →
    (seed = R ∨ seed = R + 2 ∨ seed = 2 * R ∨ seed = 2 * R + 2) →
    ∃ j, (sequence R seed (j + T)).gcd (j + T + 2) ≠
      (sequence R seed j).gcd (j + 2)

theorem main : H1 → H2 → OMA.R_oeis_a262922_R2_H1_R1.H1 := by
  intro h1 h2 R seed T hhi
  by_cases h : R ≤ 150
  · exact h1 R seed T h
  · exact h2 R seed T (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a262922_R2_H1_R1_H1_R1
