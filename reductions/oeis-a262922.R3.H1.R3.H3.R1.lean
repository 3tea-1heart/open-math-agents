import OMAReductions.R_oeis_a262922_R3_H1_R3

/-!
Split H3 at R = 300.
-/

namespace OMA.R_oeis_a262922_R3_H1_R3_H3_R1

open OMA.S_oeis_a262922
open OMA.S_oeis_a262922

def H1 : Prop :=
  ∀ (R u T N : ℕ), R ≤ 300 → 4 ≤ R → 0 < u → 3 ≤ T → Odd T →
    (∀ n ≥ N,
      ((sequence R u (n + T)).gcd (n + T + 2) ≠ 1 ∨
          sequence R u (n + T + 1 + T) ≤ sequence R u (n + T + 1)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 1 + T) ≤ sequence R u (n + 1))) →
    (∃ n, N ≤ n ∧ (sequence R u n).gcd (n + 2) = 1) →
    False

def H2 : Prop :=
  ∀ (R u T N : ℕ), 300 < R → 4 ≤ R → 0 < u → 3 ≤ T → Odd T →
    (∀ n ≥ N,
      ((sequence R u (n + T)).gcd (n + T + 2) ≠ 1 ∨
          sequence R u (n + T + 1 + T) ≤ sequence R u (n + T + 1)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 1 + T) ≤ sequence R u (n + 1))) →
    (∃ n, N ≤ n ∧ (sequence R u n).gcd (n + 2) = 1) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R3.H3 := by
  intro h1 h2 R u T N
  by_cases h : R ≤ 300
  · exact h1 R u T N h
  · exact h2 R u T N (Nat.lt_of_not_ge h)

end OMA.R_oeis_a262922_R3_H1_R3_H3_R1
