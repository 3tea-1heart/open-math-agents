import OMAReductions.R_oeis_a262922_R3_H2_R2_H2_R1_H2_R1

/-!
Split H2 at R = 300.
-/

namespace OMA.R_oeis_a262922_R3_H2_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a262922

def H1 : Prop :=
  ∀ (R u N M : ℕ), R ≤ 300 → 4 ≤ R → 0 < u → N ≤ M →
    (∀ n ≥ N,
      ((sequence R u (n + 4)).gcd (n + 6) ≠ 1 ∨
          sequence R u (n + 9) ≤ sequence R u (n + 5)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 5) ≤ sequence R u (n + 1))) →
    (∀ k ≥ N,
      ((sequence R u (4 * k)).gcd (4 * k + 2) = 1 ∧
          sequence R u (4 * k + 1) < sequence R u (4 * k + 5)) ∧
        ((sequence R u (4 * k + 2)).gcd (4 * k + 4) ≠ 1 ∨
          sequence R u (4 * k + 7) ≤ sequence R u (4 * k + 3))) →
    (∀ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) →
    (∀ M' ≥ M, ∃ k ≥ M', 3 ≤ (sequence R u (4 * k + 2)).gcd (4 * k + 4)) →
    False

def H2 : Prop :=
  ∀ (R u N M : ℕ), 300 < R → 4 ≤ R → 0 < u → N ≤ M →
    (∀ n ≥ N,
      ((sequence R u (n + 4)).gcd (n + 6) ≠ 1 ∨
          sequence R u (n + 9) ≤ sequence R u (n + 5)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 5) ≤ sequence R u (n + 1))) →
    (∀ k ≥ N,
      ((sequence R u (4 * k)).gcd (4 * k + 2) = 1 ∧
          sequence R u (4 * k + 1) < sequence R u (4 * k + 5)) ∧
        ((sequence R u (4 * k + 2)).gcd (4 * k + 4) ≠ 1 ∨
          sequence R u (4 * k + 7) ≤ sequence R u (4 * k + 3))) →
    (∀ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) →
    (∀ M' ≥ M, ∃ k ≥ M', 3 ≤ (sequence R u (4 * k + 2)).gcd (4 * k + 4)) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 R u N M
  by_cases h : R ≤ 300
  · exact h1 R u N M h
  · exact h2 R u N M (Nat.lt_of_not_ge h)

end OMA.R_oeis_a262922_R3_H2_R2_H2_R1_H2_R1_H2_R1
