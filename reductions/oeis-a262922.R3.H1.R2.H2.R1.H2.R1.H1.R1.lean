import OMAReductions.R_oeis_a262922_R3_H1_R2_H2_R1_H2_R1

/-!
Split H1 at R = 300.
-/

namespace OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a262922

def H1 : Prop :=
  ∀ (R u M : ℕ), R ≤ 300 → 4 ≤ R → 0 < u →
    (∀ n ≥ M,
      ((sequence R u (n + 3)).gcd (n + 5) ≠ 1 ∨
          sequence R u (n + 7) ≤ sequence R u (n + 4)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 4) ≤ sequence R u (n + 1))) →
    (∀ k : ℕ,
      ((sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
          sequence R u (M + 3 * k + 1) < sequence R u (M + 3 * k + 4)) ∧
        ((sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) ≠ 1 ∨
          sequence R u (M + 3 * k + 5) ≤ sequence R u (M + 3 * k + 2)) ∧
        ((sequence R u (M + 3 * k + 2)).gcd (M + 3 * k + 4) ≠ 1 ∨
          sequence R u (M + 3 * k + 6) ≤ sequence R u (M + 3 * k + 3))) →
    (∀ M' ≥ M, ∃ k ≥ M', 3 ≤ (sequence R u (2 * k + 1)).gcd (2 * k + 3)) →
    False

def H2 : Prop :=
  ∀ (R u M : ℕ), 300 < R → 4 ≤ R → 0 < u →
    (∀ n ≥ M,
      ((sequence R u (n + 3)).gcd (n + 5) ≠ 1 ∨
          sequence R u (n + 7) ≤ sequence R u (n + 4)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 4) ≤ sequence R u (n + 1))) →
    (∀ k : ℕ,
      ((sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
          sequence R u (M + 3 * k + 1) < sequence R u (M + 3 * k + 4)) ∧
        ((sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) ≠ 1 ∨
          sequence R u (M + 3 * k + 5) ≤ sequence R u (M + 3 * k + 2)) ∧
        ((sequence R u (M + 3 * k + 2)).gcd (M + 3 * k + 4) ≠ 1 ∨
          sequence R u (M + 3 * k + 6) ≤ sequence R u (M + 3 * k + 3))) →
    (∀ M' ≥ M, ∃ k ≥ M', 3 ≤ (sequence R u (2 * k + 1)).gcd (2 * k + 3)) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 R u M
  by_cases h : R ≤ 300
  · exact h1 R u M h
  · exact h2 R u M (Nat.lt_of_not_ge h)

end OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H2_R1_H1_R1
