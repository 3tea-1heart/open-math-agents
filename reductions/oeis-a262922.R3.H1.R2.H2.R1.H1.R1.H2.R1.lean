import OMAReductions.R_oeis_a262922_R3_H1_R2_H2_R1_H1_R1

/-!
Split H2 at R = 300.
-/

namespace OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a262922

def H1 : Prop :=
  ∀ (R u M q J : ℕ), R ≤ 300 → 4 ≤ R → Even R → 0 < u → M % 3 = 2 → (M + 3 * q) % 4 = 0 →
    (∀ n ≥ M,
      ((sequence R u (n + 3)).gcd (n + 5) ≠ 1 ∨
          sequence R u (n + 7) ≤ sequence R u (n + 4)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 4) ≤ sequence R u (n + 1))) →
    (∀ k : ℕ,
      ((sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
          sequence R u (M + 3 * k + 1) < sequence R u (M + 3 * k + 4)) ∧
        ((sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) = 1 ∧
          sequence R u (M + 3 * k + 2) < sequence R u (M + 3 * k + 5)) ∧
        ((sequence R u (M + 3 * k + 2)).gcd (M + 3 * k + 4) ≠ 1 ∨
          sequence R u (M + 3 * k + 6) ≤ sequence R u (M + 3 * k + 3))) →
    (∀ j ≥ J,
      5 * sequence R u (M + 3 * q + 12 * j) ≤ 6 * (M + 3 * q + 12 * j) + 6 * R + 100) →
    (∀ j ≥ J, 4 ∣ (sequence R u (M + 3 * q + 12 * j + 2)).gcd (M + 3 * q + 12 * j + 4)) →
    (∀ j ≥ J, 3 ≤ (sequence R u (M + 3 * q + 12 * j + 5)).gcd (M + 3 * q + 12 * j + 7)) →
    (∀ K ≥ J, ∃ j ≥ K,
      5 ≤ (sequence R u (M + 3 * q + 12 * j + 5)).gcd (M + 3 * q + 12 * j + 7)) →
    False

def H2 : Prop :=
  ∀ (R u M q J : ℕ), 300 < R → 4 ≤ R → Even R → 0 < u → M % 3 = 2 → (M + 3 * q) % 4 = 0 →
    (∀ n ≥ M,
      ((sequence R u (n + 3)).gcd (n + 5) ≠ 1 ∨
          sequence R u (n + 7) ≤ sequence R u (n + 4)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 4) ≤ sequence R u (n + 1))) →
    (∀ k : ℕ,
      ((sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
          sequence R u (M + 3 * k + 1) < sequence R u (M + 3 * k + 4)) ∧
        ((sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) = 1 ∧
          sequence R u (M + 3 * k + 2) < sequence R u (M + 3 * k + 5)) ∧
        ((sequence R u (M + 3 * k + 2)).gcd (M + 3 * k + 4) ≠ 1 ∨
          sequence R u (M + 3 * k + 6) ≤ sequence R u (M + 3 * k + 3))) →
    (∀ j ≥ J,
      5 * sequence R u (M + 3 * q + 12 * j) ≤ 6 * (M + 3 * q + 12 * j) + 6 * R + 100) →
    (∀ j ≥ J, 4 ∣ (sequence R u (M + 3 * q + 12 * j + 2)).gcd (M + 3 * q + 12 * j + 4)) →
    (∀ j ≥ J, 3 ≤ (sequence R u (M + 3 * q + 12 * j + 5)).gcd (M + 3 * q + 12 * j + 7)) →
    (∀ K ≥ J, ∃ j ≥ K,
      5 ≤ (sequence R u (M + 3 * q + 12 * j + 5)).gcd (M + 3 * q + 12 * j + 7)) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 R u M q J
  by_cases h : R ≤ 300
  · exact h1 R u M q J h
  · exact h2 R u M q J (Nat.lt_of_not_ge h)

end OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H1_R1_H2_R1
