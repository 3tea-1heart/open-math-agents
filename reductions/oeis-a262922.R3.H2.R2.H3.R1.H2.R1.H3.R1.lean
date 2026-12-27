import OMAReductions.R_oeis_a262922_R3_H2_R2_H3_R1_H2_R1

/-!
Split H3 at R = 300.
-/

namespace OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H2_R1_H3_R1

open OMA.S_oeis_a262922

def H1 : Prop :=
  ∀ (R u T N M : ℕ), R ≤ 300 → 4 ≤ R → 0 < u → 6 ≤ T → Even T → N ≤ M →
    (∀ n ≥ N,
      ((sequence R u (n + T)).gcd (n + T + 2) ≠ 1 ∨
          sequence R u (n + T + 1 + T) ≤ sequence R u (n + T + 1)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 1 + T) ≤ sequence R u (n + 1))) →
    (∃ j < T / 2,
      (sequence R u (2 * (N + j))).gcd (2 * (N + j) + 2) ≠ 1 ∨
        sequence R u (2 * (N + j) + 1 + T) ≤ sequence R u (2 * (N + j) + 1)) →
    (∃ j < T / 2,
      ¬ ((sequence R u (2 * (N + j))).gcd (2 * (N + j) + 2) ≠ 1 ∨
        sequence R u (2 * (N + j) + 1 + T) ≤ sequence R u (2 * (N + j) + 1))) →
    (∀ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) →
    (∀ k ≥ M, (sequence R u (2 * k)).gcd (2 * k + 2) ≤ 2) →
    (∀ M' ≥ M, ∃ k ≥ M', (sequence R u (2 * k)).gcd (2 * k + 2) = 1) →
    (∀ M' ≥ M, ∃ k ≥ M', (sequence R u (2 * k)).gcd (2 * k + 2) = 2) →
    (∀ k ≥ M, (sequence R u (2 * k)).gcd (2 * k + 2) = 1 →
      (sequence R u (2 * k + 2)).gcd (2 * k + 4) = 2) →
    False

def H2 : Prop :=
  ∀ (R u T N M : ℕ), 300 < R → 4 ≤ R → 0 < u → 6 ≤ T → Even T → N ≤ M →
    (∀ n ≥ N,
      ((sequence R u (n + T)).gcd (n + T + 2) ≠ 1 ∨
          sequence R u (n + T + 1 + T) ≤ sequence R u (n + T + 1)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 1 + T) ≤ sequence R u (n + 1))) →
    (∃ j < T / 2,
      (sequence R u (2 * (N + j))).gcd (2 * (N + j) + 2) ≠ 1 ∨
        sequence R u (2 * (N + j) + 1 + T) ≤ sequence R u (2 * (N + j) + 1)) →
    (∃ j < T / 2,
      ¬ ((sequence R u (2 * (N + j))).gcd (2 * (N + j) + 2) ≠ 1 ∨
        sequence R u (2 * (N + j) + 1 + T) ≤ sequence R u (2 * (N + j) + 1))) →
    (∀ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) →
    (∀ k ≥ M, (sequence R u (2 * k)).gcd (2 * k + 2) ≤ 2) →
    (∀ M' ≥ M, ∃ k ≥ M', (sequence R u (2 * k)).gcd (2 * k + 2) = 1) →
    (∀ M' ≥ M, ∃ k ≥ M', (sequence R u (2 * k)).gcd (2 * k + 2) = 2) →
    (∀ k ≥ M, (sequence R u (2 * k)).gcd (2 * k + 2) = 1 →
      (sequence R u (2 * k + 2)).gcd (2 * k + 4) = 2) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H2_R1.H3 := by
  intro h1 h2 R u T N M
  by_cases h : R ≤ 300
  · exact h1 R u T N M h
  · exact h2 R u T N M (Nat.lt_of_not_ge h)

end OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H2_R1_H3_R1
