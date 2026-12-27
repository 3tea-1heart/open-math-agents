import OMAReductions.R_oeis_a262922_R3_H1_R2_H2_R1_H2_R1

/-!
Split H3 at R = 300.
-/

namespace OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H2_R1_H3_R1

open OMA.S_oeis_a262922

def H1 : Prop :=
  ∀ (R u M K : ℕ), R ≤ 300 → 4 ≤ R → 0 < u →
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
    (∀ k ≥ K, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) →
    (∀ j ≥ K, (sequence R u (M + 3 * (M % 2) + 6 * j + 2)).gcd (M + 3 * (M % 2) + 6 * j + 4) = 2) →
    (∀ j ≥ K, (sequence R u (M + 3 * (M % 2) + 6 * j + 4)).gcd (M + 3 * (M % 2) + 6 * j + 6) ≤ 2) →
    (∀ K' ≥ K, ∃ j ≥ K',
      (sequence R u (M + 3 * (M % 2) + 6 * j + 4)).gcd (M + 3 * (M % 2) + 6 * j + 6) = 1) →
    False

def H2 : Prop :=
  ∀ (R u M K : ℕ), 300 < R → 4 ≤ R → 0 < u →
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
    (∀ k ≥ K, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) →
    (∀ j ≥ K, (sequence R u (M + 3 * (M % 2) + 6 * j + 2)).gcd (M + 3 * (M % 2) + 6 * j + 4) = 2) →
    (∀ j ≥ K, (sequence R u (M + 3 * (M % 2) + 6 * j + 4)).gcd (M + 3 * (M % 2) + 6 * j + 6) ≤ 2) →
    (∀ K' ≥ K, ∃ j ≥ K',
      (sequence R u (M + 3 * (M % 2) + 6 * j + 4)).gcd (M + 3 * (M % 2) + 6 * j + 6) = 1) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H2_R1.H3 := by
  intro h1 h2 R u M K
  by_cases h : R ≤ 300
  · exact h1 R u M K h
  · exact h2 R u M K (Nat.lt_of_not_ge h)

end OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H2_R1_H3_R1
