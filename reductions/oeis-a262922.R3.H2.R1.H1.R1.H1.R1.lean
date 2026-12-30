import OMAReductions.R_oeis_a262922_R3_H2_R1_H1_R1

/-!
Split H1 at R = 300.
-/

namespace OMA.R_oeis_a262922_R3_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a262922

def H1 : Prop :=
  ∀ (R u K : ℕ), R ≤ 300 → 4 ≤ R → 0 < u →
    (∀ n ≥ 2 * K,
      (sequence R u n).gcd (n + 2) ≠ 1 ∨
        sequence R u (n + 3) ≤ sequence R u (n + 1)) →
    (∀ k ≥ K, (sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1) →
    (∀ M, ∃ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) →
    (∀ M, ∃ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) ≠ 1) →
    False

def H2 : Prop :=
  ∀ (R u K : ℕ), 300 < R → 4 ≤ R → 0 < u →
    (∀ n ≥ 2 * K,
      (sequence R u n).gcd (n + 2) ≠ 1 ∨
        sequence R u (n + 3) ≤ sequence R u (n + 1)) →
    (∀ k ≥ K, (sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1) →
    (∀ M, ∃ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) →
    (∀ M, ∃ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) ≠ 1) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 R u K
  by_cases h : R ≤ 300
  · exact h1 R u K h
  · exact h2 R u K (Nat.lt_of_not_ge h)

end OMA.R_oeis_a262922_R3_H2_R1_H1_R1_H1_R1
