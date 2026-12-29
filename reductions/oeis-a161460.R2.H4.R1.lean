import OMAReductions.R_oeis_a161460_R2

/-!
Split H4 at k = 300.
-/

namespace OMA.R_oeis_a161460_R2_H4_R1

open OMA.S_oeis_a161460

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 300 → ¬ IsSquare k → ¬ IsSquare (k + 1) →
    4 ≤ (Nat.divisors k).card → 4 ≤ (Nat.divisors (k + 1)).card →
    8 < max (Nat.divisors k).card (Nat.divisors (k + 1)).card →
    ∃ m : ℕ, 0 < m ∧ m ≠ k ∧
      (Nat.divisors m).card = (Nat.divisors k).card ∧
      (Nat.divisors (m + 1)).card = (Nat.divisors (k + 1)).card

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ¬ IsSquare k → ¬ IsSquare (k + 1) →
    4 ≤ (Nat.divisors k).card → 4 ≤ (Nat.divisors (k + 1)).card →
    8 < max (Nat.divisors k).card (Nat.divisors (k + 1)).card →
    ∃ m : ℕ, 0 < m ∧ m ≠ k ∧
      (Nat.divisors m).card = (Nat.divisors k).card ∧
      (Nat.divisors (m + 1)).card = (Nat.divisors (k + 1)).card

theorem main : H1 → H2 → OMA.R_oeis_a161460_R2.H4 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 300
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a161460_R2_H4_R1
