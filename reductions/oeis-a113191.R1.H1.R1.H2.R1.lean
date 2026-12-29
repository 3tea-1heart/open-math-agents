import OMAReductions.R_oeis_a113191_R1_H1_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a113191_R1_H1_R1_H2_R1

open OMA.S_oeis_a113191 (lucas)

def H1 : Prop :=
  ∀ k a p : ℕ, k ≤ 300 → k % 12 ≠ 0 → k % 12 ≠ 3 → k % 12 ≠ 6 → p.Prime → 5 ≤ p →
    ¬ IsSquare a → lucas k ≠ a ^ p

def H2 : Prop :=
  ∀ k a p : ℕ, 300 < k → k % 12 ≠ 0 → k % 12 ≠ 3 → k % 12 ≠ 6 → p.Prime → 5 ≤ p →
    ¬ IsSquare a → lucas k ≠ a ^ p

theorem main : H1 → H2 → OMA.R_oeis_a113191_R1_H1_R1.H2 := by
  intro h1 h2 k a p
  by_cases h : k ≤ 300
  · exact h1 k a p h
  · exact h2 k a p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a113191_R1_H1_R1_H2_R1
