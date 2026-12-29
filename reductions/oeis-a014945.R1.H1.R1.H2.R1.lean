import OMAReductions.R_oeis_a014945_R1_H1_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_oeis_a014945_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k p : ℕ, 300 < k → k ≤ 600 → 0 < k → k ∣ 4 ^ k - 1 → p.Prime → p ≠ 1093 → p ≠ 3511 →
    p ^ 2 ∣ 2 ^ (p - 1) - 1 → ¬ p ∣ k → ¬ p ^ 2 ∣ (4 ^ k - 1) / k

def H2 : Prop :=
  ∀ k p : ℕ, 600 < k → 0 < k → k ∣ 4 ^ k - 1 → p.Prime → p ≠ 1093 → p ≠ 3511 →
    p ^ 2 ∣ 2 ^ (p - 1) - 1 → ¬ p ∣ k → ¬ p ^ 2 ∣ (4 ^ k - 1) / k

theorem main : H1 → H2 → OMA.R_oeis_a014945_R1_H1_R1.H2 := by
  intro h1 h2 k p hlo
  by_cases h : k ≤ 600
  · exact h1 k p hlo h
  · exact h2 k p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a014945_R1_H1_R1_H2_R1
