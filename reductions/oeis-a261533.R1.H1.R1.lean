import OMAReductions.R_oeis_a261533_R1

/-!
Split H1 at r = 0.
-/

namespace OMA.R_oeis_a261533_R1_H1_R1

open OMA.S_oeis_a261533 (prime)

def H1 : Prop :=
  ∀ r : ℚ, r ≤ 0 → 0 < r →
    ∃ m ∈ {k : ℕ | 0 < k ∧ (prime k + 2).Prime ∧ prime (prime k + 2) = prime (prime k) + 6},
      ∃ n ∈ {k : ℕ | 0 < k ∧ (prime k + 2).Prime ∧
        prime (prime k + 2) = prime (prime k) + 6}, r = (m : ℚ) / n

def H2 : Prop :=
  ∀ r : ℚ, 0 < r → 0 < r →
    ∃ m ∈ {k : ℕ | 0 < k ∧ (prime k + 2).Prime ∧ prime (prime k + 2) = prime (prime k) + 6},
      ∃ n ∈ {k : ℕ | 0 < k ∧ (prime k + 2).Prime ∧
        prime (prime k + 2) = prime (prime k) + 6}, r = (m : ℚ) / n

theorem main : H1 → H2 → OMA.R_oeis_a261533_R1.H1 := by
  intro h1 h2 r
  rcases le_or_gt r 0 with hle | hgt
  · exact h1 r hle
  · exact h2 r hgt

end OMA.R_oeis_a261533_R1_H1_R1
