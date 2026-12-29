import OMAReductions.R_oeis_a062730_R2_H2_R2_H2_R1

/-!
Refine H2 at r = 600.
-/

namespace OMA.R_oeis_a062730_R2_H2_R2_H2_R1_H2_R1

open OMA.S_oeis_a062730

def H1 : Prop :=
  ∀ r i j k : ℕ, 300 < r → r ≤ 600 → 24 ≤ r → i < j → j < k → 2 * k ≤ r →
    k - j < j - i → 3 ≤ j - i →
    (k - j) * (r - j - k) < k →
    (r + 1 - k) ^ (k - j) < 2 * k ^ (k - j) →
    2 * r.choose j = r.choose i + r.choose k →
    IsSquare (r + 2) ∨ IsSquare (r + 4)

def H2 : Prop :=
  ∀ r i j k : ℕ, 600 < r → 24 ≤ r → i < j → j < k → 2 * k ≤ r →
    k - j < j - i → 3 ≤ j - i →
    (k - j) * (r - j - k) < k →
    (r + 1 - k) ^ (k - j) < 2 * k ^ (k - j) →
    2 * r.choose j = r.choose i + r.choose k →
    IsSquare (r + 2) ∨ IsSquare (r + 4)

theorem main : H1 → H2 → OMA.R_oeis_a062730_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 r i j k hlo
  by_cases h : r ≤ 600
  · exact h1 r i j k hlo h
  · exact h2 r i j k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a062730_R2_H2_R2_H2_R1_H2_R1
