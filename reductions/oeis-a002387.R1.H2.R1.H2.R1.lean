import OMAReductions.R_oeis_a002387_R1_H2_R1

/-!
Refine H2 at n = 11.
-/

namespace OMA.R_oeis_a002387_R1_H2_R1_H2_R1

open Real

def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → n ≤ 11 → 0 < k →
    (k : ℝ) + 1 / 2 ≤ exp ((n : ℝ) - eulerMascheroniConstant) →
    exp ((n : ℝ) - eulerMascheroniConstant) <
      (k : ℝ) + 1 / 2 + ((k : ℝ) + 1 / 2) / (24 * (k : ℝ) ^ 2 - 1) →
    log ((k : ℝ) + 1 / 2) + eulerMascheroniConstant + 1 / (24 * (k : ℝ) ^ 2) ≤ (n : ℝ)

def H2 : Prop :=
  ∀ n k : ℕ, 11 < n → 0 < k →
    (k : ℝ) + 1 / 2 ≤ exp ((n : ℝ) - eulerMascheroniConstant) →
    exp ((n : ℝ) - eulerMascheroniConstant) <
      (k : ℝ) + 1 / 2 + ((k : ℝ) + 1 / 2) / (24 * (k : ℝ) ^ 2 - 1) →
    log ((k : ℝ) + 1 / 2) + eulerMascheroniConstant + 1 / (24 * (k : ℝ) ^ 2) ≤ (n : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a002387_R1_H2_R1.H2 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 11
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002387_R1_H2_R1_H2_R1
