import OMAReductions.R_oeis_a360204_R1

/-!
Split H2 at n = 1000300.
-/

namespace OMA.R_oeis_a360204_R1_H2_R1

open OMA.S_oeis_a360204

def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n → n ≤ 1000300 → Odd n → IsPrimePow n → ¬ n.Prime →
    IsRecordGapEndpoint n → (¬ ∃ q : ℕ, q.Prime ∧ n - 72 ≤ q ∧ q < n) → False

def H2 : Prop :=
  ∀ n : ℕ, 1000300 < n → Odd n → IsPrimePow n → ¬ n.Prime →
    IsRecordGapEndpoint n → (¬ ∃ q : ℕ, q.Prime ∧ n - 72 ≤ q ∧ q < n) → False

theorem main : H1 → H2 → OMA.R_oeis_a360204_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000300
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a360204_R1_H2_R1
