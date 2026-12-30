import OMAReductions.R_oeis_a066023_R4_H2_R1_H1_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a066023_R4_H2_R1_H1_R1_H2_R1_H1_R1

open A066023.DivisibleHighCarry

def H1 : Prop :=
  ∀ (n t k : ℕ), n ≤ 300 → 1 < n → 2*n < t → t < n^2 → 128 < k → k ≤ 249 →
    t^7=k*(n^7+1)+1 → False

def H2 : Prop :=
  ∀ (n t k : ℕ), 300 < n → 1 < n → 2*n < t → t < n^2 → 128 < k → k ≤ 249 →
    t^7=k*(n^7+1)+1 → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R4_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n t k
  by_cases h : n ≤ 300
  · exact h1 n t k h
  · exact h2 n t k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a066023_R4_H2_R1_H1_R1_H2_R1_H1_R1
