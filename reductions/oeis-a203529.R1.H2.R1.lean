import OMAReductions.R_oeis_a203529_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a203529_R1_H2_R1

open Finset OMA.S_oeis_a203529

def H1 : Prop :=
  ∀ n p r : ℕ, n ≤ 300 → 1 ≤ n → p.Prime → 3 ≤ p → 1 ≤ r → r < n →
    (∑ j ∈ range n, j / p ^ r) ≤
      ∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if p ^ r ∣ c i + c j then 1 else 0

def H2 : Prop :=
  ∀ n p r : ℕ, 300 < n → 1 ≤ n → p.Prime → 3 ≤ p → 1 ≤ r → r < n →
    (∑ j ∈ range n, j / p ^ r) ≤
      ∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if p ^ r ∣ c i + c j then 1 else 0

theorem main : H1 → H2 → OMA.R_oeis_a203529_R1.H2 := by
  intro h1 h2 n p r
  by_cases h : n ≤ 300
  · exact h1 n p r h
  · exact h2 n p r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a203529_R1_H2_R1
