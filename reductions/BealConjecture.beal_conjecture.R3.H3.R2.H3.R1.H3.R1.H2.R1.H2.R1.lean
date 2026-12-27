import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1_H2_R1

/-!
Split H2 at r = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (r : ℕ), r ≤ 300 → ∀ (x z c : ℤ), r.Prime → 10 ^ 9 < r → r % 3 = 2 →
    x ≠ 0 → z ≠ 0 → 0 < c → 3 ∣ c → IsCoprime x z → x ^ 3 + z ^ 3 ≠ c ^ r

def H2 : Prop :=
  ∀ (r : ℕ), 300 < r → ∀ (x z c : ℤ), r.Prime → 10 ^ 9 < r → r % 3 = 2 →
    x ≠ 0 → z ≠ 0 → 0 < c → 3 ∣ c → IsCoprime x z → x ^ 3 + z ^ 3 ≠ c ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 r
  by_cases h : r ≤ 300
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1_H2_R1_H2_R1
