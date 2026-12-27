import OMAReductions.R_oeis_a196660_R1_H2_R2_H2_R1_H2_R1

/-!
Split H3 at n = 20300.
-/

namespace OMA.R_oeis_a196660_R1_H2_R2_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 20000 < n → n ≤ 20300 → Even n → (4 ∣ n ∨ n ≤ 2002) → ¬ Nat.Prime (n - 1) →
    ∃ p : ℕ, Nat.Prime p ∧ n ∣ p + 1 ∧ p < n * n

set_option maxHeartbeats 4000000 in

def H2 : Prop :=
  ∀ n : ℕ, 20300 < n → Even n → (4 ∣ n ∨ n ≤ 2002) → ¬ Nat.Prime (n - 1) →
    ∃ p : ℕ, Nat.Prime p ∧ n ∣ p + 1 ∧ p < n * n

set_option maxHeartbeats 4000000 in

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2_H2_R1_H2_R1.H3 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 20300
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a196660_R1_H2_R2_H2_R1_H2_R1_H3_R1
