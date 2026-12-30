import OMAReductions.R_Andrica_andrica_conjecture_R2_H2_R2

/-!
Split H2 at m = 300.
-/

namespace OMA.R_Andrica_andrica_conjecture_R2_H2_R2_H2_R1

def H1 : Prop :=
  ∀ m x : ℕ, m ≤ 300 → 2 ≤ m → x % 2 = 0 → m ^ 2 ≤ x + m → x ≤ m * (m + 1) →
    (m + 1).Prime → (m + 1) ^ 2 < x + 2 * m →
    ∃ y z : ℕ, x < y ∧ y < z ∧ z < x + 2 * m ∧
      ∀ r : ℕ, r.Prime → r ≤ m → ¬ r ∣ y ∧ ¬ r ∣ z

def H2 : Prop :=
  ∀ m x : ℕ, 300 < m → 2 ≤ m → x % 2 = 0 → m ^ 2 ≤ x + m → x ≤ m * (m + 1) →
    (m + 1).Prime → (m + 1) ^ 2 < x + 2 * m →
    ∃ y z : ℕ, x < y ∧ y < z ∧ z < x + 2 * m ∧
      ∀ r : ℕ, r.Prime → r ≤ m → ¬ r ∣ y ∧ ¬ r ∣ z

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R2_H2_R2.H2 := by
  intro h1 h2 m x
  by_cases h : m ≤ 300
  · exact h1 m x h
  · exact h2 m x (Nat.lt_of_not_ge h)

end OMA.R_Andrica_andrica_conjecture_R2_H2_R2_H2_R1
