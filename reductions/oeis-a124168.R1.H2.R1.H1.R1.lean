import OMAReductions.R_oeis_a124168_R1_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_oeis_a124168_R1_H2_R1_H1_R1

open OMA.S_oeis_a124168

def H1 : Prop :=
  ∀ m n r : ℕ, m ≤ 150 → 2 ≤ m → m < n → m ≤ r →
    (nb m (m + r) = 2 ^ n - 1 ∨
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ n ∧ nb m (m + r) = 2 ^ (n + d) - (d + 2) * 2 ^ (d - 1)) →
    (m = 2 ∧ n = 3 ∧ nb m (m + r) = 13) ∨ (m = 3 ∧ n = 7 ∧ nb m (m + r) = 504)

def H2 : Prop :=
  ∀ m n r : ℕ, 150 < m → m ≤ 300 → 2 ≤ m → m < n → m ≤ r →
    (nb m (m + r) = 2 ^ n - 1 ∨
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ n ∧ nb m (m + r) = 2 ^ (n + d) - (d + 2) * 2 ^ (d - 1)) →
    (m = 2 ∧ n = 3 ∧ nb m (m + r) = 13) ∨ (m = 3 ∧ n = 7 ∧ nb m (m + r) = 504)

theorem main : H1 → H2 → OMA.R_oeis_a124168_R1_H2_R1.H1 := by
  intro h1 h2 m n r hhi
  by_cases h : m ≤ 150
  · exact h1 m n r h
  · exact h2 m n r (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a124168_R1_H2_R1_H1_R1
