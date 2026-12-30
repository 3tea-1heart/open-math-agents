import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H4_R1_H1_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 150 → 82 ≤ n → n + 5 ≤ m → (n + 3) % 4 = 1 → (n + 3) % 3 ≠ 0 →
    (m + 3) % 4 = 2 → (m + 3) % 3 = 0 →
    3 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)) ≠
      4 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

def H2 : Prop :=
  ∀ m n : ℕ, 150 < m → m ≤ 300 → 82 ≤ n → n + 5 ≤ m → (n + 3) % 4 = 1 → (n + 3) % 3 ≠ 0 →
    (m + 3) % 4 = 2 → (m + 3) % 3 = 0 →
    3 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)) ≠
      4 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 m n hhi
  by_cases h : m ≤ 150
  · exact h1 m n h
  · exact h2 m n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
