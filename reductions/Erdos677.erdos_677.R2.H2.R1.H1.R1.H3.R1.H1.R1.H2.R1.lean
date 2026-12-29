import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H3_R1_H1_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m n : ℕ, 300 < m → m ≤ 600 → 18 ≤ n → n + 5 ≤ m → (n + 3) % 3 = 0 → (m + 3) % 3 ≠ 0 →
    (n + 3) % 2 = 1 → (m + 3) % 2 = 1 →
    (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) ≠
      3 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

def H2 : Prop :=
  ∀ m n : ℕ, 600 < m → 18 ≤ n → n + 5 ≤ m → (n + 3) % 3 = 0 → (m + 3) % 3 ≠ 0 →
    (n + 3) % 2 = 1 → (m + 3) % 2 = 1 →
    (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) ≠
      3 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 m n hlo
  by_cases h : m ≤ 600
  · exact h1 m n hlo h
  · exact h2 m n (Nat.lt_of_not_ge h)

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
