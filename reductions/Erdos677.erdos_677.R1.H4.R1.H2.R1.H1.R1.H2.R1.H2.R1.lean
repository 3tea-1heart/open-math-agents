import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ m n : ℕ, 300 < m → m ≤ 600 → n + 6 ≤ m →
    ¬ (Finset.lcmInterval 0 5 ∣ (m - n)) →
    Finset.lcmInterval m 6 ≠ Finset.lcmInterval n 6

def H2 : Prop :=
  ∀ m n : ℕ, 600 < m → n + 6 ≤ m →
    ¬ (Finset.lcmInterval 0 5 ∣ (m - n)) →
    Finset.lcmInterval m 6 ≠ Finset.lcmInterval n 6

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m n hlo
  by_cases h : m ≤ 600
  · exact h1 m n hlo h
  · exact h2 m n (Nat.lt_of_not_ge h)

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
