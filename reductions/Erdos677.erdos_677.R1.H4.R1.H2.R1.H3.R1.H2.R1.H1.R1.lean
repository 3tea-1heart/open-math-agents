import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1

open Finset Nat

def H1 : Prop :=
  ∀ k m n : ℕ, k ≤ 150 → 131072 ≤ k → n + k ≤ m → 2 ^ 220 ≤ m → 30 * k ≤ m → m < 324 * k →
    5 * k + 1 < m - n →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

def H2 : Prop :=
  ∀ k m n : ℕ, 150 < k → k ≤ 300 → 131072 ≤ k → n + k ≤ m → 2 ^ 220 ≤ m → 30 * k ≤ m → m < 324 * k →
    5 * k + 1 < m - n →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 k m n hhi
  by_cases h : k ≤ 150
  · exact h1 k m n h
  · exact h2 k m n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
