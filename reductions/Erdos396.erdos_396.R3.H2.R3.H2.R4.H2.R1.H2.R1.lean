import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R4_H2_R1

/-!
Refine H2 at k = 608.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R4_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 608 → Odd k → ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

def H2 : Prop :=
  ∀ k : ℕ, 608 < k → Odd k → ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R4_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 608
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R4_H2_R1_H2_R1
