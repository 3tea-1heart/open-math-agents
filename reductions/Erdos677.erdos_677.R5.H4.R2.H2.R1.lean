import OMAReductions.R_Erdos677_erdos_677_R5_H4_R2

/-!
Split H2 at m = 300.
-/

namespace OMA.R_Erdos677_erdos_677_R5_H4_R2_H2_R1

open Finset
open OMA.R_Erdos677_erdos_677_R5 (lcmInterval_pos prime_pow_dvd_lcmInterval_iff)

def H1 : Prop :=
  ∀ m n k : ℕ, m ≤ 300 → 0 < k → n + 4 * k < m → 5 * k < m → 5 * k < 4 * n → m + k < 3 * (n + k) →
    ¬ lcmInterval 0 (k - 1) ∣ (m - n) →
    lcmInterval m k ∣ lcmInterval (m - n - k) (2 * k - 1) →
    lcmInterval m k ≠ lcmInterval n k

def H2 : Prop :=
  ∀ m n k : ℕ, 300 < m → 0 < k → n + 4 * k < m → 5 * k < m → 5 * k < 4 * n → m + k < 3 * (n + k) →
    ¬ lcmInterval 0 (k - 1) ∣ (m - n) →
    lcmInterval m k ∣ lcmInterval (m - n - k) (2 * k - 1) →
    lcmInterval m k ≠ lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R5_H4_R2.H2 := by
  intro h1 h2 m n k
  by_cases h : m ≤ 300
  · exact h1 m n k h
  · exact h2 m n k (Nat.lt_of_not_ge h)

end OMA.R_Erdos677_erdos_677_R5_H4_R2_H2_R1
