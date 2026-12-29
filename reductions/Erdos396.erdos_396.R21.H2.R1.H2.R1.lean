import OMAReductions.R_Erdos396_erdos_396_R21_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R21_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 4 * k + 2 →
      p ^ (k + 1 + (k + 1).factorial.factorization p) ∣ n + 1) ∧
    (∀ i p a : ℕ, i ≤ k → p.Prime → 4 * k + 2 < p → p ^ a ∣ n - i →
      ∃ S : Finset ℕ, a ≤ S.card ∧
        ∀ j ∈ S, 0 < j ∧ p ^ j ≤ 2 * ((n - i) % p ^ j))

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 4 * k + 2 →
      p ^ (k + 1 + (k + 1).factorial.factorization p) ∣ n + 1) ∧
    (∀ i p a : ℕ, i ≤ k → p.Prime → 4 * k + 2 < p → p ^ a ∣ n - i →
      ∃ S : Finset ℕ, a ≤ S.card ∧
        ∀ j ∈ S, 0 < j ∧ p ^ j ≤ 2 * ((n - i) % p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R21_H2_R1.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R21_H2_R1_H2_R1
