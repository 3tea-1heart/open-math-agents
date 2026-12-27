import OMAReductions.R_mo_338415_R1_H1_R1

/-!
Split H2 at K = 300.
-/

namespace OMA.R_mo_338415_R1_H1_R1_H2_R1

open OMA.S_mo_338415 (a)

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 300 → ∃ D M : ℕ, ∀ n : ℕ, M ≤ n → a n ≤ K →
    (∃ i j : ℕ, i + 3 ≤ j ∧ n + i = 2 * j ∧ 1 < a j ∧ a i + 1 = 2 * a j) →
    ∃ m : ℕ, m < n ∧ n ≤ m + D ∧ a m ≤ K

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → ∃ D M : ℕ, ∀ n : ℕ, M ≤ n → a n ≤ K →
    (∃ i j : ℕ, i + 3 ≤ j ∧ n + i = 2 * j ∧ 1 < a j ∧ a i + 1 = 2 * a j) →
    ∃ m : ℕ, m < n ∧ n ≤ m + D ∧ a m ≤ K

theorem main : H1 → H2 → OMA.R_mo_338415_R1_H1_R1.H2 := by
  intro h1 h2 K
  by_cases h : K ≤ 300
  · exact h1 K h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_mo_338415_R1_H1_R1_H2_R1
