import OMAReductions.R_opg_wide_partition_conjecture_R2_H1_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H1_R2_H1_R1

open OMA.S_opg_wide_partition_conjecture

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (lam : Nat.Partition n),
    (∃ a, 3 ≤ lam.parts.count a) →
    ¬ (∃ a : ℕ, 5 ≤ a ∧ lam.parts.count a = 3 ∧ (∀ p ∈ lam.parts, p ≤ a) ∧
        (∀ p ∈ lam.parts, p ≠ a → lam.parts.count p = 1) ∧
        (∀ p ∈ lam.parts, p ≠ a → p ≠ a - 2 ∧ p ≠ a - 4)) →
    IsWide lam.parts → IsLatin lam.parts

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (lam : Nat.Partition n),
    (∃ a, 3 ≤ lam.parts.count a) →
    ¬ (∃ a : ℕ, 5 ≤ a ∧ lam.parts.count a = 3 ∧ (∀ p ∈ lam.parts, p ≤ a) ∧
        (∀ p ∈ lam.parts, p ≠ a → lam.parts.count p = 1) ∧
        (∀ p ∈ lam.parts, p ≠ a → p ≠ a - 2 ∧ p ≠ a - 4)) →
    IsWide lam.parts → IsLatin lam.parts

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2_H1_R2.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_opg_wide_partition_conjecture_R2_H1_R2_H1_R1
