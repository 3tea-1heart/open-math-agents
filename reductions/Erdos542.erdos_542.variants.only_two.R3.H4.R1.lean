import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R3

/-!
Split H4 at n = 300.
-/

namespace OMA.R_Erdos542_erdos_542_variants_only_two_R3_H4_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (A : Finset ℕ), 250000 < n → n ∈ A → Erdos542.IsLcmFree n A →
    (∀ a ∈ A, 29 ≤ a) → (∃ a ∈ A, 1001 * a ≤ n) → (∑ a ∈ A, (1 : ℝ) / a) ≤ 1

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (A : Finset ℕ), 250000 < n → n ∈ A → Erdos542.IsLcmFree n A →
    (∀ a ∈ A, 29 ≤ a) → (∃ a ∈ A, 1001 * a ≤ n) → (∑ a ∈ A, (1 : ℝ) / a) ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_only_two_R3.H4 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos542_erdos_542_variants_only_two_R3_H4_R1
