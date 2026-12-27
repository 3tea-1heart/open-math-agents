import OMAReductions.R_Erdos839_erdos_839_parts_i_R2

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_Erdos839_erdos_839_parts_i_R2_H2_R1

open Filter Real Finset
open scoped ENNReal

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → (∀ n, 1 ≤ a n) → StrictMono a → Erdos839.SumOfConsecutiveFree a →
    ∀ M N : ℕ, ∃ n ≥ N, M * n ≤ a n

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → (∀ n, 1 ≤ a n) → StrictMono a → Erdos839.SumOfConsecutiveFree a →
    ∀ M N : ℕ, ∃ n ≥ N, M * n ≤ a n

theorem main : H1 → H2 → OMA.R_Erdos839_erdos_839_parts_i_R2.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_Erdos839_erdos_839_parts_i_R2_H2_R1
