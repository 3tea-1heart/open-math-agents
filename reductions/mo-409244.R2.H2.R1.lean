import OMAReductions.R_mo_409244_R2

/-!
Split H2 by n ≤ 10000 vs 10000 < n.
-/

namespace OMA.R_mo_409244_R2_H2_R1

def H1 : Prop :=
  ¬ ∃ n k : ℕ, n ≤ 10000 ∧ (33 ≤ n ∧ 0 < k ∧
    Real.log n = 2 * (k : ℝ) ^ 2 * Real.log k ^ 2)

def H2 : Prop :=
  ¬ ∃ n k : ℕ, 10000 < n ∧ (33 ≤ n ∧ 0 < k ∧
    Real.log n = 2 * (k : ℝ) ^ 2 * Real.log k ^ 2)

theorem main : H1 → H2 → OMA.R_mo_409244_R2.H2 := by
  intro h1 h2 ⟨n, k, hS⟩
  by_cases hd : n ≤ 10000
  · exact h1 ⟨n, k, hd, hS⟩
  · exact h2 ⟨n, k, Nat.lt_of_not_ge hd, hS⟩

end OMA.R_mo_409244_R2_H2_R1
