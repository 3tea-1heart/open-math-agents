import OMAReductions.R_Erdos853_erdos_853_parts_i_R1_H2_R1

/-!
Split H2 at k = 354.
-/

namespace OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 54 ≤ k → k ≤ 354 → ∃ p : ℕ, p.Prime ∧ (p + 2 * k).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * k → ¬ m.Prime

def H2 : Prop :=
  ∀ k : ℕ, 354 < k → ∃ p : ℕ, p.Prime ∧ (p + 2 * k).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * k → ¬ m.Prime

theorem main : H1 → H2 → OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 354
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1_H2_R1
