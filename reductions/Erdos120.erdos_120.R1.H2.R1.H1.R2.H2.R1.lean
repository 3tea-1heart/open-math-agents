import OMAReductions.R_Erdos120_erdos_120_R1_H2_R1_H1_R2

/-!
Split H2 by a 0 ≤ 1 vs 1 < a 0.
-/

namespace OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R2_H2_R1

open Filter Topology Erdos120

def H1 : Prop :=
  ∀ (a : ℕ → ℝ), a 0 ≤ 1 → StrictAnti a → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ᶠ n in atTop, a (n + 1) ≤ r * a n) →
    ¬ Summable a →
    ∃ B : Set ℝ, B ⊆ Set.range a ∧ Erdos120For B

def H2 : Prop :=
  ∀ (a : ℕ → ℝ), 1 < a 0 → StrictAnti a → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ᶠ n in atTop, a (n + 1) ≤ r * a n) →
    ¬ Summable a →
    ∃ B : Set ℝ, B ⊆ Set.range a ∧ Erdos120For B

theorem main : H1 → H2 → OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 1
  · exact h1 a h
  · exact h2 a (lt_of_not_ge h)

end OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R2_H2_R1
