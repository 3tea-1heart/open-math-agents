import OMAReductions.R_wp_erdos_conjecture_on_arithmetic_progressions_R1

/-!
Split H2 on 0 ∈ A.
-/

namespace OMA.R_wp_erdos_conjecture_on_arithmetic_progressions_R1_H2_R1

open OMA.S_wp_erdos_conjecture_on_arithmetic_progressions

def H1 : Prop :=
  ∀ A : Set ℕ, 0 ∈ A → 0 ∉ A → ¬ Summable (fun a : A => (a.val : ℝ)⁻¹) →
    ∀ k : ℕ, 4 ≤ k → ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A

def H2 : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → 0 ∉ A → ¬ Summable (fun a : A => (a.val : ℝ)⁻¹) →
    ∀ k : ℕ, 4 ≤ k → ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A

theorem main : H1 → H2 → OMA.R_wp_erdos_conjecture_on_arithmetic_progressions_R1.H2 := by
  intro h1 h2 A
  by_cases h : 0 ∈ A
  · exact h1 A h
  · exact h2 A h

end OMA.R_wp_erdos_conjecture_on_arithmetic_progressions_R1_H2_R1
