import OMAReductions.R_Erdos120_erdos_120_R3

/-!
Split H2 by (0 : ℝ) ∈ A vs (0 : ℝ) ∉ A.
-/

namespace OMA.R_Erdos120_erdos_120_R3_H2_R1

open MeasureTheory Set Erdos120

def H1 : Prop :=
  ∀ (A : Set ℝ), (0 : ℝ) ∈ A → A.Infinite → ∃ U : ℕ → Set ℝ, (∀ m, IsOpen (U m)) ∧
    (∑' m, volume (U m)) < 1 ∧ ∀ m : ℕ, ∃ F : Finset ℝ, (F : Set ℝ) ⊆ A ∧
      ∀ a b : ℝ, 1 ≤ m * |a| → |a| ≤ m → |b| ≤ m →
        ∃ x ∈ F, a * x + b ∈ U m

def H2 : Prop :=
  ∀ (A : Set ℝ), (0 : ℝ) ∉ A → A.Infinite → ∃ U : ℕ → Set ℝ, (∀ m, IsOpen (U m)) ∧
    (∑' m, volume (U m)) < 1 ∧ ∀ m : ℕ, ∃ F : Finset ℝ, (F : Set ℝ) ⊆ A ∧
      ∀ a b : ℝ, 1 ≤ m * |a| → |a| ≤ m → |b| ≤ m →
        ∃ x ∈ F, a * x + b ∈ U m

theorem main : H1 → H2 → OMA.R_Erdos120_erdos_120_R3.H2 := by
  intro h1 h2 A
  by_cases h : (0 : ℝ) ∈ A
  · exact h1 A h
  · exact h2 A (h)

end OMA.R_Erdos120_erdos_120_R3_H2_R1
