import OMAReductions.R_mo_491880_R2

/-!
Split H2 by 0 ∈ A vs 0 ∉ A.
-/

namespace OMA.R_mo_491880_R2_H2_R1

open Set MeasureTheory ProbabilityTheory

def H1 : Prop :=
  ∀ (A : Set (ℝ × ℝ)), 0 ∈ A → (∀ x : ℝ, MeasurableSet {y : ℝ | (x, y) ∈ A}) →
    (∀ κ : Kernel ℝ ℝ, IsMarkovKernel κ → Measurable fun x : ℝ => κ x {y : ℝ | (x, y) ∈ A}) →
    (∀ x : ℝ, Convex ℝ {y : ℝ | (x, y) ∈ A}) →
    (∃ x : ℝ, ¬ IsOpen {y : ℝ | (x, y) ∈ A}) →
    MeasurableSet A

def H2 : Prop :=
  ∀ (A : Set (ℝ × ℝ)), 0 ∉ A → (∀ x : ℝ, MeasurableSet {y : ℝ | (x, y) ∈ A}) →
    (∀ κ : Kernel ℝ ℝ, IsMarkovKernel κ → Measurable fun x : ℝ => κ x {y : ℝ | (x, y) ∈ A}) →
    (∀ x : ℝ, Convex ℝ {y : ℝ | (x, y) ∈ A}) →
    (∃ x : ℝ, ¬ IsOpen {y : ℝ | (x, y) ∈ A}) →
    MeasurableSet A

theorem main : H1 → H2 → OMA.R_mo_491880_R2.H2 := by
  intro h1 h2 A
  by_cases h : 0 ∈ A
  · exact h1 A h
  · exact h2 A (h)

end OMA.R_mo_491880_R2_H2_R1
