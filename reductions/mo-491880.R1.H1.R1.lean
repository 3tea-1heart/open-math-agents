import OMAReductions.R_mo_491880_R1

/-!
Split H1 by 0 ∈ C vs 0 ∉ C.
-/

namespace OMA.R_mo_491880_R1_H1_R1

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open MeasureTheory ProbabilityTheory Set
open MeasureTheory ProbabilityTheory Set
open scoped symmDiff
open ProbabilityTheory MeasureTheory Set
open scoped ENNReal
open ProbabilityTheory MeasureTheory Set
open scoped ENNReal
open ProbabilityTheory MeasureTheory Set
open Cardinal Set MeasurableSpace
open Set MeasureTheory
open MeasureTheory Set MeasurableSpace
open Set MeasurableSpace
open Set
open Set ProbabilityTheory MeasureTheory
open MeasureTheory ProbabilityTheory Set

def H1 : Prop :=
  ∀ (C : Set (ℝ × ℝ)), 0 ∈ C → (∀ x : ℝ, IsCompact {y : ℝ | (x,y) ∈ C}) →
    (∀ κ : Kernel ℝ ℝ, IsMarkovKernel κ →
      Measurable fun x : ℝ => κ x {y : ℝ | (x,y) ∈ C}) →
    ∀ a b : ℚ, MeasurableSet
      {x : ℝ | ∃ y : ℝ, (x,y) ∈ C ∧ y ∈ Ioo (a : ℝ) (b : ℝ)}

def H2 : Prop :=
  ∀ (C : Set (ℝ × ℝ)), 0 ∉ C → (∀ x : ℝ, IsCompact {y : ℝ | (x,y) ∈ C}) →
    (∀ κ : Kernel ℝ ℝ, IsMarkovKernel κ →
      Measurable fun x : ℝ => κ x {y : ℝ | (x,y) ∈ C}) →
    ∀ a b : ℚ, MeasurableSet
      {x : ℝ | ∃ y : ℝ, (x,y) ∈ C ∧ y ∈ Ioo (a : ℝ) (b : ℝ)}

theorem main : H1 → H2 → OMA.R_mo_491880_R1.H1 := by
  intro h1 h2 C
  by_cases h : 0 ∈ C
  · exact h1 C h
  · exact h2 C (h)

end OMA.R_mo_491880_R1_H1_R1
