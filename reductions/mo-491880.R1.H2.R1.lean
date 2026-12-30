import OMAReductions.R_mo_491880_R1

/-!
Split H2 by 0 ∈ A vs 0 ∉ A.
-/

namespace OMA.R_mo_491880_R1_H2_R1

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
  ∀ (A : Set (ℝ × ℝ)), 0 ∈ A → (∀ x : ℝ, MeasurableSet {y : ℝ | (x,y) ∈ A}) →
    (∀ κ : Kernel ℝ ℝ, IsMarkovKernel κ →
      Measurable fun x : ℝ => κ x {y : ℝ | (x,y) ∈ A}) →
    MeasurableSet[MeasurableSpace.generateFrom
      {C : Set (ℝ × ℝ) | (∀ x : ℝ, IsCompact {y : ℝ | (x,y) ∈ C}) ∧
        (∀ κ : Kernel ℝ ℝ, IsMarkovKernel κ →
          Measurable fun x : ℝ => κ x {y : ℝ | (x,y) ∈ C})}] A

def H2 : Prop :=
  ∀ (A : Set (ℝ × ℝ)), 0 ∉ A → (∀ x : ℝ, MeasurableSet {y : ℝ | (x,y) ∈ A}) →
    (∀ κ : Kernel ℝ ℝ, IsMarkovKernel κ →
      Measurable fun x : ℝ => κ x {y : ℝ | (x,y) ∈ A}) →
    MeasurableSet[MeasurableSpace.generateFrom
      {C : Set (ℝ × ℝ) | (∀ x : ℝ, IsCompact {y : ℝ | (x,y) ∈ C}) ∧
        (∀ κ : Kernel ℝ ℝ, IsMarkovKernel κ →
          Measurable fun x : ℝ => κ x {y : ℝ | (x,y) ∈ C})}] A

theorem main : H1 → H2 → OMA.R_mo_491880_R1.H2 := by
  intro h1 h2 A
  by_cases h : 0 ∈ A
  · exact h1 A h
  · exact h2 A (h)

end OMA.R_mo_491880_R1_H2_R1
