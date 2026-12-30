import OMAReductions.R_mo_313507_R2

/-!
Split H2 by CompactSpace X vs ¬ CompactSpace X.
-/

namespace OMA.R_mo_313507_R2_H2_R1

open MeasureTheory TopologicalSpace Cardinal
open scoped Cardinal

def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (I A : Set (Set X)), CompactSpace X → OMA.S_mo_313507.IsSigmaIdealWithBorelBase I →
    A ⊆ I → ⋃₀ A = Set.univ →
    (∀ x : X, {a : Set X | a ∈ A ∧ x ∈ a}.Finite) →
    (∃ D ⊆ A, ℵ₀ < Cardinal.mk D ∧ Cardinal.mk D < 𝔠 ∧
      ∃ s : Set X, @MeasurableSet X (borel X) s ∧ s ∉ I ∧ s ⊆ ⋃₀ D) →
    ∃ C ⊆ A, ∀ s : Set X, @MeasurableSet X (borel X) s → s ∉ I →
      (s ∩ ⋃₀ C).Nonempty ∧ (s \ ⋃₀ C).Nonempty

def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (I A : Set (Set X)), ¬ CompactSpace X → OMA.S_mo_313507.IsSigmaIdealWithBorelBase I →
    A ⊆ I → ⋃₀ A = Set.univ →
    (∀ x : X, {a : Set X | a ∈ A ∧ x ∈ a}.Finite) →
    (∃ D ⊆ A, ℵ₀ < Cardinal.mk D ∧ Cardinal.mk D < 𝔠 ∧
      ∃ s : Set X, @MeasurableSet X (borel X) s ∧ s ∉ I ∧ s ⊆ ⋃₀ D) →
    ∃ C ⊆ A, ∀ s : Set X, @MeasurableSet X (borel X) s → s ∉ I →
      (s ∩ ⋃₀ C).Nonempty ∧ (s \ ⋃₀ C).Nonempty

theorem main : H1 → H2 → OMA.R_mo_313507_R2.H2 := by
  intro h1 h2 X _ _ I A
  by_cases h : CompactSpace X
  · exact h1 X I A h
  · exact h2 X I A (h)

end OMA.R_mo_313507_R2_H2_R1
