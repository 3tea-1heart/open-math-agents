import OMAReductions.R_mo_454499_R2_H2_R1

/-!
Split H2 by CompactSpace X vs ¬ CompactSpace X.
-/

namespace OMA.R_mo_454499_R2_H2_R1_H2_R1

open Set TopologicalSpace

def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T4Space X] [FirstCountableTopology X]
    (U : ℕ → Set X), CompactSpace X → (∀ n, IsOpen (U n)) → (∀ n, MetrizableSpace (U n)) →
    (⋃ n, U n) = univ → ¬ LindelofSpace X → ¬ SeparableSpace X →
    (∃ x : X, ∀ V : Set X, IsOpen V → x ∈ V → ¬ SeparableSpace V) →
    MetrizableSpace X

def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T4Space X] [FirstCountableTopology X]
    (U : ℕ → Set X), ¬ CompactSpace X → (∀ n, IsOpen (U n)) → (∀ n, MetrizableSpace (U n)) →
    (⋃ n, U n) = univ → ¬ LindelofSpace X → ¬ SeparableSpace X →
    (∃ x : X, ∀ V : Set X, IsOpen V → x ∈ V → ¬ SeparableSpace V) →
    MetrizableSpace X

theorem main : H1 → H2 → OMA.R_mo_454499_R2_H2_R1.H2 := by
  intro h1 h2 X _ _ _ U
  by_cases h : CompactSpace X
  · exact h1 X U h
  · exact h2 X U (h)

end OMA.R_mo_454499_R2_H2_R1_H2_R1
